import PhaseTwo.ManuscriptSpringerActionClass
import PhaseTwo.ManuscriptPicardSourceTwo

/-!
# The full unipotent Picard isomorphism over an arbitrary field of positive characteristic
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Descent
open CharTwo.AffineGroup.Point Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

open CharTwo.PhaseTwo.AC
variable {H : AffineGroup K B} {π : G.Hom H} [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem formula [Algebra.IsAlgebraic K L] [IsAlgClosed L] [Fact p.Prime] [CharP K p]
    (πh : GeometricCover π) (g : Geometry d) (hc : Function.Bijective (restriction d)) :
    (πh.cover p).Formula p := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (πh.source.extend L).domain p
  let := (resolution (p := p) πh.source g hc).domain
  let := geometric_normal (p := p) πh.source g hc
  have hp := paths p πh.source g (πh.perfect p L)
  have he := (ManuscriptSpringer.normal p (πh.source.extend L) g hc).1
  obtain ⟨x,_,hx,hx'⟩ := regular_upper p (πh.source.extend L) g hc
  have hd : DenseClass p G L := hx'.restrict hx
  let h := πh.cover p
  let s := h.preserves hp he
  let := h.base_domain (p := p) (L := L)
  let := h.base_normal (L := L) s
  let := Function.Injective.isDomain _ (up_injective (A := Coord p G) (K := K) L)
  let := Function.Injective.isDomain _ (h.pull_injective p)
  have hq := Action.quotient_of_faithful (h.flat (L := L) s).ff (h.over s) (h.fibers s)
  exact ⟨inferInstance,s,hq,units πh.source g,classify πh.source g hc hq (h.over s) (h.fibers s)
    (s.free (inclusion_closed h.finite)) (h.diagonal_connected L)
    (Path.dense π s h.central_connected hp hd)⟩

open PhaseTwo.DerivedCover

theorem characteristic_two [CharP K 2] (red : H.Reductive)
    {ρ : G.Hom (Commutator.group red)} (hρ : SchemeCover ρ) :
    ((reductive_cover red hρ.reductive hρ.isogeny).cover 2).Formula 2 := by
  obtain ⟨F,d,g,hc⟩ := source_two (AlgebraicClosure K) red hρ
  exact formula (reductive_cover red hρ.reductive hρ.isogeny) g hc

end Descent

end
end PhaseTwo.ManuscriptSpringer
