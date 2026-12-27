import PhaseTwo.ManuscriptSpringerRationalConjugates
import PhaseTwo.ManuscriptSpringerDescentFactors
import PhaseTwo.ManuscriptSteinbergReduced

/-!
# Geometric reducedness of the unipotent variety over imperfect fields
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

variable [Algebra.IsAlgebraic K L] [IsAlgClosed L] [Algebra.FiniteType K A]

theorem dense_curves (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G) (g : Geometry d) :
    DenseCurves (separableClosure K L) (identity p G) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (hs.extend L).domain p
  let := infinite_separable (K := K) p L
  obtain ⟨y,hy⟩ := torus p hs g
  intro z hz f
  obtain ⟨a,rfl⟩ := geometric_onto p G L z
  let x := Point.extend f (geometric p G L)
  have hx : Power p x := (geometric_power L).extend f
  obtain ⟨v,hv⟩ := (CrossSection.unipotent_iff p (hs.extend L) g x).mp hx
  let u := v⁻¹*x*v
  have he : (v*y⁻¹)*(y*u*y⁻¹)*(v*y⁻¹)⁻¹ = x := by
    simp only [u,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left,
      mul_inv_cancel,mul_one]
  change x.eval a = 0
  rw [← he]
  apply full_conjugacy p hs
  intro r hr
  apply full_upper g hy _ hv
  intro b hb
  obtain ⟨P,hp,h₀,h₁,hf⟩ := join hy hb hr (CrossSection.Flags.rising_power p hb.1)
  obtain ⟨q,hq,heq⟩ := based_curve (separableClosure K L) hp h₀ hf
  rw [←h₁,specializeAt_eval,←heq,extend_eval]
  exact hz q hq

theorem geometric_reduced (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (g : Geometry d) : IsReduced (L ⊗[K] Coord p G) := by
  let := coord_reduced p G
  let := CrossSection.separable_reduced K L (Coord p G)
  exact (dense_curves p hs g).reduced

end Descent

end
end PhaseTwo.ManuscriptSpringer
