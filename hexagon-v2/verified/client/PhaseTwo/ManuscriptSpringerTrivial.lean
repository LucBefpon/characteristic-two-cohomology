import PhaseTwo.ManuscriptSpringerGeometric
import PhaseTwo.ManuscriptSpringerTheorem
import PhaseTwo.ManuscriptPicardSectionRegular

/-!
# Triviality upstairs by geometric resolution and polynomial descent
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

open CharTwo.PhaseTwo.AC PhaseTwo.ManuscriptPicard

variable [Algebra.IsAlgebraic K L] [IsAlgClosed L] [Algebra.FiniteType K A]
    [Fact p.Prime] [CharP K p]

theorem resolution (hs : SmoothConnected G) (g : Geometry d) (hc : Function.Bijective (restriction d)) :
    Resolution L (L ⊗[K] Coord p G) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := geometric_reduced p hs g
  obtain ⟨x,hx⟩ := SectionOrbit.regular p (hs.extend L) g hc
  exact Resolution.reindex scalarEquiv ((hx.borel (hs.extend L)).resolution (hs.extend L))

theorem geometric_normal (hs : SmoothConnected G) (g : Geometry d)
    (hc : Function.Bijective (restriction d)) : IsIntegrallyClosed (L ⊗[K] Coord p G) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := geometric_reduced p hs g
  let := (ManuscriptSpringer.normal p (hs.extend L) g hc).2
  exact IsIntegrallyClosed.of_equiv (scalarEquiv (p := p) (G := G) (L := L)).symm.toRingEquiv

include L in
theorem units (hs : SmoothConnected G) (g : Geometry d) :
    ScalarUnits K (Coord p G) := by
  let := coord_reduced p G
  let := CrossSection.separable_reduced K L (Coord p G)
  exact ScalarUnits.descend (L := L) (identity p G) (dense_curves p hs g).units

variable {R M : Type} [CommRing R] [Field M] [Algebra R M] [IsFractionRing R M]
    {I J : Submodule R M}

theorem trivial (hs : SmoothConnected G) (g : Geometry d) (hc : Function.Bijective (restriction d))
    (h : I * J = 1) (f : R →+* Coord p G) :
    ∃ (u : I → Coord p G) (v : J → Coord p G),
      ∀ i j, f (ManuscriptPicard.pair h i j) = u i * v j := by
  let := coord_reduced p G
  let := CrossSection.separable_reduced K L (Coord p G)
  let := CrossSection.separable_galois K L
  let := infinite_separable (K := K) p L
  let := geometric_normal (p := p) hs g hc
  let := Algebra.FiniteType.isNoetherianRing L (L ⊗[K] Coord p G)
  have H := resolution (p := p) hs g hc
  let := H.domain
  obtain ⟨S,T,_,_,_,_,_,_,_,q,l,r,hq,hc',ht,⟨b⟩,_⟩ := H
  obtain ⟨u,v,he⟩ := b.factors hq (ht.descend hq hc') h ((up (K := K) L).toRingHom.comp f)
  exact (dense_curves p hs g).trivial h f (u := u) (v := v) he

end Descent

end
end PhaseTwo.ManuscriptSpringer
