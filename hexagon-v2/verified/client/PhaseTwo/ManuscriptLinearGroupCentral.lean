import PhaseTwo.ManuscriptLinearGroupForms
import PhaseTwo.ManuscriptSquaresAll

/-! # Smooth centralizers and the square criterion on GLₙ -/
namespace PhaseTwo.ManuscriptLinearGroup
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Chart MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

variable (K : Type) [Field K] (n : ℕ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

open _root_.PhaseTwo.ManuscriptCentral _root_.PhaseTwo.ManuscriptSquares

variable [CharP K 2] [IsAlgClosed K]

theorem linearForm_stable (g : (group K n).Point K) (f : Module.Dual K (EndMat K n)) :
    (group K n).conjugation.act g (linearForm K n f) ∈ (linearForm K n).range := by
  let u := (points K n K g⁻¹).val
  let v := (points K n K g).val
  let c := (LinearMap.mulRight K v).comp (LinearMap.mulLeft K u)
  refine ⟨f.comp c,?_⟩
  apply (group K n).separating_of_smooth (smooth K n)
  intro h
  have h' (a : Coord K n) : h.eval ((group K n).conjugation.act g a) =
      (g⁻¹*h*g).eval a := by
    rw [conjugation_act]
    simpa only [inv_inv] using localAd_pull g⁻¹ h a
  have huv : u*v = 1 := by
    change ((points K n K g⁻¹) * points K n K g).val = _
    rw [← map_mul,inv_mul_cancel,map_one,Units.val_one]
  rw [linearForm_eval,h',linearForm_eval,map_mul,map_mul]
  change f (u*((points K n K h).val - 1)*v) = f (u*(points K n K h).val*v - 1)
  rw [mul_sub,mul_one,sub_mul,huv]

/-- The centered entries are linear parameters stable under conjugation. -/
def parameters : Parameters (group K n) where
  V := (linearForm K n).range
  centered := by
    rintro _ ⟨f,rfl⟩
    have h := linearForm_eval K n f 1
    rw [Point.one_eval,Algebra.algebraMap_self_apply,map_one,Units.val_one,sub_self,map_zero] at h
    exact h
  stable g := by
    rintro _ ⟨f,rfl⟩
    exact linearForm_stable K n g f
  basis := by
    have h := linearForm_inverse K n
    constructor
    · rintro ⟨_,f,rfl⟩ ⟨_,e,rfl⟩ he
      exact Subtype.ext (congrArg (linearForm K n) (h.injective he))
    intro l
    obtain ⟨f,hf⟩ := h.surjective l
    exact ⟨⟨_,f,rfl⟩,hf⟩

theorem smooth_centralizers : AllSmooth (group K n) := by
  intro B _ _ H π _
  exact smooth_centralizer π (smooth K n) (parameters K n)

/-- Corollary 10.5 at the represented matrix group, for every n. -/
theorem all_squares : Lie (reductive K n) := by
  obtain ⟨h,h'⟩ := root_data_existence K _ (reductive K n)
  obtain ⟨F⟩ := h
  obtain ⟨d⟩ := h' F
  exact (corollary10_5 (reductive K n) d).1.mpr (smooth_centralizers K n)

end
end PhaseTwo.ManuscriptLinearGroup
