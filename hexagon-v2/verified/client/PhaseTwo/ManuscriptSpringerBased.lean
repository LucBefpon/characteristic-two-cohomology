import PhaseTwo.ManuscriptSpringerUpperDense
import PhaseTwo.ManuscriptSpringerCurves
import PhaseTwo.ManuscriptSteinbergUnipotent

/-!
# Contractions through the identity over the intermediate field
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

open CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
variable [IsAlgClosed L] {x u : (G.extendField L).Point L}

theorem arc_zero (hu : u ∈ F.T.rising d.twiceRho) : specializeAt 0 (arc hu) = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [specializeAt_eval,← coeff_zero_eq_eval_zero,initial,Point.one_eval,Algebra.algebraMap_self_apply]

theorem arc_power (hu : u ∈ F.T.rising d.twiceRho) (hp : Power p u) :
    Power p (arc hu) := by
  obtain ⟨n,hn⟩ := hp
  refine ⟨n,arc_ext ?_⟩
  intro t
  rw [map_pow,at_unit,← map_pow,hn,map_one,map_one]

omit [IsAlgClosed L] in
theorem cocharacter_mem (a : Lattice r) (t : Lˣ) (ht : (t:L) ∈ D) (i : Fin r) :
    (cocharacter a t i : L) ∈ D := by
  let t' : Dˣ := Units.mk0 ⟨_,ht⟩ (fun h => t.ne_zero (congrArg Subtype.val h))
  let j := Units.map D.val.toMonoidHom
  have hj : j t' = t := Units.ext rfl
  change ((t ^ (a i) : Lˣ) : L) ∈ D
  rw [← hj,← map_zpow]
  exact (t' ^ (a i)).val.property

theorem rational_arc (hD : Split D F y) (hu : u ∈ F.T.rising d.twiceRho)
    (hy : RationalPoint D (y*u*y⁻¹)) (t : L) (ht : t ∈ D) :
    RationalPoint D (y*specializeAt t (arc hu)*y⁻¹) := by
  by_cases h : t = 0
  · rw [h,arc_zero,mul_one,mul_inv_cancel]
    exact RationalPoint.one _ _
  let z := Units.mk0 t h
  have hr := hD (cocharacter d.twiceRho z) (cocharacter_mem _ _ ht)
  rw [show t = (z:L) from rfl,at_unit,F.T.flow_eq]
  simpa only [mul_assoc,mul_inv_rev,inv_inv,inv_mul_cancel_left] using (hr.mul hy).mul hr.inv

theorem join (hD : Split D F y) (hu : u ∈ subgroup D d y) (hx : RationalPoint D x)
    (hp : Power p u) :
    ∃ P : (G.extendField L).Point L[X], Power p P ∧ specializeAt 0 P = 1 ∧
      specializeAt 1 P = x*(y*u*y⁻¹)*x⁻¹ ∧ ∀ t ∈ D, RationalPoint D (specializeAt t P) := by
  refine ⟨(conjugate x⁻¹).point ((conjugate y⁻¹).point (arc hu.1)),
    ((arc_power hu.1 hp).map _).map _,?_,?_,?_⟩
  · simp only [conjugate_path,inv_inv,arc_zero,mul_one,mul_inv_cancel]
  · simp only [conjugate_path,inv_inv,at_one]
  intro t ht
  rw [conjugate_path,conjugate_path,inv_inv,inv_inv]
  exact (hx.mul (rational_arc hD hu.1 hu.2 _ ht)).mul hx.inv

end Descent

end
end PhaseTwo.ManuscriptSpringer
