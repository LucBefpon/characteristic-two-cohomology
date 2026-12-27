import PhaseTwo.DerivedCoverEvaluation

/-!
# Separating arbitrary kernel points by the principal coefficients
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family
variable {X : Type} [Group X]
namespace Realization
variable (D : Realization G I X)

variable {R : Type} [CommRing R] [Algebra K R]

theorem translate_entry (i : I) (a b : X) :
    (base D.ring (D.point a) * D.group.generic * base D.ring (D.point b)).eval (D.minor i) =
      D.e i a b := by
  apply eval_ext
  intro x
  change (Point.extend (D.point x).eval (base D.ring (D.point a) * D.group.generic * base D.ring (D.point b))).eval (D.minor i) = D.c i (a*x*b)
  rw [map_mul,map_mul,extend_base,extend_generic,extend_base]
  have h (y : X) : base K (D.point y) = D.point y := rfl
  rw [h,h,← map_mul,← map_mul,D.point_minor]

theorem test_entry (z : D.group.Point R) (i : I) (a b : X) :
    z.eval (D.e i a b) = (base R (D.point a) * z * base R (D.point b)).eval (D.minor i) := by
  rw [← D.translate_entry]
  change (Point.extend z.eval (base D.ring (D.point a) * D.group.generic * base D.ring (D.point b))).eval (D.minor i) = _
  rw [map_mul,map_mul,extend_base,extend_generic,extend_base]

theorem inv_entry (i : I) (a b : X) : D.ei i a b = D.group.σ (D.e i a b) := rfl

variable [Finite I]

theorem kernel_entry (hn : NoFiniteImage X) {z : D.group.Point R} (hz : D.morph.point z = 1)
    (i : I) (a b : X) :
    z.eval (D.e i a b) = z.eval (D.minor i) *
      (base R (D.point a) * base R (D.point b)).eval (D.minor i) := by
  let w := base R (D.point a)
  let v := base R (D.point b)
  have hw : D.morph.point (w*z*w⁻¹) = 1 := by rw [map_mul,map_mul,map_inv,hz,mul_one,mul_inv_cancel]
  rw [D.test_entry]
  change (w*z*v).eval _ = _
  rw [show w*z*v = w*z*w⁻¹*(w*v) by group,D.minor_covariant hw]
  exact congrArg (· * (w*v).eval (D.minor i))
    ((D.characteristic i).fixed D.finite hn D.point a hz)

theorem kernel_ext (hn : NoFiniteImage X) {z w : D.group.Point R}
    (hz : D.morph.point z = 1) (hw : D.morph.point w = 1)
    (h : ∀ i, z.eval (D.minor i) = w.eval (D.minor i)) : z = w := by
  have hz' : D.morph.point z⁻¹ = 1 := by rw [map_inv,hz,inv_one]
  have hw' : D.morph.point w⁻¹ = 1 := by rw [map_inv,hw,inv_one]
  have hi (i : I) : z⁻¹.eval (D.minor i) = w⁻¹.eval (D.minor i) := by
    have hl := D.minor_covariant hz' i z
    have hr := D.minor_covariant hw i w⁻¹
    rw [inv_mul_cancel,Point.one_eval,D.minor_norm,map_one,h] at hl
    rw [mul_inv_cancel,Point.one_eval,D.minor_norm,map_one] at hr
    exact left_inv_eq_right_inv hl.symm hr.symm
  apply Point.ext
  apply D.ring_ext
  · intro a
    change z.eval (D.morph.pull a) = w.eval (D.morph.pull a)
    rw [← Hom.point_eval,← Hom.point_eval,hz,hw]
  · intro i a b
    rw [D.kernel_entry hn hz,D.kernel_entry hn hw,h]
  intro i a b
  rw [D.inv_entry,← Point.inv_eval,← Point.inv_eval,
    D.kernel_entry hn hz',D.kernel_entry hn hw',hi]

end Realization
end
end PhaseTwo.DerivedCover

