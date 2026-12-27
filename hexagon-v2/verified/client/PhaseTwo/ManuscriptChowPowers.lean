import PhaseTwo.ManuscriptChowSlope

/-!
# Additivity estimates for thickened fibers
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

open scoped ENat
variable {I J : Ideal R} {x f : R}

theorem cut_le (h : I ≤ J) (f : R) : cut I f ≤ cut J f := sup_le_sup_right h _

theorem cut_mem (I : Ideal R) (x : R) : x ∈ cut I x :=
  (Ideal.span_singleton_le_iff_mem _).mp le_sup_right

theorem cut_order (I : Ideal R) (x f : R) : cut (cut I x) f = cut (cut I f) x := by
  rw [cut,cut,cut,cut,sup_right_comm]

theorem cut_pow_le (I : Ideal R) (x : R) (i j : ℕ) (h : i ≤ j) :
    cut I (x^j) ≤ cut I (x^i) :=
  sup_le_sup le_rfl (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow x h))

theorem cut_residual_le (I : Ideal R) (x f : R) :
    cut (residual I x) f ≤ residual (cut I f) x := by
  refine sup_le (fun z hz => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · exact (show I ≤ cut I f from le_sup_left) hz
  exact (cut I f).mul_mem_left x (cut_mem I f)

theorem stabilize [IsNoetherianRing R] (J : Ideal R) (f : R) :
    ∃ m : ℕ, ∀ n : ℕ, ∀ x : R, f^(n+m)*x ∈ J → f^m*x ∈ J := by
  let W : ℕ →o Ideal R := {
    toFun := fun i => residual J (f^i)
    monotone' := by
      intro i j he z hz
      obtain ⟨u,hu⟩ := pow_dvd_pow f he
      change f^j*z ∈ J
      rw [hu,mul_right_comm]
      exact J.mul_mem_right _ hz }
  obtain ⟨m,hm⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) W
  refine ⟨m,fun n x hx => ?_⟩
  change x ∈ W m
  rw [hm (n+m) (Nat.le_add_left _ _)]
  exact hx

theorem residual_cut_le [IsNoetherianRing R] (I : Ideal R) (x f : R) :
    ∃ m : ℕ, ∀ n, residual (cut I (f^(n+m))) x ≤ cut (residual I x) (f^n) := by
  obtain ⟨m,hm⟩ := stabilize (cut I x) f
  refine ⟨m,fun n u hu => ?_⟩
  obtain ⟨v,hv⟩ := mem_cut_iff.mp (show x*u ∈ cut I (f^(n+m)) from hu)
  have hw : f^(n+m)*v ∈ cut I x := by
    rw [← sub_sub_cancel (x*u) (f^(n+m)*v)]
    exact (cut I x).sub_mem ((cut I x).mul_mem_right _ (cut_mem I x))
      ((show I ≤ cut I x from le_sup_left) hv)
  obtain ⟨z,hz⟩ := mem_cut_iff.mp (hm n v hw)
  refine mem_cut_iff.mpr ⟨z,?_⟩
  change x*(u-f^n*z) ∈ I
  rw [show x*(u-f^n*z) = (x*u-f^(n+m)*v) + f^n*(f^m*v-x*z) by rw [pow_add];ring]
  exact I.add_mem hv (I.mul_mem_left _ hz)

end
end PhaseTwo.ManuscriptChow
