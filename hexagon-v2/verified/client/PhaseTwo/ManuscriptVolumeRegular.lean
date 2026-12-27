import PhaseTwo.ManuscriptVolumeFrame

/-!
# Regularity of the glued relative trace on the Jacobian opens
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
variable {R : Type} [CommRing R] [Algebra R E] [Fintype ι]
    {J : (ι → R) → R} {x y : ι → R}

def RegularAt (r : R) (z : E) : Prop :=
  ∃ n : ℕ, ∃ a : R, algebraMap R E r ^ n * z = algebraMap R E a

def Covered (E : Type) [Field E] [Algebra R E] (J : (ι → R) → R) : Prop :=
  ∀ z : E, (∀ x, J x ≠ 0 → RegularAt (J x) z) → z ∈ Set.range (algebraMap R E)

namespace Frames

variable (f : Frames K E J) [CharP E 2]

theorem regular_deriv (hx : J x ≠ 0) (i : ι) {z : E} (hz : RegularAt (J x) z) :
    RegularAt (J x) (f.deriv x i z) := by
  obtain ⟨n,a,ha⟩ := hz
  let r := algebraMap R E (J x)
  have hh : r^n * (r^n*z) = algebraMap R E (J x ^ n * a) := by
    rw [map_mul,map_pow,←ha]
  rw [←mul_assoc] at hh
  have he := congrArg (f.deriv x i) hh
  have h₀ : f.deriv x i (r^n * r^n) = 0 := by
    rw [(f.chart x hx).product,mul_comm _ (r^n),CharTwo.add_self_eq_zero]
  rw [(f.chart x hx).product,h₀,zero_mul,zero_add] at he
  refine ⟨n+n+1,J (Function.update x i (J x ^ n * a)),?_⟩
  rw [f.change x hx,pow_succ',pow_add,mul_assoc,←he]

theorem regular_run (hx : J x ≠ 0) (l : List ι) {z : E} (hz : RegularAt (J x) z) :
    RegularAt (J x) (run (f.deriv x) l z) := by
  induction l generalizing z with
  | nil => exact hz
  | cons i l ih => exact ih (f.regular_deriv hx i hz)

theorem regular {k : Type} [Field k] [Infinite k] [Algebra k R] (hm : AffineIn k J)
    (hc : Covered E J) (hx : J x ≠ 0) (a : R) :
    f.localTrace x (algebraMap R E a) ∈ Set.range (algebraMap R E) := by
  apply hc
  intro y hy
  rw [f.same hm hx hy,at_frame]
  apply f.regular_run hy
  exact ⟨0,J y * a,by rw [pow_zero,one_mul,map_mul]⟩

end Frames

end
end PhaseTwo.ManuscriptVolume
