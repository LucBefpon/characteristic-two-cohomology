import CharTwo.SymbolCascadeOrdinary
import CharTwo.LocalUnipotent
import CharTwo.Intersection

/-!
# Leading coefficients along rational curves

A denominator nonzero at zero is sufficient. Multiplying both sides
by an extra copy of the denominator permits arbitrary values at points
where the rational expression is undefined. This is useful for torus
coordinates on a line through the identity.
-/
namespace CharTwo.Symbol.RationalPath
open Polynomial
noncomputable section
set_option autoImplicit false

variable {K : Type} [Field K] {f g : K → K} {a b c d : K} {m n : ℕ}

def Leading (n : ℕ) (f : K → K) (a : K) : Prop :=
  ∃ p q : K[X], q.eval 0 ≠ 0 ∧ p.eval 0 = q.eval 0 * a ∧
    ∀ t : K, q.eval t * f t = t^n * p.eval t

namespace Leading

theorem constant (a : K) : Leading 0 (fun _ => a) a :=
  ⟨C a,1,by rw [eval_one]; exact one_ne_zero,by rw [eval_C,eval_one,one_mul],
    fun t => by rw [eval_one,eval_C,pow_zero]⟩

theorem zero (n : ℕ) : Leading n (fun _ : K => 0) 0 :=
  ⟨0,1,by rw [eval_one]; exact one_ne_zero,by rw [eval_zero,mul_zero],
    fun t => by rw [eval_zero,mul_zero,mul_zero]⟩

theorem add (h : Leading n f a) (k : Leading n g b) :
    Leading n (fun t => f t + g t) (a+b) := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  obtain ⟨r,s,hs,hr,k⟩ := k
  refine ⟨s*p + q*r,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_,fun t => ?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,hp,hr]
    ring
  · rw [eval_mul,eval_add,eval_mul,eval_mul]
    calc
      _ = s.eval t * (q.eval t * f t) + q.eval t * (s.eval t * g t) := by ring
      _ = _ := by rw [h,k]; ring

theorem mul (h : Leading m f a) (k : Leading n g b) :
    Leading (m+n) (fun t => f t * g t) (a*b) := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  obtain ⟨r,s,hs,hr,k⟩ := k
  refine ⟨p*r,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_,fun t => ?_⟩
  · rw [eval_mul,eval_mul,hp,hr,mul_mul_mul_comm]
  · rw [eval_mul,eval_mul,mul_mul_mul_comm,h,k,pow_add,mul_mul_mul_comm]

theorem vanish [Infinite K] (h : Leading n f a) (hf : ∀ t, f t = 0) : a = 0 := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  have he : p = 0 := by
    apply AffineGroup.poly_units_ext
    intro t
    apply mul_left_cancel₀ (pow_ne_zero n t.ne_zero)
    rw [← h,hf,eval_zero,mul_zero,mul_zero]
  rw [he,eval_zero] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left hq

end Leading

def First (f : K → K) (a b : K) : Prop := Leading 1 (fun t => f t - a) b

namespace First

theorem constant (a : K) : First (fun _ => a) a 0 := by
  simp only [First,sub_self]
  exact Leading.zero _

theorem leading (h : First f a b) : Leading 0 f a := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  refine ⟨X*p + q*C a,q,hq,?_,fun t => ?_⟩
  · rw [eval_add,eval_mul,eval_X,zero_mul,zero_add,eval_mul,eval_C]
  · rw [pow_zero,one_mul,eval_add,eval_mul,eval_mul,eval_C,eval_X]
    have he := h t
    rw [mul_sub,pow_one] at he
    exact (sub_eq_iff_eq_add.mp he)

theorem add (h : First f a b) (k : First g c d) :
    First (fun t => f t + g t) (a+c) (b+d) := by
  unfold First at *
  simpa only [add_sub_add_comm] using (h.add k)

theorem mul (h : First f a b) (k : First g c d) :
    First (fun t => f t * g t) (a*c) (a*d+c*b) := by
  have ht := h.leading.mul k
  have hs := (Leading.constant c).mul h
  have he : (fun t => f t * g t - a*c) =
      (fun t => f t * (g t-c) + c * (f t-a)) := funext fun _ => by ring
  unfold First
  rw [he]
  exact ht.add hs

theorem polynomial (p : K[X]) : First (fun t => p.eval t) (p.coeff 0) (p.coeff 1) := by
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr
    (by rw [coeff_sub,coeff_C_zero,sub_self] : (p-C (p.coeff 0)).coeff 0 = 0)
  refine ⟨q,1,by rw [eval_one]; exact one_ne_zero,?_,fun t => ?_⟩
  · have he := congrArg (fun r : K[X] => r.coeff 1) hq
    rw [coeff_sub,coeff_C,ite_eq_right one_ne_zero,sub_zero,coeff_X_mul _ 0] at he
    rw [eval_one,one_mul,← coeff_zero_eq_eval_zero,he]
  · rw [eval_one,one_mul,pow_one]
    have he := congrArg (eval t) hq
    rw [eval_sub,eval_C,eval_mul,eval_X] at he
    exact he

end First
end
end CharTwo.Symbol.RationalPath
