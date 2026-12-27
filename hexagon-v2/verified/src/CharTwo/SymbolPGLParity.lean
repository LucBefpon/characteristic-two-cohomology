import CharTwo.SymbolPGLEven
import CharTwo.VertexMatrixConeDerivative

/-!
# The parity test by a dual-number scalar

A polynomial in u,v is even precisely when it is fixed by the
universal infinitesimal sign. The target of evaluation may carry
a different scalar action, as happens for the inverse twist.
-/
namespace CharTwo.PGL2.Parity
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.DualTest Symbol.Jets MvPolynomial
variable {K R : Type} [Field K] [CommRing R] (f g : P K →+* R)
  (h : ∀ c, f (algebraMap K (P K) c) = g (algebraMap K (P K) c))
  {t : R} (hs : t^2 = 1) (hx : ∀ i, f (X i) = t * g (X i))

include h hs hx

theorem even {p : P K} (hp : p ∈ E K) : f p = g p := by
  have he (i j : Fin 2) : f (X i * X j) = g (X i * X j) := by
    rw [map_mul,map_mul,hx,hx,mul_mul_mul_comm,←pow_two,hs,one_mul]
  change p ∈ Algebra.adjoin K _ at hp
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with rfl | rfl | h'
    · rw [pow_two];exact he 0 0
    · exact he 0 1
    · rw [Set.mem_singleton_iff.mp h',pow_two];exact he 1 1
  | algebraMap c => exact h c
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]

theorem decompose (p : P K) : ∃ a b : P K, a ∈ E K ∧ (∀ i, b * X i ∈ E K) ∧
    a+b = p ∧ f p = g a + t * g b := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap]
    refine ⟨_,0,(E K).algebraMap_mem c,fun i => ?_,add_zero _,?_⟩
    · rw [zero_mul];exact (E K).zero_mem
    · rw [h,map_zero,mul_zero,add_zero]
  | add x y h₁ h₂ =>
    obtain ⟨a,b,ha,hb,rfl,he⟩ := h₁
    obtain ⟨c,d,hc,hd,rfl,hf⟩ := h₂
    refine ⟨a+c,b+d,(E K).add_mem ha hc,fun i => ?_,add_add_add_comm _ _ _ _,?_⟩
    · rw [add_mul];exact (E K).add_mem (hb i) (hd i)
    · rw [map_add,he,hf,map_add,map_add,mul_add,add_add_add_comm]
  | mul_X p i hp =>
    obtain ⟨a,b,ha,hb,rfl,he⟩ := hp
    refine ⟨b * X i,a * X i,hb i,fun j => ?_,by rw [add_mul,add_comm],?_⟩
    · rw [mul_assoc];exact (E K).mul_mem ha (XX K i j)
    rw [map_mul,he,hx,map_mul,map_mul,add_mul,mul_mul_mul_comm t (g b),
      ←pow_two,hs,one_mul,mul_left_comm (g a),add_comm]

omit h hs hx
variable [CharP K 2] [Algebra K R]

include K in
theorem sign_square : (1+epsilon R)^2 = 1 := by
  rw [AffineGroup.add_sq K,one_pow,pow_two (epsilon R),epsilon_square,add_zero]

omit [CharP K 2] in
theorem cancel (x : R) (he : (1+epsilon R) * constant K R x = constant K R x) : x = 0 := by
  rw [add_mul,one_mul,add_eq_left] at he
  have e := congrArg (DualTest.slope K R) he
  rw [DualTest.slope_mul,slope_constant,mul_zero,zero_add,DualTest.origin_constant,map_zero] at e
  have hε : DualTest.slope K R (epsilon R) = 1 := by
    change DualTest.slope K R (cut K 2 Polynomial.X) = _
    rw [slope_cut,Polynomial.coeff_X_one]
  rwa [hε,mul_one] at e

theorem detected (j : P K →+* R) (hj : Function.Injective j)
    (φ : P K →+* Trunc R 2)
    (hc : ∀ c, φ (algebraMap K (P K) c) = constant K R (j (algebraMap K (P K) c)))
    (hv : ∀ i, φ (X i) = (1+epsilon R) * constant K R (j (X i)))
    (p : P K) (hp : φ p = constant K R (j p)) : p ∈ E K := by
  obtain ⟨a,b,ha,_,rfl,he⟩ := decompose φ ((constant K R).toRingHom.comp j) hc
    (sign_square (K := K)) hv p
  change φ (a+b) = constant K R (j a) + (1+epsilon R)*constant K R (j b) at he
  rw [hp,map_add,map_add] at he
  have hb := hj ((cancel _ (add_left_cancel he.symm)).trans (map_zero j).symm)
  rwa [hb,add_zero]

end
end CharTwo.PGL2.Parity
