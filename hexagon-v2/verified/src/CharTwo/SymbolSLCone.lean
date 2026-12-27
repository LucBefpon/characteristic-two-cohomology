import CharTwo.SymbolSLDifferential
import CharTwo.Squares

/-!
# The restricted nullcone and squares

Compute its equations before reduction, hence also the equation on
reduced test algebras. The two off-diagonal functions are not even in
the subalgebra generated over the base field by squares. Their product
becomes the square of the diagonal function.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]

theorem equations : (group K).polyD.equations = Ideal.span {h K^2 + u K*v K} := by
  apply le_antisymm
  · let I := Ideal.span {h K^2 + u K*v K}
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨p,rfl⟩ := (cotangent K).surjective x
    change (group K).polyD.d (tangentMap K p) ∈ I
    induction p using MvPolynomial.induction_on with
    | C a => rw [C_eq_algebraMap,AlgHom.commutes,Derivation.map_algebraMap];exact I.zero_mem
    | add p q hp hq => rw [map_add,map_add];exact I.add_mem hp hq
    | mul_X p i hp =>
      have hi : (group K).polyD.d (tangentMap K (X i)) ∈ I := by
        fin_cases i
        · change (group K).polyD.d (tangentMap K (X 0)) ∈ I
          rw [tangentMap_h,d_h]
          exact Ideal.mem_span_singleton_self _
        · change (group K).polyD.d (tangentMap K (X 1)) ∈ I
          rw [tangentMap_u,d_u];exact I.zero_mem
        · change (group K).polyD.d (tangentMap K (X 2)) ∈ I
          rw [tangentMap_v,d_v];exact I.zero_mem
      rw [map_mul,Differential.product]
      exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hp)
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.subset_span ⟨h K,d_h K⟩

theorem square_on_cone :
    (group K).polyD.restrict (u K) * (group K).polyD.restrict (v K) =
      (group K).polyD.restrict (h K)^2 := by
  have he := (group K).polyD.restrict_boundary (h K)
  rw [d_h,map_add,map_pow,map_mul] at he
  exact (add_left_cancel (he.trans (twice K _).symm))

variable {R : Type} [CommRing R] [Algebra K R] [IsReduced R]

theorem on_cone (y : Fin 3 → R) :
    (group K).polyD.equations.radical ≤ RingHom.ker (atMatrix K y) ↔
      y 0 ^ 2 + y 1 * y 2 = 0 := by
  have he : (group K).polyD.equations ≤ RingHom.ker (atMatrix K y) ↔
      y 0 ^ 2 + y 1 * y 2 = 0 := by
    rw [equations,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_add,map_pow,
      map_mul,atMatrix_h,atMatrix_u,atMatrix_v]
  exact ⟨fun h => he.mp (Ideal.le_radical.trans h),
    fun h => radical_le_ker _ _ inferInstance (he.mpr h)⟩

def coneAt (y : Fin 3 → R) (hy : y 0 ^ 2 + y 1 * y 2 = 0) :
    (group K).Cone →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (atMatrix K y) fun _ ha => (on_cone K y).mpr hy ha

theorem coneAt_restrict (y : Fin 3 → R) (hy : y 0 ^ 2 + y 1 * y 2 = 0) (x : (group K).Q) :
    coneAt K y hy ((group K).polyD.restrict x) = atMatrix K y x := rfl

open Polynomial in
theorem X_not_squares : (Polynomial.X : K[X]) ∉ squares K K[X] := by
  have kill (f : K[X]) (hf : f ∈ squares K K[X]) : derivative f = 0 := by
    change f ∈ Algebra.adjoin K _ at hf
    induction hf using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨a,rfl⟩ := ha
      change derivative (a^2) = 0
      rw [pow_two,derivative_mul,mul_comm,twice K]
    | algebraMap k => rw [← Polynomial.C_eq_algebraMap,derivative_C]
    | add a b _ _ ha hb => rw [map_add,ha,hb,zero_add]
    | mul a b _ _ ha hb => rw [derivative_mul,ha,hb,zero_mul,mul_zero,zero_add]
  intro hx
  exact one_ne_zero (derivative_X.symm.trans (kill _ hx))

open Polynomial in
theorem u_not_squares :
    (group K).polyD.restrict (u K) ∉ squares K (group K).Cone := by
  intro h
  have he := map_mem_squares (coneAt K ![0,(Polynomial.X : K[X]),0] (by simp)) h
  rw [coneAt_restrict,atMatrix_u] at he
  exact X_not_squares K he

open Polynomial in
theorem v_not_squares :
    (group K).polyD.restrict (v K) ∉ squares K (group K).Cone := by
  intro h
  have he := map_mem_squares (coneAt K ![0,0,(Polynomial.X : K[X])] (by simp)) h
  rw [coneAt_restrict,atMatrix_v] at he
  exact X_not_squares K he

theorem factors_not_square :
    (¬ ∃ z : (group K).Cone, z^2 = (group K).polyD.restrict (u K)) ∧
    (¬ ∃ z : (group K).Cone, z^2 = (group K).polyD.restrict (v K)) := by
  constructor
  · rintro ⟨z,hz⟩
    exact u_not_squares K (hz ▸ sq_mem K z)
  rintro ⟨z,hz⟩
  exact v_not_squares K (hz ▸ sq_mem K z)

end
end CharTwo.SL2
