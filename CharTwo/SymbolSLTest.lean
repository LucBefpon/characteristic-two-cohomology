import CharTwo.SymbolSLInversion
import CharTwo.LocalDoubling
import CharTwo.LocalJets

/-!
# A polynomial family of involutions detecting orders

The entries of the family minus the identity are quadratic. Taking
the two off-diagonal entries squares the variables but fixes every
coefficient. This detects order even over imperfect fields.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open MvPolynomial Symbol Local Local.Pairs
variable (K : Type) [Field K]

abbrev O := origin (Fin 2) K

theorem bc_origin (x : P K) (hx : x ∈ O K) : bc K x ∈ (group K).m := by
  have h : (group K).ε (bc K x) = constantCoeff x := by
    clear hx
    induction x using MvPolynomial.induction_on with
    | C c => rw [C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes,← C_eq_algebraMap,
        constantCoeff_C,Algebra.algebraMap_self_apply]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p i hp =>
      rw [map_mul,map_mul,bc_X,((group K).mem_m _).mp (off_mem K i),
        map_mul,constantCoeff_X,mul_zero,mul_zero]
  exact h.trans (RingHom.mem_ker.mp hx)

theorem bc_order {n : ℕ} {p : P K} (hp : p ∈ (O K)^n) : bc K p ∈ (group K).m^n :=
  map_pow_mem (bc K).toRingHom (bc_origin K) hp

theorem evaluation_order {R : Type} [CommRing R] [Algebra K R] (x : Mat R)
    {I : Ideal R} (hx : ∀ i j, x i j - (1 : Mat R) i j ∈ I)
    {n : ℕ} {z : Coord K} (hz : z ∈ (group K).m^n) : evaluate K x z ∈ I^n := by
  let π := Ideal.Quotient.mkₐ K I
  have h : π.comp (evaluate K x) = (Algebra.ofId K (R ⧸ I)).comp (group K).ε := by
    apply hom_ext
    intro i j
    rw [AlgHom.comp_apply,AlgHom.comp_apply,eval_entry,counit]
    have he : π (x i j) = π ((1 : Mat R) i j) := Ideal.Quotient.eq.mpr (hx i j)
    rw [he]
    fin_cases i <;> fin_cases j
    · exact (map_one π).trans (map_one _).symm
    · exact (map_zero π).trans (map_zero _).symm
    · exact (map_zero π).trans (map_zero _).symm
    · exact (map_one π).trans (map_one _).symm
  refine map_pow_mem (evaluate K x).toRingHom (m := (group K).m) ?_ hz
  intro w hw
  have he := DFunLike.congr_fun h w
  rw [AlgHom.comp_apply,AlgHom.comp_apply,((group K).mem_m _).mp hw,map_zero] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

theorem double_reflect {n : ℕ} {p : P K} (h : double (Fin 2) K p ∈ O K ^ (2*n)) :
    p ∈ O K ^ n := by
  apply mem_origin_pow.mpr
  intro m hm
  have ht := mem_origin_pow.mp h (m+m)
    (mem_support_iff.mpr (by rw [double_coeff];exact mem_support_iff.mp hm))
  rw [map_add] at ht
  omega

theorem matrix_close {R : Type} [CommRing R] {I : Ideal R} {r s u v : R}
    (h : r*v - s*u = 1) (hr : r - 1 ∈ I) (hs : s ∈ I) (hu : u ∈ I) (hv : v - 1 ∈ I)
    (i j : Fin 2) : matrix r s u v h i j - (1 : Mat R) i j ∈ I := by
  fin_cases i <;> fin_cases j <;> simp [matrix,hr,hs,hu,hv]

variable [CharP K 2]

def family : Mat (P K) :=
  matrix (1 + X 0 * X 1) (X 0 ^ 2) (X 1 ^ 2) (1 + X 0 * X 1) (by
    rw [← pow_two,CharTwo.add_sq,one_pow,mul_pow,add_sub_cancel_right])

theorem family_eval (p : P K) : evaluate K (family K) (bc K p) = double (Fin 2) K p := by
  have h : (evaluate K (family K)).comp (bc K) = double (Fin 2) K := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,bc_X,double_X]
    fin_cases i
    · exact eval_entry K (family K) 0 1
    · exact eval_entry K (family K) 1 0
  exact DFunLike.congr_fun h p

theorem family_fixed (x : Coord K) :
    evaluate K (family K) ((group K).σ x) = evaluate K (family K) x := by
  have h : (evaluate K (family K)).comp (group K).σ = evaluate K (family K) := by
    apply hom_ext
    intro i j
    rw [AlgHom.comp_apply]
    fin_cases i <;> fin_cases j
    · change evaluate K (family K) ((group K).σ (a K)) = evaluate K (family K) (a K)
      rw [σ_a,a,e,eval_entry,eval_entry]
      rfl
    · exact congrArg _ (σ_b K)
    · exact congrArg _ (σ_c K)
    · change evaluate K (family K) ((group K).σ (e K)) = evaluate K (family K) (e K)
      rw [σ_e,a,e,eval_entry,eval_entry]
      rfl
  exact DFunLike.congr_fun h x

theorem family_order {n : ℕ} {z : Coord K} (hz : z ∈ (group K).m^n) :
    evaluate K (family K) z ∈ O K ^ (2*n) := by
  rw [pow_mul]
  refine evaluation_order K _ ?_ hz
  have h : (X 0 * X 1 : P K) ∈ O K ^ 2 :=
    Local.homogeneous_origin ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
  unfold family
  apply matrix_close
  · rwa [add_sub_cancel_left]
  · exact Ideal.pow_mem_pow (X_origin _) _
  · exact Ideal.pow_mem_pow (X_origin _) _
  · rwa [add_sub_cancel_left]

end
end CharTwo.SL2
