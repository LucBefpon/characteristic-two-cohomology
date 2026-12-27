import CharTwo.SymbolPGLJets
import CharTwo.SymbolJetCoefficients

/-!
# The missing diagonal direction

The diagonal SL₂-point with upper entry 1+T modulo T³ maps to the identity
modulo T². Its coefficient of T² is therefore a genuine tangent vector on
the quotient and pairs to one with the symbol of a².
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup Symbol.Jets Polynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

abbrev W := Trunc K 3
abbrev first : W K := cut K 3 (1 + (X : K[X]))
abbrev last : W K := cut K 3 (1 + (X : K[X]) + X^2)

theorem diag_det : first K * last K - 0 * 0 = 1 := by
  rw [zero_mul,sub_zero,first,last,←map_mul,add_mul,one_mul,mul_add,mul_add,mul_one,
    ←pow_two,mul_comm (X : K[X]) (_^2),←pow_succ]
  have hX : cut K 3 ((X : K[X])^3) = 0 := cut_zero_iff.mpr dvd_rfl
  simp only [map_add,hX,add_zero,map_one]
  rw [add_assoc,add_assoc,←add_assoc (cut K 3 X),twice K,add_zero]

def diagonal : A K →ₐ[K] W K :=
  SL2.evaluate K (SL2.matrix (first K) 0 0 (last K) (diag_det K))

theorem diag_entries (i : I) :
    read K K 3 0 (diagonal K (x K i)) = (S K).ε (x K i) ∧
    read K K 3 1 (diagonal K (x K i)) = (S K).ε (x K i) := by
  obtain ⟨i,j⟩ := i
  rw [diagonal,x,SL2.eval_entry,SL2.counit]
  fin_cases i <;> fin_cases j
  · change read K K 3 0 (first K) = 1 ∧ read K K 3 1 (first K) = 1
    rw [first,read_cut (by decide : 0<3),read_cut (by decide : 1<3)]
    simp [coeff_one]
  · exact ⟨map_zero _,map_zero _⟩
  · exact ⟨map_zero _,map_zero _⟩
  · change read K K 3 0 (last K) = 1 ∧ read K K 3 1 (last K) = 1
    rw [last,read_cut (by decide : 0<3),read_cut (by decide : 1<3)]
    simp [coeff_X_pow,coeff_one]

abbrev diag := (diagonal K).comp (incl K)

theorem diag_origin (z : B K) : read K K 3 0 (diag K z) = (group K).ε z := by
  have he : (origin K K (by decide : 0 < 3)).comp (diagonal K) = (S K).ε := by
    apply SL2.hom_ext
    intro i j
    rw [AlgHom.comp_apply,←read_origin]
    exact (diag_entries K (i,j)).1
  rw [read_origin (by decide : 0 < 3)]
  exact DFunLike.congr_fun he (incl K z)

omit [CharP K 2] in
theorem read_product (x y : W K) :
    read K K 3 1 (x*y) = read K K 3 0 x * read K K 3 1 y +
      read K K 3 1 x * read K K 3 0 y := by
  rw [read_mul (by decide : 1 < 3),Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero,Finset.sum_singleton]

theorem diag_first (z : B K) : read K K 3 1 (diag K z) = 0 := by
  induction z using q_induction K with
  | gen i j =>
    rw [diag,AlgHom.comp_apply,incl_q,map_mul,read_product,
      (diag_entries K i).1,(diag_entries K i).2,(diag_entries K j).1,(diag_entries K j).2,
      twice K]
  | scalar r =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,read_one (by decide : 1 < 3),
      ite_eq_right one_ne_zero,smul_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul a b ha hb => rw [map_mul,read_product,ha,hb,zero_mul,mul_zero,add_zero]

omit [CharP K 2] in
theorem read_second (x y : W K) :
    read K K 3 2 (x*y) = read K K 3 0 x * read K K 3 2 y +
      (read K K 3 1 x * read K K 3 1 y + read K K 3 2 x * read K K 3 0 y) := by
  rw [read_mul (by decide : 2 < 3),Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]

def diagSlope : B K →ₗ[K] K := (read K K 3 2).comp (diag K).toLinearMap

theorem diag_derives : DerivesAt (1 : (group K).Point K) (diagSlope K) := by
  intro a b
  simp only [diagSlope,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,read_second,
    diag_first,diag_origin,zero_mul,zero_add,Point.one_eval,Algebra.algebraMap_self_apply]
  rw [mul_comm _ ((group K).ε b)]

def diagonalPoint : Q K →ₐ[K] K := (group K).ofVector (diagSlope K)

theorem eval_diag (z : B K) :
    diagonalPoint K (J K z) = read K K 3 2 (diag K z) :=
  LinearMap.congr_fun ((group K).vector_ofVector (diag_derives K)) z

theorem diag_l : diagonalPoint K (l K) = 1 := by
  rw [l,eval_diag,diag,AlgHom.comp_apply,aa,incl_q,map_mul,x,diagonal,SL2.eval_entry]
  change read K K 3 2 (first K * first K) = 1
  rw [←pow_two,first,←map_pow,read_cut (by decide : 2 < 3),AffineGroup.add_sq K,one_pow]
  simp [coeff_one]

theorem diag_u : diagonalPoint K (u K) = 0 := by
  rw [u,eval_diag,diag,AlgHom.comp_apply,ab,incl_q,map_mul,x,x,diagonal,
    SL2.eval_entry,SL2.eval_entry]
  change read K K 3 2 (first K * 0) = 0
  rw [mul_zero,map_zero]

theorem diag_v : diagonalPoint K (v K) = 0 := by
  rw [v,eval_diag,diag,AlgHom.comp_apply,ac,incl_q,map_mul,x,x,diagonal,
    SL2.eval_entry,SL2.eval_entry]
  change read K K 3 2 (first K * 0) = 0
  rw [mul_zero,map_zero]

theorem l_ne : l K ≠ 0 := fun h => one_ne_zero
  ((diag_l K).symm.trans ((congrArg (diagonalPoint K) h).trans (map_zero _)))

end
end CharTwo.PGL2
