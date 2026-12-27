import PhaseTwo.ManuscriptLateSpinEntries

/-! # Corollaries 12.4 and 12.5, short roots in the vector action -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

open Polynomial

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem path_value (p : F.Parameter α) (f : A) (t : K) :
    (p.path.eval f).eval t = (p.u t).eval f := by
  change (Point.specializeAt t p.path).eval f = _
  rw [p.path_at]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem path_weight (p : F.Parameter α) {f : A} {m : ℕ}
    (hn : (p.path.eval f).coeff m ≠ 0)
    (he : ∀ u, (AffineGroup.conjugate (F.T.τ u)⁻¹).pull f = (character β u : K) • f) :
    β = m • α := by
  by_contra h
  obtain ⟨u,hu⟩ := Lattice.separate (K := K) h
  have hh : (character β u : K) • p.path.eval f =
      (p.path.eval f).comp (C (character α u : K) * X) := by
    apply Polynomial.funext
    intro t
    rw [← map_smul,← he,eval_comp,eval_mul,eval_C,eval_X,path_value,path_value,localAd_pull,
      p.scales]
  have hv := congrArg (fun q : K[X] => q.coeff m) hh
  simp only [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,Arc.coeff_comp_mul] at hv
  apply hu
  rw [character_nsmul]
  exact Units.ext (mul_right_cancel₀ hn hv)

variable {p : F.Parameter α}

theorem short_v (hα : α = M.c.weight a) :
    (p.u 1).eval (M.w (mate a)) = M.v p.vector a := by
  have h : p.path.eval (M.w (mate a)) = C (M.v p.vector a) * X ^ 1 := by
    ext m
    rw [coeff_C_mul_X_pow,v,jetCovector_apply,p.vector_apply]
    split
    · next he => rw [he]
    next hs =>
      by_contra hn
      have he := path_weight p hn (M.w_conjugate (mate a))
      rw [M.c.weight_mate,neg_neg,hα] at he
      have hi : (1:ℤ) = (m:ℤ) := smul_left_injective ℤ (M.c.weight_ne a) (by
        simpa only [one_smul,natCast_zsmul] using he)
      omega
  rw [← path_value,h,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]

theorem short_mat (hα : α = M.c.weight a) (b u : Slot n) (h : b = mate a → u ≠ a) :
    M.V.op (p.u 1) (vec K b) u = vec K b u := by
  have he : p.path.eval (M.V.mat b u) = C (vec K b u) := by
    ext m
    by_cases hm : m = 0
    · rw [hm,coeff_zero_eq_eval_zero,path_value,p.zero,Point.one_eval,
        Algebra.algebraMap_self_apply,M.mat_one,coeff_C_zero]
    rw [coeff_C,ite_eq_right hm]
    by_contra hn
    have hv := path_weight p hn (M.mat_conjugate u b)
    rw [hα] at hv
    obtain ⟨h₁,h₂,_⟩ := M.c.short_string hm hv
    exact h h₂ h₁
  rw [← M.V.matrix,← path_value,he,eval_C]

theorem short_act (hα : α = M.c.weight a) :
    M.V.op (p.u 1) (vec K a) = vec K a ∧
    M.V.op (p.u 1) (vec K (mate a)) = vec K (mate a) + (M.v p.vector a)^2 • vec K a := by
  constructor
  · exact funext fun i => M.short_mat hα a i fun h => ((mate_ne a) h.symm).elim
  let u := M.V.op (p.u 1) (vec K (mate a))
  have he : u = vec K (mate a) + u a • vec K a := by
    funext j
    by_cases hj : j = a
    · subst j
      simp [vec,Ne.symm (mate_ne a)]
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,show vec K a j = 0 by
      simp [vec,hj],mul_zero,add_zero]
    exact M.short_mat hα _ _ fun _ => hj
  have hv : (M.v p.vector a)^2 = u a := by
    rw [← M.short_v hα,← map_pow,M.sq,M.V.defect_eval]
    change quad u = u a
    conv_lhs => rw [he]
    rw [quad_add,quad_smul,quad_vec,quad_vec,polar_vec,mate_mate,Pi.smul_apply]
    simp [vec]
  rw [hv]
  exact he

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
