import PhaseTwo.ManuscriptLateSpinPaths

/-! # Corollaries 12.4 and 12.5, the two opposite short-root coefficients -/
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

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem reflection_zero (ha : M.c.weight a ∈ d.roots) (r : d.Root (M.c.weight a)) :
    M.V.op r.n (vec K a) a = 0 := by
  by_contra hn
  have hne : M.c.weight a ≠ -M.c.weight a := by
    rw [← M.c.weight_mate]
    exact fun he => mate_ne a (M.c.injective he.symm)
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  obtain ⟨u,hu,hf⟩ := r.implements t
  have hg : F.T.τ t * r.n = r.n * F.T.τ u := by
    rw [← hu,mul_assoc,← mul_assoc r.n,mul_inv_cancel,one_mul]
  have hv := congrArg (fun g => M.V.op g (vec K a) a) hg
  simp only [M.V.mul,M.scale,M.weights.scale,map_smul,Pi.smul_apply,smul_eq_mul] at hv
  specialize hf (M.c.weight a)
  rw [d.reflection_neg _ ha] at hf
  exact ht ((Units.ext (mul_right_cancel₀ hn hv)).trans hf.symm)

theorem short_product (ha : M.c.weight a ∈ d.roots) (r : d.Root (M.c.weight a)) :
    M.v r.plus.vector a * M.v r.minus.vector (mate a) = 1 := by
  obtain ⟨h₁,h₂⟩ := M.short_act (p := r.plus) (a := a) rfl
  have h₃ := (M.short_act (p := r.minus) (M.c.weight_mate a).symm).2
  rw [mate_mate] at h₃
  have hh := M.reflection_zero ha r
  rw [r.representative,M.V.mul,M.V.mul,h₁,h₃,map_add,map_smul,h₁,h₂] at hh
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vec,Pi.single_eq_same,
    Pi.single_eq_of_ne (Ne.symm (mate_ne a)),zero_add,mul_one] at hh
  apply (frobenius K 2).injective
  rw [frobenius_def,frobenius_def,one_pow,mul_pow,mul_comm]
  exact add_left_cancel (a := (1 : K)) (hh.trans (CharTwo.add_self_eq_zero 1).symm)

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
