import CharTwo.SymbolPathOrder

/-!
# Correcting equivariant curves by root parameters

For any nonzero weight a there are no tangent weights n a with n > 2,
by the integral coroot identity. Correcting an equivariant curve with
root parameters in degrees one and two thus suffices to express all
of its points inside the indicated subgroup.
-/
namespace CharTwo.AffineGroup.Flag.Path
open Polynomial CharTwo.Lattice Point
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {a : F.P} {P Q : G.Point K[X]} {n : ℕ}

theorem high_zero (hs : d.RootSupport) (ha : a ≠ 0) (hn : 2 < n) {v : G.lie}
    (hv : F.T.Weight ((n : ℤ) • a) v) : v = 0 := by
  by_contra hx
  have hu := hs _ (smul_ne_zero (by omega : (n : ℤ) ≠ 0) ha) v hx hv
  apply Nat.not_dvd_of_pos_of_lt (by decide) hn
  apply Int.natCast_dvd_natCast.mp
  rcases hu with h|h
  · have he := (d.reflection _ h).1
    rw [smul_pair] at he
    exact ⟨_,he.symm⟩
  · have he := (d.reflection _ h).1
    rw [neg_pair,smul_pair,← mul_neg] at he
    exact ⟨_,he.symm⟩

theorem extend_flat (hn : 0 < n) (hf : Flat P n)
    (h : ∀ z, (P.eval z).coeff n = 0) : Flat P (n+1) := by
  intro z i hi hi'
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt|rfl
  · exact hf z i hi hlt
  · exact h z

variable [Infinite K]

theorem Scaled.identity (h : Scaled F a P) (hs : d.RootSupport) (ha : a ≠ 0)
    (hf : Flat P 3) : P = 1 := by
  have he : ∀ n, 3 ≤ n → Flat P n := by
    refine Nat.le_induction hf ?_
    intro n hn ih
    have hv := high_zero hs ha (by omega : 2 < n) (tangent_weight h (by omega : 0 < n) ih)
    exact extend_flat (by omega) ih fun z => congrArg (fun v : G.lie => v.val.lin z) hv
  apply Point.ext
  apply AlgHom.ext
  intro z
  rw [Point.one_eval,Polynomial.algebraMap_eq]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  change (P.eval z).coeff i = (C _).coeff i
  rw [coeff_C]
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl,h.zero]
  · rw [ite_eq_right hi]
    exact he (i+3) (by omega) z i (by omega) (by omega)

variable (q : F.Parameter ((n : ℤ) • a)) (c : K)

/-- Reparameterization by c times the nth power. -/
def correction : G.Point K[X] :=
  Point.extend (expand K n) (Point.extend (aeval (C c * X)) q.path)

theorem correction_eval (z : A) :
    (correction q c).eval z = expand K n ((q.path.eval z).comp (C c * X)) := by
  rw [correction,Point.extend_eval,Point.extend_eval,aeval_def,Polynomial.algebraMap_eq]
  rfl

theorem correction_at (x : K) : specializeAt x (correction q c) = q.u (c*x^n) := by
  apply Point.ext
  apply AlgHom.ext
  intro z
  rw [specializeAt_eval,correction_eval,expand_eq_comp_X_pow,eval_comp,eval_comp,
    eval_mul,eval_C,eval_X,eval_pow,eval_X,← specializeAt_eval,q.path_at]

theorem correction_scaled (hn : 0 < n) : Scaled F a (correction q c) where
  center := by rw [correction_at,zero_pow hn.ne',mul_zero,q.zero]
  scaling t x := by
    rw [correction_at,correction_at,q.scales,character_smul,zpow_natCast,
      Units.val_pow_eq_pow_val,mul_pow,mul_left_comm]

theorem correction_flat (hn : 0 < n) : Flat (correction q c) n := by
  intro z i hi hi'
  rw [correction_eval,coeff_expand hn,ite_eq_right (Nat.not_dvd_of_pos_of_lt hi hi')]

variable [CharP K 2]

theorem correction_coeff (hn : 0 < n) (z : A) :
    ((correction q c).eval z).coeff n = c * q.vector.val.lin z := by
  rw [correction_eval,coeff_expand hn,ite_eq_left (dvd_refl _),Nat.div_self hn,
    comp_C_mul_X_coeff,pow_one,q.vector_apply,mul_comm]

theorem correction_step (h : Scaled F a P) (hn : 0 < n) (hf : Flat P n)
    (he : tangent h hn hf = c • q.vector) : Flat (P * correction q c) (n+1) := by
  intro z i hi hi'
  rw [h.product_coeff (correction_scaled q c hn) hi
    (fun b j hj hji => hf b j hj (by omega))]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hl|rfl
  · rw [hf z i hi hl,correction_flat q c hn z i hi hl,add_zero]
  · rw [← tangent_apply h hn hf,he,correction_coeff q c hn]
    exact CharTwo.add_self_eq_zero _

end
end CharTwo.AffineGroup.Flag.Path
