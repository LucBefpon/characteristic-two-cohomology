import CharTwo.LocalChain

/-!
# Prime flags through polynomial points

Freeze the coordinates one at a time at the specified point, using
the ideals of the resulting linear spaces. Every inclusion is strict.
-/

namespace CharTwo.Local
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {I K : Type} [Finite I] [Field K] (x : I → K)

def freeze (n : ℕ) : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  aeval (fun i => if (Finite.equivFin I i).val < n then C (x i) else X i)

theorem freeze_X (n : ℕ) (i : I) : freeze x n (X i) =
    if (Finite.equivFin I i).val < n then C (x i) else X i := aeval_X _ _

theorem freeze_C (n : ℕ) (a : K) : freeze x n (C a) = C a :=
  (freeze x n).commutes a

theorem freeze_comp {m n : ℕ} (h : m ≤ n) (p : MvPolynomial I K) :
    freeze x n (freeze x m p) = freeze x n p := by
  have he : (freeze x n).comp (freeze x m) = freeze x n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, freeze_X]
    split
    next hi => rw [freeze_C, freeze_X, ite_eq_left (hi.trans_le h)]
    next => rfl
  exact DFunLike.congr_fun he p

def flag (n : ℕ) : PrimeSpectrum (MvPolynomial I K) :=
  ⟨RingHom.ker (freeze x n), RingHom.ker_isPrime _⟩

theorem flag_point (n : ℕ) : (flag x n).asIdeal ≤ RingHom.ker (aeval (R := K) x) := by
  have he : (aeval x).comp (freeze x n) = aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, freeze_X, aeval_X]
    split
    · rw [aeval_C, Algebra.algebraMap_self_apply]
    · rw [aeval_X]
  intro p hp
  change freeze x n p = 0 at hp
  exact (DFunLike.congr_fun he p).symm.trans ((congrArg (aeval x) hp).trans (map_zero _))

theorem flag_strict {m n : ℕ} (h : m < n) (hn : n ≤ Nat.card I) : flag x m < flag x n := by
  apply lt_of_le_not_ge
  · intro p hp
    change freeze x m p = 0 at hp
    change freeze x n p = 0
    rw [← freeze_comp x h.le, hp, map_zero]
  · intro he
    let i := (Finite.equivFin I).symm ⟨m,h.trans_le hn⟩
    have hi : (Finite.equivFin I i).val = m := congrArg Fin.val ((Finite.equivFin I).apply_symm_apply _)
    have hp : X i - C (x i) ∈ (flag x n).asIdeal := by
      change freeze x n (X i - C (x i)) = 0
      rw [map_sub, freeze_X, freeze_C, hi, ite_eq_left h, sub_self]
    have hz : freeze x m (X i - C (x i)) = 0 := he hp
    rw [map_sub, freeze_X, freeze_C, hi, ite_eq_right (lt_irrefl m), sub_eq_zero] at hz
    have hf := congrArg (aeval (fun _ : I => x i + 1)) hz
    rw [aeval_X, aeval_C, Algebra.algebraMap_self_apply] at hf
    exact one_ne_zero (add_left_cancel (hf.trans (add_zero _).symm))

theorem poly_point_dim (P : Ideal (MvPolynomial I K)) [P.IsPrime]
    (h : RingHom.ker (aeval (R := K) x) ≤ P) :
    ringKrullDim (Localization.AtPrime P) = ↑(Nat.card I) := by
  apply le_antisymm
  · have h₀ : ringKrullDim K = ↑(0 : ℕ) := by
      rw [Nat.cast_zero, ← ringKrullDimZero_iff_ringKrullDim_eq_zero]
      infer_instance
    refine (at_dim_le P).trans ?_
    rw [mvpoly_dim I h₀, add_zero]
  · apply (le_at_dim_iff P).mpr
    let p : LTSeries (PrimeSpectrum (MvPolynomial I K)) :=
      ⟨Nat.card I, fun i => flag x i.val,
        fun i => flag_strict x (Nat.lt_succ_self i.val) i.isLt⟩
    exact ⟨p, rfl, (flag_point x _).trans h⟩

end
end CharTwo.Local
