import PhaseTwo.ManuscriptLateSpinPolar

/-! # Corollaries 12.4 and 12.5, polar form on a long root -/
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

theorem B_long_of_lt (hx : F.T.Weight (M.c.weight a + M.c.weight b) x) (h : a.1 < b.1)
    (y : G.lie) :
    M.B x y = if a.2 = b.2 then M.P x a b * M.P y (mate a) (mate b) else 0 := by
  have hz (i j : Fin n) (hij : i < j) (hd : i ≠ a.1 ∨ j ≠ b.1) (s : Bool) :
      M.P x (i,s) (j,s) = 0 := by
    by_contra hn
    rcases M.long_support hx h.ne hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact hd.elim (fun he => he (congrArg Prod.fst h₁.symm))
        fun he => he (congrArg Prod.fst h₂.symm)
    rw [h₁,h₂] at h
    exact (lt_asymm hij h)
  rw [B,show polar (M.v x) (M.v y) = 0 by simp [polar,M.long_v hx h.ne],add_zero,
    evenPair,Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b.1 (Finset.mem_univ _)]
    · rw [ite_eq_left h,M.long_entry hx h.ne (e _) (e _),M.long_entry hx h.ne (f _) (f _)]
      obtain ⟨i,_|_⟩ := a <;> obtain ⟨j,_|_⟩ := b <;>
        simp [e,f,mate,show i ≠ j from h.ne]
    intro j _ hj
    split
    · next hij =>
        rw [hz _ _ hij (.inr hj) false,hz _ _ hij (.inr hj) true,zero_mul,zero_mul,add_zero]
    rfl
  intro i _ hi
  apply Finset.sum_eq_zero
  intro j _
  split
  · next hij => rw [hz _ _ hij (.inl hi) false,hz _ _ hij (.inl hi) true,zero_mul,zero_mul,add_zero]
  rfl

theorem B_long (hx : F.T.Weight (M.c.weight a + M.c.weight b) x) (h : a.1 ≠ b.1)
    (y : G.lie) :
    M.B x y = if a.2 = b.2 then M.P x a b * M.P y (mate a) (mate b) else 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact M.B_long_of_lt hx h _
  rw [add_comm] at hx
  rw [M.B_long_of_lt hx h,M.P_symm x,M.P_symm y]
  simp only [eq_comm (a := b.2)]

theorem B_short (hx : F.T.Weight (M.c.weight a) x) (y : G.lie) :
    M.B x y = M.v x a * M.v y (mate a) := by
  have hv : M.v x = M.v x a • vec K a := by
    funext j
    rw [M.short_entry hx]
    by_cases h : j = a
    · simp [h,vec]
    simp [vec,h,Ne.symm h]
  conv_lhs => rw [B,show M.evenPair x y = 0 by simp [evenPair,M.short_P hx],zero_add,hv,polar_smul,polar_vec]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
