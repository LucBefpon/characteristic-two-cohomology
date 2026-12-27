import PhaseTwo.ManuscriptLateSpinPolarLong

/-! # Corollaries 12.4 and 12.5, vanishing of pairings between unrelated weights -/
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

theorem P_orth (hx : F.T.Weight α x) (hy : F.T.Weight β y) (he : α+β ≠ 0)
    (a b : Slot n) : M.P x a b * M.P y (mate a) (mate b) = 0 := by
  by_contra hn
  rw [M.P_weight hx (left_ne_zero_of_mul hn),M.P_weight hy (right_ne_zero_of_mul hn),
    M.c.weight_mate,M.c.weight_mate,← neg_add,add_neg_cancel] at he
  exact he rfl

theorem v_orth (hx : F.T.Weight α x) (hy : F.T.Weight β y) (he : α+β ≠ 0)
    (a : Slot n) : M.v x a * M.v y (mate a) = 0 := by
  by_contra hn
  rw [M.v_weight hx (left_ne_zero_of_mul hn),M.v_weight hy (right_ne_zero_of_mul hn),
    M.c.weight_mate,add_neg_cancel] at he
  exact he rfl

omit [CharP K 2] [IsAlgClosed K] in
private theorem sum_zero {a b : K} (ha : a = 0) (hb : b = 0) : a + b = 0 := by
  rw [ha,hb,add_zero]

theorem B_orth (hx : F.T.Weight α x) (hy : F.T.Weight β y) (he : α+β ≠ 0) :
    M.B x y = 0 := by
  rw [B,evenPair,polar]
  apply sum_zero
  · apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · exact sum_zero (M.P_orth hx hy he (e i) (e j)) (M.P_orth hx hy he (f i) (f j))
    rfl
  apply Finset.sum_eq_zero
  exact fun i _ => sum_zero (M.v_orth hx hy he (e i)) (M.v_orth hx hy he (f i))

theorem toral_P (hx : F.T.Weight 0 x) (hab : a.1 ≠ b.1) : M.P x a b = 0 := by
  by_contra hn
  exact M.c.long_nonzero hab (M.P_weight hx hn).symm

theorem toral_v (hx : F.T.Weight 0 x) (a : Slot n) : M.v x a = 0 := by
  by_contra hn
  exact M.c.weight_ne a (M.v_weight hx hn).symm

theorem B_toral (hx : F.T.Weight 0 x) (y : G.lie) : M.B x y = 0 := by
  rw [B,show polar (M.v x) (M.v y) = 0 by simp [polar,M.toral_v hx],add_zero]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split
  · next h =>
      rw [M.toral_P (a := e i) (b := e j) hx h.ne,M.toral_P (a := f i) (b := f j) hx h.ne,
        zero_mul,zero_mul,add_zero]
  rfl

theorem Q_weight (hx : F.T.Weight α x) : M.Q x = 0 := by
  rw [Q,quad,half]
  by_cases h : α = 0
  · subst α
    rw [show (∑ i, M.v x (e i) * M.v x (f i)) = 0 by simp [M.toral_v hx],add_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · next hi => rw [M.toral_P (a := e i) (b := e j) hx hi.ne,zero_mul]
    rfl
  have hn : α + α ≠ 0 := by
    intro he
    have h₂ : (2:ℤ) = 0 := smul_left_injective ℤ h (by simpa only [two_smul,zero_smul] using he)
    omega
  apply sum_zero
  · apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · exact M.P_orth hx hx hn (e i) (e j)
    rfl
  apply Finset.sum_eq_zero
  exact fun i _ => M.v_orth hx hx hn (e i)

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
