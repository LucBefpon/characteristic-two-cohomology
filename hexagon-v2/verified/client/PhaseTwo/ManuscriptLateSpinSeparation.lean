import PhaseTwo.ManuscriptLateSpinAllRoots

/-! # Corollaries 12.4 and 12.5, support of coefficient functions on the vector representation -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
namespace Diagram
variable (c : Diagram d n alt)
variable [Infinite K] {u v : Slot n}

theorem same_axis (h : a.1 = b.1) : a = b ∨ a = mate b := by
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  change i = j at h
  subst j
  cases s <;> cases t <;> simp [mate]

theorem long_nonzero (hab : a.1 ≠ b.1) : c.weight a + c.weight b ≠ 0 := by
  intro he
  have h := c.long_norm hab
  rw [he,metric_zero] at h
  have := c.positive_length
  omega

theorem long_short (hab : a.1 ≠ b.1) : c.weight a + c.weight b ≠ c.weight u := by
  intro he
  have h := c.long_norm hab
  rw [he,c.slot_norm] at h
  have := c.positive_length
  omega

theorem long_unique (hab : a.1 ≠ b.1) (huv : u.1 ≠ v.1)
    (he : c.weight a + c.weight b = c.weight u + c.weight v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have h := congrArg (d.metric (c.u a.1)) he
  simp only [metric_add_right,c.metric_slot,← add_mul] at h
  have hi := mul_right_cancel₀ c.positive_length.ne' h
  have ha : a = u ∨ a = v := by
    rw [signAt,ite_eq_left rfl,signAt,ite_eq_right hab.symm,add_zero,signAt,signAt] at hi
    split_ifs at hi <;> grind [Prod.ext]
  rcases ha with rfl|rfl
  · exact .inl ⟨rfl,c.injective (add_left_cancel he)⟩
  rw [add_comm] at he
  exact .inr ⟨rfl,c.injective (add_right_cancel he)⟩

theorem short_string {m : ℕ} (hm : m ≠ 0)
    (h : c.weight a - c.weight b = m • c.weight u) :
    a = u ∧ b = mate u ∧ m = 2 := by
  have h' := congrArg (d.metric (c.u u.1)) h
  rw [← natCast_zsmul (c.weight u) m,metric_smul_right,metric_sub_right,
    c.metric_slot,c.metric_slot,c.metric_slot,← sub_mul,← mul_assoc] at h'
  have he := mul_right_cancel₀ c.positive_length.ne' h'
  have haxis (i : Fin n) (hi : i ≠ u.1) : signAt a i = signAt b i := by
    have hh := congrArg (d.metric (c.u i)) h
    rw [← natCast_zsmul (c.weight u) m,metric_smul_right,metric_sub_right,c.metric_slot,
      c.metric_slot,c.metric_slot,show signAt u i = 0 by rw [signAt,ite_eq_right hi.symm],zero_mul,mul_zero,sub_eq_zero] at hh
    exact mul_right_cancel₀ c.positive_length.ne' hh
  have ha : a.1 = u.1 := by
    by_contra hn
    have he' := haxis a.1 hn
    simp only [signAt] at he he'
    split_ifs at he he' <;> grind
  have hb : b.1 = u.1 := by
    by_contra hn
    have he' := haxis b.1 hn
    simp only [signAt] at he'
    split_ifs at he' <;> grind
  simp only [signAt,ha,hb,ite_true,mul_ite,mul_neg,mul_one] at he
  split_ifs at he <;> grind [Prod.ext,mate]

theorem short_not_sum (hab : a ≠ b) : c.weight a + c.weight b ≠ c.weight u := by
  by_cases h : a.1 = b.1
  · rw [(same_axis h).resolve_left hab,c.weight_mate,neg_add_cancel]
    exact (c.weight_ne u).symm
  exact c.long_short h

end Diagram
end
end PhaseTwo.ManuscriptLate.Orthogonal
