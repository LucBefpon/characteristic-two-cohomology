import PhaseTwo.ManuscriptLateSpinTable

/-! # Corollaries 12.4 and 12.5, the spin character and opposite-root coefficients -/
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

def character := (c.coords.2 (Pi.single c.endNode 1)).choose

theorem character_eval (x : Node d) :
    Lattice.pair c.character (d.coroot x.val) = if x = c.endNode then 1 else 0 :=
  (congrFun (c.coords.2 (Pi.single c.endNode 1)).choose_spec x).trans (Pi.single_apply _ _ _)

theorem twice_character : c.character + c.character = ∑ i, c.u i := by
  apply c.coords.1
  funext x
  change Lattice.pair _ _ = Lattice.pair _ _
  rw [add_pair,c.character_eval,Lattice.sum_pair]
  obtain ⟨i,rfl⟩ := c.s.surjective x
  by_cases h : i = last c.size
  · subst i
    rw [ite_eq_left rfl]
    cases alt
    · simp [(c.B rfl).endPair]
    simp [(c.D rfl).endPair,Finset.sum_add_distrib]
  rw [ite_eq_right (c.s.injective.ne h)]
  have hn : i.val+1 < n := by
    simp only [last,Fin.ext_iff] at h
    omega
  simp [c.eval i ⟨_,hn⟩ rfl,Finset.sum_sub_distrib]

def sign (a : Slot n) : ℤ := if a.2 then 1 else -1

theorem sign_sum (a : Slot n) : (∑ i, signAt a i) = sign a := by simp [signAt,sign]

variable [Infinite K]

theorem metric_slot (a : Slot n) (i : Fin n) :
    d.metric (c.u i) (c.weight a) = signAt a i * c.length := by
  obtain ⟨j,_|_⟩ := a
  · rw [show c.weight (j,false) = -c.u j from rfl,metric_neg_right,c.orthogonal]
    simp [signAt,eq_comm];split <;> simp
  rw [show c.weight (j,true) = c.u j from rfl,c.orthogonal]
  simp [signAt,eq_comm]

theorem slot_norm (a : Slot n) : d.metric (c.weight a) (c.weight a) = c.length := by
  obtain ⟨i,_|_⟩ := a
  · change d.metric (-c.u i) (-c.u i) = _
    rw [d.metric_neg,metric_neg_right,neg_neg,c.norm]
  exact c.norm i

theorem short_pair (ha : c.weight a ∈ d.roots) (i : Fin n) :
    Lattice.pair (c.u i) (d.coroot (c.weight a)) = 2 * signAt a i := by
  have h := d.metric_pair ha (c.u i)
  rw [c.slot_norm,c.metric_slot,← mul_assoc] at h
  exact mul_right_cancel₀ c.positive_length.ne' h

theorem long_norm (hab : a.1 ≠ b.1) :
    d.metric (c.weight a + c.weight b) (c.weight a + c.weight b) = 2*c.length := by
  have h : d.metric (c.weight a) (c.weight b) = 0 := by
    have h₀ := c.metric_slot b a.1
    rw [signAt,ite_eq_right hab.symm,zero_mul] at h₀
    rw [Chain.weight]
    split
    · exact h₀
    rw [d.metric_neg,h₀,neg_zero]
  rw [d.index_metric_add,metric_add_right,metric_add_right,c.slot_norm,c.slot_norm,
    d.metric_symm (c.weight b) (c.weight a),h]
  ring

theorem long_pair (hab : a.1 ≠ b.1) (ha : c.weight a + c.weight b ∈ d.roots) (i : Fin n) :
    Lattice.pair (c.u i) (d.coroot (c.weight a + c.weight b)) = signAt a i + signAt b i := by
  have h := d.metric_pair ha (c.u i)
  rw [c.long_norm hab,metric_add_right,c.metric_slot,c.metric_slot,← add_mul,← mul_assoc,
    mul_comm _ 2,mul_assoc] at h
  apply mul_right_cancel₀ c.positive_length.ne'
  omega

theorem short_character (ha : c.weight a ∈ d.roots) :
    Lattice.pair c.character (d.coroot (c.weight a)) = sign a := by
  have h := congrArg (fun x => Lattice.pair x (d.coroot (c.weight a))) c.twice_character
  simp only [add_pair,Lattice.sum_pair,c.short_pair ha,← Finset.mul_sum,sign_sum] at h
  omega

theorem long_character (hab : a.1 ≠ b.1) (ha : c.weight a + c.weight b ∈ d.roots) :
    Lattice.pair c.character (d.coroot (c.weight a + c.weight b)) =
      if a.2 = b.2 then sign a else 0 := by
  have h := congrArg (fun x => Lattice.pair x (d.coroot (c.weight a + c.weight b))) c.twice_character
  simp only [add_pair,Lattice.sum_pair,c.long_pair hab ha,Finset.sum_add_distrib,sign_sum] at h
  simp only [sign] at h ⊢
  split_ifs at * <;> grind

end Diagram
end
end PhaseTwo.ManuscriptLate.Orthogonal
