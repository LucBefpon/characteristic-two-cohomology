import PhaseTwo.ManuscriptLateSpinShape

/-! # Corollaries 12.4 and 12.5, realizing every signed coordinate pair -/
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
variable [Infinite K]

theorem reflected (hs : d.RootSupport) (s : Node d) (h : α ∈ d.signedRoots) :
    d.rootReflection s.val α ∈ d.signedRoots :=
  (WeylInvolution.of_rootReflection hs.signed (node_root s)).signed_mem h

omit [Infinite K] in
theorem opposite (h : α ∈ d.signedRoots) : -α ∈ d.signedRoots := by
  rw [mem_signedRoots,neg_neg]
  exact ((d.mem_signedRoots _).mp h).symm

theorem all_short (hs : d.RootSupport) (ho : alt = false) (a : Slot n) :
    c.weight a ∈ d.signedRoots := by
  have h (i : Fin n) : c.u i ∈ d.signedRoots := by
    refine down_all (P := fun l => c.u l ∈ d.signedRoots) c.size ?_ ?_ i
    · rw [← (c.B ho).endRoot]
      exact (d.mem_signedRoots _).mpr (.inl (node_root _))
    intro j k hjk hk
    have he := reflected hs (c.s j) hk
    rwa [c.adjacent hjk,Equiv.swap_apply_right] at he
  obtain ⟨i,_|_⟩ := a
  · exact opposite (h i)
  exact h i

theorem last_long (hs : d.RootSupport) (s : Bool) :
    c.u (prev c.size) + c.weight (last c.size,s) ∈ d.signedRoots := by
  have h : c.u (prev c.size) - c.u (last c.size) ∈ d.signedRoots := by
    rw [← c.root _ _ (prev_last c.size)]
    exact (d.mem_signedRoots _).mpr (.inl (node_root _))
  cases s
  · exact h
  cases alt
  · have hp := prev_last c.size
    have hn : prev c.size ≠ last c.size := by omega
    have he := reflected hs c.endNode h
    rw [map_sub,c.endB rfl,c.endB rfl,ite_eq_right hn,ite_eq_left rfl,sub_neg_eq_add] at he
    exact he
  change c.u _ + c.u _ ∈ _
  rw [← (c.D rfl).endRoot]
  exact (d.mem_signedRoots _).mpr (.inl (node_root _))

theorem long_right (hs : d.RootSupport) (s : Bool) (h : i < last c.size) :
    c.u i + c.weight (last c.size,s) ∈ d.signedRoots := by
  refine down_all (P := fun j => j < last c.size →
    c.u j + c.weight (last c.size,s) ∈ d.signedRoots) c.size (fun hh => (lt_irrefl _ hh).elim) ?_ i h
  intro j k hjk ih hj
  have hp := prev_last c.size
  by_cases hk : k = last c.size
  · rw [show j = prev c.size by omega]
    exact c.last_long hs s
  have he := reflected hs (c.s j) (ih (by omega))
  have hw : d.rootReflection (c.s j).val (c.weight (last c.size,s)) = c.weight (last c.size,s) := by
    cases s <;> simp [Chain.weight,c.adjacent hjk,
      Equiv.swap_apply_of_ne_of_ne hj.ne.symm (Ne.symm hk)]
  rwa [map_add,c.adjacent hjk,Equiv.swap_apply_right,hw] at he

theorem long_ordered (hs : d.RootSupport) (s : Bool) (h : i < j) :
    c.u i + c.weight (j,s) ∈ d.signedRoots := by
  refine down_all (P := fun l => i < l → c.u i + c.weight (l,s) ∈ d.signedRoots)
    c.size (c.long_right hs s) ?_ j h
  intro k l hkl ih hk
  have he := reflected hs (c.s k) (ih (by omega))
  have hw : d.rootReflection (c.s k).val (c.weight (l,s)) = c.weight (k,s) := by
    cases s <;> simp [Chain.weight,c.adjacent hkl]
  rwa [map_add,c.adjacent hkl,Equiv.swap_apply_of_ne_of_ne hk.ne (by omega),hw] at he

theorem all_long (hs : d.RootSupport) (hab : a.1 ≠ b.1) :
    c.weight a + c.weight b ∈ d.signedRoots := by
  have h (a b : Slot n) (ha : a.1 < b.1) : c.weight a + c.weight b ∈ d.signedRoots := by
    obtain ⟨i,_|_⟩ := a
    · have he := opposite (c.long_ordered hs (!b.2) ha)
      change -(c.u i + c.weight (mate b)) ∈ _ at he
      rw [neg_add,c.weight_mate,neg_neg] at he
      exact he
    exact c.long_ordered hs b.2 ha
  rcases lt_or_gt_of_ne hab with ha|ha
  · exact h _ _ ha
  rw [add_comm]
  exact h _ _ ha

end Diagram
end
end PhaseTwo.ManuscriptLate.Orthogonal
