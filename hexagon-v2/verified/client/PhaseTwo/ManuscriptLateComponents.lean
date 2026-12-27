import PhaseTwo.ManuscriptLateSlope

/-! # Theorem 12.6, components containing an even root

An even simple root is isolated or is the long end of a double edge.
Tracing away from this edge forces a chain with no possible branches.
Every such component is of type C.
-/
namespace PhaseTwo.ManuscriptLate.SymplecticBlocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC PhaseTwo.Span
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {i j x : Node d} {l : List (Node d)}

def InC (i : Node d) : Prop :=
  ∃ l : List (Node d), i ∈ l ∧ l.Nodup ∧ ClosedIn d Finset.univ l.toFinset ∧ CartanChain d 2 l

theorem InC.neighbor (hi : InC i) (h : 0 < off d i j) : InC j := by
  obtain ⟨l,hl,hn,hc,ht⟩ := hi
  exact ⟨l,List.mem_toFinset.mp (hc i (List.mem_toFinset.mpr hl) j (Finset.mem_univ _) h),
    hn,hc,ht⟩

variable [IsAlgClosed K]

theorem Slope.continue_chain (s : Slope d) (hs : d.RootSupport) (hx : x ∈ i::j::l)
    (ht : CartanChain d 2 (i::j::l)) (hn : (i::j::l).Nodup)
    (hb : ∀ z ∈ j::l, ∀ k, 0 < off d z k → k ∈ i::j::l) (hv : s.v i < s.v j) :
    InC x := by
  generalize he : (s.v i).toNat = n
  induction n using Nat.strong_induction_on generalizing i j l with
  | ind n ih =>
    by_cases hc : ∃ k, 0 < off d i k ∧ k ∉ i::j::l
    case neg =>
      refine ⟨_,hx,hn,?_,ht⟩
      intro z hz k _ hp
      apply List.mem_toFinset.mpr
      rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl|h
      · exact Classical.byContradiction fun h => hc ⟨k,hp,h⟩
      exact hb z h k hp
    obtain ⟨k,hk,hk'⟩ := hc
    have hkj : k ≠ j := fun e => hk' (by simp [e])
    obtain ⟨hlo,hs'⟩ := s.remainder hs (i := i) (j := j) (by rw [ht.first,one_mul]; exact hv)
    obtain ⟨hik,hu⟩ := low_unique hs hlo (Finset.mem_erase.mpr ⟨hkj,Finset.mem_univ k⟩) hk
    have hki := hs' k hkj hk
    have hfar : ∀ z ∈ j::l, off d k z = 0 := by
      intro z hz
      apply (off_zero z k).mp
      exact le_antisymm (le_of_not_gt (fun h => hk' (hb z hz k h))) (off_nonneg hs z k)
    have hlt : (s.v k).toNat < n := by
      have := s.pos k
      omega
    refine ih _ hlt (List.mem_cons_of_mem k hx)
      (.cons (s.rising hs ((off_pos hs).mp hk) hki) hik hfar ht)
      (List.nodup_cons.mpr ⟨hk',hn⟩) ?_ hki rfl
    intro z hz u hp
    rcases List.mem_cons.mp hz with rfl|hz
    · by_cases h : u = j
      · simp [h]
      have he : u = k := by
        by_contra hne
        exact hp.ne' (hu _ (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩) hne)
      simp [he]
    exact List.mem_cons_of_mem _ (hb z hz u hp)

theorem even_inC (hs : d.RootSupport) (hd : d.NoDouble) (he : EvenWeight d i.val) :
    InC i := by
  by_cases hx : ∃ j, 0 < off d i j
  case neg =>
    refine ⟨[i],by simp,by simp,?_,.one _⟩
    intro z hz j _ hp
    have h : z = i := by simpa using hz
    exact (hx ⟨j,h ▸ hp⟩).elim
  obtain ⟨j,hj⟩ := hx
  have hne : i ≠ j := fun e => hj.ne' (by rw [e,off_diag])
  obtain ⟨s⟩ := slope hs hd
  have hh (k : Node d) (hk : 0 < off d i k) : 2 ≤ off d i k ∧ off d i k = 2 := by
    have h : Even (cartan d i k) := he k
    rw [off_entry] at h
    obtain ⟨u,hu⟩ := h
    have h₂ : 2 ≤ off d i k := by split at hu <;> omega
    have h₃ := (s.heavy hs h₂).2.2
    exact ⟨h₂,by split at hu <;> omega⟩
  obtain ⟨hl,hh',_⟩ := s.heavy hs (hh j hj).1
  refine s.continue_chain hs (show i ∈ [j,i] by simp)
    (.two (s.rising hs ((off_pos hs).mp hj) hl) (hh j hj).2)
    (by simp [hne.symm]) ?_ hl
  intro z hz k hk
  have h : z = i := by simpa using hz
  subst z
  by_cases h : k = j
  · simp [h]
  have hlo := (s.remainder hs hh').1
  have h₁ := (low_unique hs hlo (Finset.mem_erase.mpr ⟨h,Finset.mem_univ k⟩) hk).1
  have h₂ := (hh k hk).2
  omega

end
end PhaseTwo.ManuscriptLate.SymplecticBlocks
