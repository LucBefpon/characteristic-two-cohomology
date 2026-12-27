import PhaseTwo.ManuscriptLateDiagramRay

/-! # Theorem 12.6, uniqueness of the path back to the central node -/
namespace PhaseTwo.ManuscriptLate.Diagram
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.DegreeTable
open CharTwo.Extension.FaceData PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {s : Slope d} {p x y : Node d} {m n : ℕ}
namespace Ray
variable (q r : Ray s p) {i j : ℕ}

theorem drops (hij : i < j) (hj : j ≤ q.len) : s.v (q.a j) < s.v (q.a i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := q.lower j (by omega)
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with e|l
    · subst i
      exact h
    exact h.trans (ih l (by omega))

theorem below (hi : 0 < i) (hi' : i ≤ q.len) : s.v (q.a i) < s.v p :=
  (q.drops hi hi').trans_eq (congrArg s.v q.zero)

theorem higher (hi : i < q.len) {y : Node d} (he : 0 < off d (q.a (i+1)) y)
    (hy : s.v (q.a (i+1)) < s.v y) : y = q.a i := by
  rcases q.all i hi y he with h|⟨hlt,rfl⟩
  · exact h
  exact (lt_asymm hy (q.lower (i+1) hlt)).elim

theorem common (hi : i ≤ q.len) (hj : j ≤ r.len) (he : q.a i = r.a j) :
    i = j ∧ (0 < i → q.a 1 = r.a 1) := by
  induction i generalizing j with
  | zero =>
    by_cases h : j = 0
    · exact ⟨h.symm,by omega⟩
    exact ((r.below (by omega) hj).ne (congrArg s.v (he.symm.trans q.zero))).elim
  | succ i ih =>
    cases j with
    | zero =>
      exact ((q.below (by omega) hi).ne (congrArg s.v (he.trans r.zero))).elim
    | succ j =>
      have hi' := Nat.lt_of_succ_le hi
      have hj' := Nat.lt_of_succ_le hj
      have hp : q.a i = r.a j :=
        r.higher hj' (by rw [← he,q.parent i hi']; decide) (by rw [← he]; exact q.lower _ hi')
      obtain ⟨rfl,h⟩ := ih hi'.le hj'.le hp
      refine ⟨rfl,fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl|hi
      · exact he
      exact h hi

theorem self_eq (hi : i ≤ q.len) (hj : j ≤ q.len) : q.a i = q.a j ↔ i = j :=
  ⟨fun h => (q.common q hi hj h).1,fun h => congrArg _ h⟩

variable [IsAlgClosed K]

theorem path (hs : d.RootSupport) (hi : i < q.len) (hj : j ≤ q.len) :
    off d (q.a (i+1)) (q.a j) = if j = i ∨ j = i+2 then 1 else 0 := by
  split
  · next h =>
    rcases h with rfl|rfl
    · exact q.parent _ hi
    exact q.child _ hj
  next h =>
    refine le_antisymm (le_of_not_gt fun hp => ?_) (off_nonneg hs _ _)
    rcases q.all i hi _ hp with he|⟨hu,he⟩
    · exact h (.inl ((q.self_eq hj hi.le).mp he))
    exact h (.inr ((q.self_eq hj hu).mp he))

theorem apart (hs : d.RootSupport) (hi : i < q.len) (hj : j < r.len) (h : q.a 1 ≠ r.a 1) :
    off d (q.a (i+1)) (r.a (j+1)) = 0 := by
  refine le_antisymm (le_of_not_gt fun hp => ?_) (off_nonneg hs _ _)
  rcases q.all i hi _ hp with he|⟨hu,he⟩
  · obtain ⟨hij,he'⟩ := q.common r hi.le hj he.symm
    exact h (he' (by omega))
  exact h ((q.common r hu hj he.symm).2 (by omega))

theorem center (hs : d.RootSupport) (hi : i < q.len) :
    off d p (q.a (i+1)) = if i = 0 then off d p (q.a 1) else 0 := by
  split
  · next h => rw [h]
  next h =>
    apply (off_zero _ _).mp
    have he := q.path hs hi (Nat.zero_le _)
    rwa [q.zero,ite_eq_right (by omega)] at he

end Ray
end
end PhaseTwo.ManuscriptLate.Diagram
