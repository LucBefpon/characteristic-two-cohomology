import PhaseTwo.ManuscriptLateDiagramPaths

/-! # Theorem 12.6, length bounds on branches

For a branch with at least k edges, the first value is strictly above
k/(k+1) times the central value. Only integral inequalities are used.
-/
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
variable [IsAlgClosed K] (q : Ray s p) (hs : d.RootSupport)
include hs

theorem midpoint {i : ℕ} (h : i+1 < q.len) :
    s.v (q.a i) + s.v (q.a (i+2)) < 2 * s.v (q.a (i+1)) := by
  have hn : q.a i ≠ q.a (i+2) := fun he => by
    have := (q.self_eq (by omega) h).mp he
    omega
  let u := fun x => off d (q.a (i+1)) x * s.v x
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (f := u) (Finset.subset_univ {q.a i,q.a (i+2)})
    (fun z _ _ => mul_nonneg (off_nonneg hs _ _) (s.pos z).le)
  have hh := he.trans_lt (s.strict _)
  dsimp only [u] at hh
  rwa [Finset.sum_pair hn,q.parent i (by omega),q.child i h,one_mul,one_mul] at hh

theorem bound_from (i k : ℕ) (h : i+k ≤ q.len) :
    (k : ℤ) * s.v (q.a i) < ((k : ℤ)+1) * s.v (q.a (i+1)) := by
  induction k generalizing i with
  | zero => simpa using s.pos (q.a (i+1))
  | succ k ih =>
    by_cases h₀ : k = 0
    · subst k
      have he := s.entry hs (q.a (i+1)) (q.a i)
      rw [q.parent i (by omega),one_mul] at he
      norm_num
      exact he
    have hi := ih (i+1) (by omega)
    have hm := mul_lt_mul_of_pos_left (q.midpoint hs (i := i) (by omega))
      (show (0:ℤ) < (k:ℤ)+1 by omega)
    rw [Nat.cast_succ]
    linarith

theorem bound (k : ℕ) (h : k ≤ q.len) :
    (k : ℤ) * s.v p < ((k : ℤ)+1) * s.v (q.a 1) := by
  simpa only [q.zero] using q.bound_from hs 0 k (by omega)

end Ray
end
end PhaseTwo.ManuscriptLate.Diagram
