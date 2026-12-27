import PhaseTwo.ManuscriptLateChain

/-! # Theorem 12.6, tracing a symplectic component

The simple-coroot coordinates of the sum of the positive coroots
give a strictly positive vector on which the Cartan matrix is strictly
positive. At each vertex its value is less than twice the value at
any neighbor. Thus a neighbor contributing more than the vertex value
to the off-diagonal sum leaves room for at most one other edge.
-/
namespace PhaseTwo.ManuscriptLate.SymplecticBlocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {i j : Node d}

structure Slope (d : F.Data) where
  v : Node d → ℤ
  pos : ∀ i, 0 < v i
  strict : ∀ i, ∑ j, off d i j * v j < 2 * v i

variable [IsAlgClosed K]

theorem slope (hs : d.RootSupport) (hd : d.NoDouble) : Nonempty (Slope d) := by
  have ex (a : F.P) : ∃ u : Node d → ℤ, (∀ i, 0 ≤ u i) ∧
      (a ∈ d.roots → coSum d u = d.coroot a) := by
    by_cases ha : a ∈ d.roots
    · obtain ⟨_,u,_,hu,_,hu',_⟩ := root_coords hs hd ha
      exact ⟨u,hu',fun _ => hu⟩
    exact ⟨0,fun _ => le_rfl,fun h => (ha h).elim⟩
  choose u hn hu using ex
  let c : (Node d → ℤ) →ₗ[ℤ] F.Y :=
    { toFun := coSum d
      map_add' := coSum_add
      map_smul' := coSum_smul }
  let v := ∑ a ∈ d.roots, u a
  have he : coSum d v = d.twiceRho := by
    change c (∑ a ∈ d.roots, u a) = ∑ a ∈ d.roots, d.coroot a
    rw [map_sum]
    exact Finset.sum_congr rfl hu
  have hp (i : Node d) : ∑ j, off d i j * v j < 2 * v i := by
    have ht : 0 < Lattice.pair i.val (coSum d v) := by
      rw [he]
      exact hs.positive _ (node_root i)
    rw [row_pair] at ht
    omega
  refine ⟨v,?_,hp⟩
  intro i
  have h : 0 ≤ ∑ j, off d i j * v j := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (off_nonneg hs i j)
    dsimp only [v]
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun a _ => hn a j
  have := hp i
  omega

namespace Slope
variable (s : Slope d) (hs : d.RootSupport)
include hs

theorem entry (i j : Node d) : off d i j * s.v j < 2 * s.v i :=
  lt_of_le_of_lt (Finset.single_le_sum (f := fun k => off d i k * s.v k)
    (fun k _ => mul_nonneg (off_nonneg hs i k) (s.pos k).le) (Finset.mem_univ j))
    (s.strict i)

theorem half (h : 0 < off d i j) : s.v i < 2 * s.v j :=
  lt_of_le_of_lt (le_mul_of_one_le_left (s.pos i).le (by
    have := (off_pos hs).mp h
    omega)) (s.entry hs j i)

theorem heavy (h : 2 ≤ off d i j) :
    s.v j < s.v i ∧ s.v i < off d i j * s.v j ∧ off d i j ≤ 3 := by
  have hl := s.half hs (i := i) (j := j) (by omega)
  have hu := s.entry hs i j
  have hm := mul_le_mul_of_nonneg_right h (s.pos j).le
  refine ⟨by omega,by omega,?_⟩
  by_contra! h'
  have := mul_le_mul_of_nonneg_right (show 4 ≤ off d i j by omega) (s.pos j).le
  omega

theorem rising (h : 0 < off d i j) (hv : s.v i < s.v j) : off d i j = 1 := by
  by_contra h'
  have := (s.heavy hs (i := i) (j := j) (by omega)).1
  omega

theorem remainder (h : s.v i < off d i j * s.v j) :
    (∑ k ∈ Finset.univ.erase j, off d i k ≤ 1) ∧
      ∀ k ≠ j, 0 < off d i k → s.v k < s.v i := by
  let S := Finset.univ.erase j
  have hl : ∑ k ∈ S, off d i k * s.v k < s.v i := by
    have he := Finset.sum_erase_add Finset.univ (fun k => off d i k * s.v k)
      (Finset.mem_univ j)
    have := s.strict i
    dsimp only [S]
    omega
  constructor
  · have he : (∑ k ∈ S, off d i k) * s.v i ≤ 2 * ∑ k ∈ S, off d i k * s.v k := by
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [mul_left_comm]
      have hn := off_nonneg hs i k
      rcases hn.eq_or_lt with h₀|hp
      · rw [← h₀,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (s.half hs hp).le hn
    change ∑ k ∈ S, off d i k ≤ 1
    by_contra! hh
    have := mul_le_mul_of_nonneg_right (show 2 ≤ ∑ k ∈ S, off d i k by omega) (s.pos i).le
    omega
  intro k hk hp
  exact lt_of_le_of_lt (le_mul_of_one_le_left (s.pos k).le (by omega))
    (lt_of_le_of_lt (Finset.single_le_sum (f := fun k => off d i k * s.v k)
      (fun k _ => mul_nonneg (off_nonneg hs i k) (s.pos k).le)
      (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)) hl)

end Slope
end
end PhaseTwo.ManuscriptLate.SymplecticBlocks
