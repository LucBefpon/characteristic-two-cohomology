import PhaseTwo.ACSmall
import PhaseTwo.RepFace

/-!
# A local bound for arbitrary finite Cartan data

If C u ≤ 0 for a nonnegative integral column u, the sum of the
positive roots pairs nonpositively with the corresponding coroot
combination. Its strict dominance forces u = 0. Applied to the star
at a node, this bounds the sum of the products of the two off-diagonal
entries on each incident edge by three.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

theorem no_subsolution (hs : d.RootSupport) (u : Node d → ℤ)
    (hu : ∀ i, 0 ≤ u i) (h : ∀ i, 2*u i ≤ ∑ j, off d i j*u j) :
    ∀ i, u i = 0 := by
  have hp (a : F.P) (ha : a ∈ d.roots) : Lattice.pair a (coSum d u) ≤ 0 := by
    apply root_induction hs.positive (fun a => Lattice.pair a (coSum d u) ≤ 0)
      _ _ _ a ha
    · exact (zero_pair _).le
    · intro a b ha hb
      rw [add_pair]
      exact add_nonpos ha hb
    · intro i hi
      exact (row_pair (d := d) ⟨i,hi⟩ u).trans_le (sub_nonpos.mpr (h _))
  have hz : Lattice.pair d.rootSum (coSum d u) ≤ 0 := by
    rw [Flag.Data.rootSum,sum_pair]
    exact Finset.sum_nonpos hp
  rw [pair_coSum] at hz
  intro i
  have hn := (Finset.single_le_sum (f := fun j : Node d =>
    u j * Lattice.pair d.rootSum (d.coroot j.val))
    (fun j _ => mul_nonneg (hu j) (sum_regular hs (node_root j)).le)
    (Finset.mem_univ i)).trans hz
  exact (hu i).eq_or_lt.elim Eq.symm fun hi =>
    ((mul_pos hi (sum_regular hs (node_root i))).not_ge hn).elim

theorem star_bound (hs : d.RootSupport) (m : Node d) :
    ∑ j, off d m j * off d j m ≤ 3 := by
  by_contra! hn
  let u := fun i => if i = m then 2 else off d i m
  have hm : u m = 2 := ite_eq_left rfl
  have hu (i) : 0 ≤ u i := by
    unfold u
    split
    · decide
    exact off_nonneg hs _ _
  have h (i) : 2*u i ≤ ∑ j, off d i j*u j := by
    by_cases hi : i = m
    · subst i
      have he : ∑ j, off d m j*u j = ∑ j, off d m j*off d j m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = m
        · rw [hj,off_diag,zero_mul,zero_mul]
        rw [show u j = off d j m from ite_eq_right hj]
      rw [he,hm]
      omega
    have h₁ := Finset.single_le_sum (f := fun j => off d i j*u j)
      (fun j _ => mul_nonneg (off_nonneg hs _ _) (hu j)) (Finset.mem_univ m)
    rw [show u i = off d i m from ite_eq_right hi,mul_comm,← hm]
    exact h₁
  exact (by have := no_subsolution hs u hu h m; omega : False)

theorem star_compare (hs : d.RootSupport) (i j : Node d) :
    off d i j ≤ off d i j * off d j i := by
  rcases (off_nonneg hs i j).eq_or_lt with h|h
  · rw [← h,zero_mul]
  have h' : 1 ≤ off d j i := (off_pos hs).mp h
  simpa using mul_le_mul_of_nonneg_left h' h.le

theorem row_three (hs : d.RootSupport) {m : Node d} (hm : 2 < ∑ j, off d m j) :
    (∑ j, off d m j) = 3 ∧ ∀ i, 0 < off d m i → off d i m = 1 := by
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun j _ => star_compare hs m j)
  have hb := star_bound hs m
  refine ⟨by omega,?_⟩
  intro i hi
  have hv := Finset.single_le_sum (f := fun j => off d m j * off d j m - off d m j)
    (fun j _ => sub_nonneg.mpr (star_compare hs m j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at hv
  have he : off d m i * off d i m = off d m i * 1 := by
    have := star_compare hs m i
    rw [mul_one]
    omega
  exact mul_left_cancel₀ hi.ne' he

end
end CharTwo.PhaseTwo.AC
