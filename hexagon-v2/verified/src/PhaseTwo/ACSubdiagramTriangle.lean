import PhaseTwo.ACSubdiagramStar

/-!
# Distinct neighbors of a node are not adjacent

The indicator of a triangle would be a nonzero nonnegative solution
of the Cartan inequalities. This argument ignores all outside nodes.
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

omit [IsAlgClosed K] in
theorem edge_distinct {i j : Node d} (h : 0 < off d i j) : i ≠ j := by
  rintro rfl
  rw [off_diag] at h
  exact lt_irrefl _ h

theorem two_neighbors (hs : d.RootSupport) (u : Node d → ℤ) (hu : ∀ i, 0 ≤ u i)
    {i j k : Node d} (hne : j ≠ k) (hij : 0 < off d i j) (hik : 0 < off d i k)
    (hj : u j = 1) (hk : u k = 1) : 2 ≤ ∑ z, off d i z*u z := by
  let f := fun z => off d i z*u z
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := f) (Finset.subset_univ ({j,k} : Finset (Node d)))
    (fun z _ _ => mul_nonneg (off_nonneg hs _ _) (hu z))
  apply le_trans _ hsum
  rw [Finset.sum_pair hne]
  change 2 ≤ off d i j*u j + off d i k*u k
  rw [hj,hk,mul_one,mul_one]
  omega

theorem neighbors_orthogonal (hs : d.RootSupport) {m i j : Node d}
    (hne : i ≠ j) (hi : 0 < off d m i) (hj : 0 < off d m j) : off d i j = 0 := by
  by_contra hn
  have hij : 0 < off d i j := lt_of_le_of_ne (off_nonneg hs _ _) (Ne.symm hn)
  let u := fun z => if z = m ∨ z = i ∨ z = j then (1 : ℤ) else 0
  have hu (z) : 0 ≤ u z := by unfold u; split <;> decide
  have hm : u m = 1 := ite_eq_left (Or.inl rfl)
  have hi' : u i = 1 := ite_eq_left (Or.inr (Or.inl rfl))
  have hj' : u j = 1 := ite_eq_left (Or.inr (Or.inr rfl))
  have h (z) : 2*u z ≤ ∑ k, off d z k*u k := by
    by_cases hz : z = m ∨ z = i ∨ z = j
    · rw [show u z = 1 from ite_eq_left hz,mul_one]
      rcases hz with rfl|rfl|rfl
      · exact two_neighbors hs u hu hne hi hj hi' hj'
      · exact two_neighbors hs u hu (edge_distinct hj) ((off_pos hs).mp hi) hij hm hj'
      exact two_neighbors hs u hu (edge_distinct hi) ((off_pos hs).mp hj)
        ((off_pos hs).mp hij) hm hi'
    rw [show u z = 0 from ite_eq_right hz,mul_zero]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (off_nonneg hs _ _) (hu k)
  exact one_ne_zero (hm.symm.trans (no_subsolution hs u hu h m))

end
end CharTwo.PhaseTwo.AC
