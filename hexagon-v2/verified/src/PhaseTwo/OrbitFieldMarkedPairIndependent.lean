import PhaseTwo.OrbitFieldMarked

/-!
Subsystem version of the simple-root independence argument in
`CharTwo.Extension.FaceData`. It applies even to a non-parabolic subsystem.
-/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {S : Finset F.P} {a b c : F.P}

theorem obtuse (h : d.Subsystem S)
    (ha : a ∈ simpleRoots S) (hb : b ∈ simpleRoots S) (hne : a ≠ b) :
    d.metric a b ≤ 0 := by
  have h1 := h.sub (mem_simpleRoots.mp ha).1
  have h2 := h.simple_obtuse ha hb hne
  have hm := d.metric_pair h1 b
  have hpos := d.metric_pos ((d.positive a).mp h1).1
  have hle : Lattice.pair b (d.coroot a) * d.metric a a ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h2 hpos.le
  rw [d.metric_symm a b]
  omega

/-- Simple roots of a subsystem are `ℤ`-linearly independent. -/
theorem simple_independent (h : d.Subsystem S) (hp : d.PositiveHeights) :
    LinearIndependent ℤ (fun α : ↥(simpleRoots S) => α.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let Δ := simpleRoots S
  let P := (Finset.univ : Finset ↥Δ).filter (fun α => 0 < g α)
  let Q := (Finset.univ : Finset ↥Δ).filter (fun α => g α < 0)
  let v : F.P := ∑ α ∈ P, g α • α.val
  let w : F.P := ∑ β ∈ Q, (-g β) • β.val
  have hvw : v = w := by
    apply sub_eq_zero.mp
    have hsplit : v - w = ∑ α : ↥Δ, g α • α.val := by
      have hPQ : Disjoint P Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [show v - w = ∑ α ∈ P, g α • α.val + ∑ β ∈ Q, g β • β.val by
        unfold v w; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun β _ => by rw [neg_smul, neg_neg]]
      rw [← Finset.sum_union hPQ]
      refine Finset.sum_subset (Finset.subset_univ _) fun α _ hα => ?_
      rw [Finset.mem_union] at hα
      push Not at hα
      have h1 : ¬ 0 < g α := fun hp => hα.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      have h2 : ¬ g α < 0 := fun hn => hα.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      have h0 : g α = 0 := by omega
      rw [h0, zero_smul]
    rw [hsplit]
    exact hg
  have hmv : d.metric v v ≤ 0 := by
    conv_lhs => rhs; rw [hvw]
    unfold v w
    rw [metric_sum_left]
    refine Finset.sum_nonpos fun α hα => ?_
    rw [metric_sum_right]
    refine Finset.sum_nonpos fun β hβ => ?_
    rw [d.metric_smul, d.metric_symm, d.metric_smul, d.metric_symm]
    have hαp : 0 < g α := (Finset.mem_filter.mp hα).2
    have hβn : g β < 0 := (Finset.mem_filter.mp hβ).2
    have hne : α.val ≠ β.val := fun heq => by
      have : α = β := Subtype.ext heq
      subst this; omega
    have hmo := obtuse h α.property β.property hne
    exact mul_nonpos_of_nonneg_of_nonpos hαp.le
      (mul_nonpos_of_nonneg_of_nonpos (by omega) hmo)
  have hv0 : v = 0 := by
    by_contra hne
    exact (d.metric_pos hne).not_ge hmv
  have hw0 : w = 0 := hvw.symm.trans hv0
  have hP0 : ∀ α ∈ P, False := fun α hα => by
    have hh : d.height v = 0 := by rw [hv0, d.height_zero]
    unfold v at hh
    rw [height, sum_pair] at hh
    have hnonneg : ∀ β ∈ P, 0 ≤ Lattice.pair (g β • β.val) d.twiceRho := fun β hβ => by
      rw [smul_pair]
      exact mul_nonneg (Finset.mem_filter.mp hβ).2.le
        (hp β.val (h.sub (mem_simpleRoots.mp β.property).1)).le
    have hpos : 0 < Lattice.pair (g α • α.val) d.twiceRho := by
      rw [smul_pair]
      exact mul_pos (Finset.mem_filter.mp hα).2
        (hp α.val (h.sub (mem_simpleRoots.mp α.property).1))
    have hle := Finset.single_le_sum hnonneg hα
    omega
  have hQ0 : ∀ β ∈ Q, False := fun β hβ => by
    have hh : d.height w = 0 := by rw [hw0, d.height_zero]
    unfold w at hh
    rw [height, sum_pair] at hh
    have hnonneg : ∀ α ∈ Q, 0 ≤ Lattice.pair ((-g α) • α.val) d.twiceRho := fun α hα => by
      rw [smul_pair]
      have := (Finset.mem_filter.mp hα).2
      exact mul_nonneg (by omega) (hp α.val (h.sub (mem_simpleRoots.mp α.property).1)).le
    have hpos : 0 < Lattice.pair ((-g β) • β.val) d.twiceRho := by
      rw [smul_pair]
      have := (Finset.mem_filter.mp hβ).2
      exact mul_pos (by omega) (hp β.val (h.sub (mem_simpleRoots.mp β.property).1))
    have hle := Finset.single_le_sum hnonneg hβ
    omega
  intro α
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hQ0 α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  · exact hP0 α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)

end
end PhaseTwo.OrbitFieldMarkedPair
