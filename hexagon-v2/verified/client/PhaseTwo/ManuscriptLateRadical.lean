import PhaseTwo.ManuscriptLateOpposite

/-! # Theorem 12.6, the radical on the symplectic summands

The pairing is supported on the complementary roots. Its radical
contains all root spaces of the symplectic summands together with
their simple coroot tangents.
-/
namespace PhaseTwo.ManuscriptLate.Metric.Frame
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions
open PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b c : F.P} {x y z : G.lie} (M : Frame d)

include M in
theorem disjoint (ha : Active d a) (hq : Quiet d a) : a = 0 := by
  apply restriction_zero M.red M.full (d := d)
  funext i
  by_cases h : InC i
  · exact ha i h
  exact hq i h

include M in
theorem side (hx : F.T.Weight a x) (hn : x ≠ 0) : Quiet d a ∨ Active d a := by
  by_cases ha : a = 0
  · exact .inl (ha ▸ zero_quiet)
  rcases M.rank.support a ha x hn hx with hr|hr
  · exact (split_root M.rank.support M.nd hr).imp And.left And.left
  rcases split_root M.rank.support M.nd hr with h|h
  · exact .inl (by simpa only [neg_neg] using h.1.neg)
  exact .inr (by simpa only [neg_neg] using h.1.neg)

include M in
theorem transfer (hy : F.T.Weight b y) (hz : F.T.Weight c z)
    (hy0 : y ≠ 0) (hz0 : z ≠ 0) (ha : a ≠ 0) (he : a+b+c = 0)
    (hq : Quiet d a) : Quiet d c := by
  rcases M.side hy hy0 with h|h
  · rw [eq_neg_of_add_eq_zero_right he]
    exact (hq.add h).neg
  rcases M.side hz hz0 with h'|h'
  · exact h'
  have hv : Active d a := by
    rw [add_assoc] at he
    rw [eq_neg_of_add_eq_zero_left he]
    exact (h.add h').neg
  exact (ha (M.disjoint hv hq)).elim

theorem quiet_root (ha : a ≠ 0) (hq : Quiet d a) (hx : F.T.Weight a x) (y : G.lie) :
    M.B x y = 0 := by
  rw [B,cross_apply,M.D_apply,M.D_apply,d.weightProj_other (Ne.symm ha) hx,
    map_zero,LinearMap.zero_apply,map_zero,zero_add,zero_add]
  have hf : ∀ i : ↥d.roots, M.s.c i.val * (M.plus i x * M.minus i y) = 0 := by
    intro i
    by_cases hi : i.val = a
    · rw [M.vanishes i.val (hi ▸ hq),zero_mul]
    rw [M.plus_zero hi hx,zero_mul,mul_zero]
  rw [Finset.sum_eq_zero (fun i _ => hf i),zero_add]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : -i.val = a
  · have hv : Quiet d i.val := by rw [← hi] at hq; simpa only [neg_neg] using hq.neg
    rw [M.vanishes _ hv,zero_mul]
  rw [M.minus_zero hi hx,mul_zero,mul_zero]

theorem quiet_node_tangent {i : Node d} (hi : InC i) (y : G.lie) :
    M.B (rootAt M.p i).corootTangent y = 0 := by
  rw [← d.adSplit.sum_proj y,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  change M.B (rootAt M.p i).corootTangent (d.weightProj a y) = 0
  have h := d.weightProj_weight a y
  by_cases he : a = 0
  · rw [he] at h ⊢
    rw [rootAt,M.B_coroot (node_root i) (M.rank.central _ h),
      M.vanishes _ (hi.quiet M.rank.support),zero_mul]
  exact M.B_orth (by rwa [zero_add])
    (F.T.tangent_weight_zero (rootAt M.p i).coroot_mem) h

end
end PhaseTwo.ManuscriptLate.Metric.Frame
