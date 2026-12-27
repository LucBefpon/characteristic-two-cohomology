import PhaseTwo.ManuscriptEarlyKoszulTwistStep

/-! # Veronese restriction for twisted sections -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable (S : Series d R) (q : d.SectionData)

omit [CharP K 2] in
theorem Series.stride_shift (hp : 0 < p) (hb : 0 ≤ b) :
    (R.reg.shift b hb).stride hp =
    ((S.stride hp).twist q (S.weight (residue p b))).shift (roundUp p b)
      (roundUp_lower hp hb) := by
  apply Parts.ext
  intro a
  change R (p • a - b) = (S.stride hp).twist q (S.weight (residue p b)) (a - roundUp p b)
  by_cases h : 0 ≤ a - roundUp p b
  · rw [S.piece (sub_nonneg.mpr ((roundUp_le hp).mp (sub_nonneg.mp h))),
      (S.stride hp).twist_eq q _ h]
    change _ = d.inducedSpace (S.weight (residue p b) + S.weight (p • (a-roundUp p b)))
    rw [← map_add,residue_eq]
  · rw [(S.stride hp).twist_neg q _ h]
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    exact Classical.byContradiction fun hn => h (sub_nonneg.mpr
      ((roundUp_le hp).mpr (sub_nonneg.mp (R.pos hx hn))))

variable {S q}

omit [CharP K 2] in
theorem Linear.veronese (hp : 0 < p) (h : Linear (S.twist q μ) n 0)
    (hprev : ∀ j < n, AllTwists S q j)
    (hscale : ∀ j < n, AllTwists (S.stride hp) q j) :
    Linear ((S.stride hp).twist q μ) n 0 := by
  rw [← S.stride_twist]
  refine stride_linear hp h (fun j hj => (hprev j hj).next) ?_
  intro j hj b hb
  rw [S.stride_shift q hp hb]
  apply (hscale j hj _ (S.dominant (residue_nn hp b))).shift
  have := size_mono (roundUp_upper hp hb)
  omega

end
end PhaseTwo.Manuscript.Koszul
