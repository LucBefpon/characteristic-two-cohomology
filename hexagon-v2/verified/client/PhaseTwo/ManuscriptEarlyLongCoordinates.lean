import PhaseTwo.ManuscriptEarlyLongKernel
import PhaseTwo.ManuscriptEarlyLongOrbit

/-! # Reading the end coefficients modulo boundaries -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open CharTwo.Lattice
variable {a : r.F.P} {i j : r.I} {x : G.lie} {w : r.W} {k : ℤ}

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.profile_exclusion (ha : r.profile i k a) (hij : i ≠ j)
    {l : ℤ} (hl : l ≠ 0) : ¬r.profile j l a :=
  fun h => hl (h.1.symm.trans (ha.2 j hij))

theorem Frame.rep_end (w : r.W) (ha : r.profile i k a) (hk : k ≠ 0) :
    r.d.weightProj a (r.rep w) =
      r.d.weightProj a (r.lower i w) + r.b w i • r.d.weightProj a (r.high i) := by
  have hp : ¬r.plain a := fun h => hk (ha.1.symm.trans (r.fixed_pair h.1 i))
  rw [r.rep_eq,map_add,r.m_plain w a hp,zero_add,map_sum,Finset.sum_eq_single i]
  · rw [map_add,map_smul]
  · intro j _ hj
    rw [map_add,map_smul,r.lower_mem j w a (r.profile_exclusion ha (Ne.symm hj) (by decide)),
      r.high_layer j a (r.profile_exclusion ha (Ne.symm hj) (by decide)),smul_zero,zero_add]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem Frame.rep_high (w : r.W) (i : r.I) :
    r.d.weightProj i.val (r.rep w) = r.b w i • r.high i := by
  have hn : ¬r.profile i (-2) i.val := by
    intro h
    have he := h.1
    rw [r.two] at he
    contradiction
  rw [r.rep_end w (r.high_profile i) (by decide),r.lower_mem i w _ hn,
    r.d.weightProj_same (r.high_weight i),zero_add]

theorem Frame.rep_bottom (w : r.W) (ha : r.profile i (-2) a) :
    r.d.weightProj a (r.rep w) = r.d.weightProj a (r.lower i w) := by
  have hn : ¬r.profile i 2 a := fun h => (by decide : (2:ℤ) ≠ -2) (h.1.symm.trans ha.1)
  rw [r.rep_end w ha (by decide),r.high_layer i _ hn,smul_zero,add_zero]

theorem Frame.rep_low (w : r.W) (i : r.I) :
    r.d.weightProj (-i.val) (r.rep w) = r.a w i • r.low i := by
  rw [r.rep_bottom w (r.low_profile i),r.lower_eq,map_add,map_smul,
    r.lowering_mem i (r.v w) _ (fun h => h.2 rfl),r.d.weightProj_same (r.low_weight i),zero_add]

theorem Frame.rep_shift (w : r.W) (ha : r.shift i a) :
    r.d.weightProj a (r.rep w) = r.d.weightProj a (r.lowering i (r.v w)) := by
  rw [r.rep_bottom w ha.1,r.lower_eq,map_add,map_smul,r.d.weightProj_other ha.2 (r.low_weight i),
    smul_zero,add_zero]

end
end PhaseTwo.Manuscript.Long
