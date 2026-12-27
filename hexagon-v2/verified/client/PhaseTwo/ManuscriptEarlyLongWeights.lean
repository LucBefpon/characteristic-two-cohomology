import PhaseTwo.ManuscriptEarlyLongProfile
import PhaseTwo.ManuscriptEarlyLongResidual

/-! # Singletons and middle lines of the root strings -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open CharTwo.Lattice

def Frame.mid (i : r.I) (a : r.F.P) : Prop := a ∈ fixedRoots r.d r.w ∧
  a + i.val ∈ r.d.signedRoots

def Frame.plain (a : r.F.P) : Prop := r.w a = a ∧ ∀ i, ¬r.mid i a

def Frame.shift (i : r.I) (a : r.F.P) : Prop := r.profile i (-2) a ∧ a ≠ -i.val

variable {a b : r.F.P} {i j : r.I}

theorem Frame.mid_signed (h : r.mid i a) : a ∈ r.d.signedRoots := (Finset.mem_filter.mp h.1).1

theorem Frame.mid_ne (h : r.mid i a) : a ≠ 0 := r.d.signedRoot_ne ⟨_,r.mid_signed h⟩

theorem Frame.mid_fixed (h : r.mid i a) : r.w a = a := (Finset.mem_filter.mp h.1).2

theorem Frame.mid_pair (h : r.mid i a) (j : r.I) : pair a (r.d.coroot j.val) = 0 :=
  r.fixed_pair (r.mid_fixed h) j

theorem Frame.unique [Algebra.FiniteType K A] (h : r.mid i a) (h' : r.mid j a) : i = j :=
  Subtype.ext (cascade_fixed_add_unique r.signed r.nd r.hc h.1 i.property j.property h.2 h'.2)

theorem Frame.zero_plain : r.plain 0 :=
  ⟨map_zero r.w,fun _ h => r.mid_ne h rfl⟩

theorem Frame.flat {a : r.F.P} (h : ∀ j : r.I, pair a (r.d.coroot j.val) = 0) :
    r.w a = a := by
  have he := r.hc.expand a
  rw [← Finset.sum_attach r.C,Finset.sum_eq_zero] at he
  · exact (sub_eq_zero.mp he).symm
  · intro i _
    rw [h i,zero_smul]

theorem Frame.upper_signed (ha : r.w a = a) (h : a-i.val ∈ r.d.signedRoots) :
    a+i.val ∈ r.d.signedRoots := by
  have h' := r.hw.signed_mem h
  rwa [map_sub,ha,r.w_neg,sub_neg_eq_add] at h'

theorem Frame.bottom_signed (h : r.mid i a) : a-i.val ∈ r.d.signedRoots := by
  have h' := r.hw.signed_mem h.2
  rwa [map_add,r.mid_fixed h,r.w_neg,← sub_eq_add_neg] at h'

theorem Frame.bottom_shift (h : r.mid i a) : r.shift i (a-i.val) := by
  constructor
  · constructor
    · rw [sub_pair,r.mid_pair h,r.two,zero_sub]
    intro j hj
    rw [sub_pair,r.mid_pair h,r.orth hj,sub_zero]
  · intro he
    exact r.mid_ne h (by rw [sub_eq_add_neg] at he; exact add_right_cancel (he.trans (zero_add _).symm))

theorem Frame.shift_fixed (h : r.shift i a) : r.w (i.val+a) = i.val+a := by
  apply r.flat
  intro j
  by_cases hij : i = j
  · subst j
    rw [add_pair,r.two,h.1.1]
    decide
  rw [add_pair,r.orth hij,h.1.2 j hij,add_zero]

theorem Frame.shift_top (h : r.shift i a) (ha : a ∈ r.d.signedRoots) :
    i.val+a+i.val ∈ r.d.signedRoots := by
  apply r.upper_signed (r.shift_fixed h)
  rwa [add_comm,add_sub_cancel_right]

variable [Algebra.FiniteType K A]

abbrev Frame.Middle (i : r.I) := r.band (r.mid i)
abbrev Frame.Plain := r.band r.plain
abbrev Frame.Lower (i : r.I) := r.band (r.shift i)

theorem Frame.lower_layer (i : r.I) : r.Lower i ≤ r.layer i (-2) :=
  r.test fun _ h _ hw _ => r.in_band h.1 hw

theorem Frame.toral_plain : r.T ≤ r.Plain :=
  fun _ h => r.in_band r.zero_plain (r.F.T.tangent_weight_zero h)

end
end PhaseTwo.Manuscript.Long
