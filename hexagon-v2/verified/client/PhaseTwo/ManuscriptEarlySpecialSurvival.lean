import PhaseTwo.ManuscriptEarlySpecialAxis
import PhaseTwo.RepCFaceOrder

/-! # The weights on each closure and the rank closure order -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

variable {K} {x : Null (group K n)}
namespace Label
variable (a : Label K x)

open CharTwo.Extension.FaceData CharTwo.Extension
include a

theorem survival (U : (data K n).UpperIso ((group K n).cupUntwist (reductive K n).smooth))
    (i : (data K n).Λ) :
    (i ∈ survivingWeights U (lieU (reductive K n) x) ↔ a.w i.val = -i.val) ∧
    (i ∈ survivingWeights U (groupU (reductive K n) x) ↔ a.w i.val = -i.val) := by
  obtain ⟨J,_,hl,hg,hanti,_⟩ := covers_at_open (reductive K n) (data K n) x a.g a.ho a.hw
  rw [hl.survives U i,hg.survives U i,← mem_antiFixed,hanti,and_self]
  exact ⟨face_subset_faceLattice _ _,fun h => ⟨i.property,h.2⟩⟩

theorem axes (U : (data K n).UpperIso ((group K n).cupUntwist (reductive K n).smooth))
    {r : ℕ} (hr : 2*r ≤ n+1) :
    (axisLabel K hr ∈ survivingWeights U (lieU (reductive K n) x) ↔ r ≤ rk x) ∧
    (axisLabel K hr ∈ survivingWeights U (groupU (reductive K n) x) ↔ r ≤ rk x) :=
  ⟨(a.survival U _).1.trans (a.axis_iff hr),(a.survival U _).2.trans (a.axis_iff hr)⟩

variable {y : Null (group K n)} (b : Label K y)
include b

theorem difference (h : rk y ≤ rk x) (v : Lattice n) :
    a.w (v - b.w v) = -(v - b.w v) := by
  rw [a.rank,b.rank] at h
  induction v using letter_induction with
  | h0 => simp
  | hl i =>
    rw [b.hp]
    by_cases hi : b.σ i = i
    · rw [hi,sub_self,map_zero,neg_zero]
    have hj : a.σ i ≠ i := fun he => hi ((b.hs.fixed_iff i).mpr
      ((a.hs.fixed_iff i).mp he |>.imp (h.trans ·) (h.trans ·)))
    rw [b.hs.rev hi,← a.hs.rev hj,← a.hp,map_sub,a.acted_twice,neg_sub]
  | ha x y hx hy =>
    rw [map_add,add_sub_add_comm,map_add,hx,hy,neg_add]
  | hc k x h =>
    rw [map_smul,← smul_sub,map_smul,h,smul_neg]

theorem closure :
    coneIdeal x ≤ coneIdeal y ↔ rk y ≤ rk x := by
  obtain ⟨J,_,hl,_,hj,_⟩ := covers_at_open (reductive K n) (data K n) x a.g a.ho a.hw
  obtain ⟨L,_,hl',_,hlw,_⟩ := covers_at_open (reductive K n) (data K n) y b.g b.ho b.hw
  rw [face_order (reductive K n) hl hl']
  have hr := rank_bound K y
  refine ⟨fun he => (a.axis_iff hr).mp ?_,fun h v hv => ?_⟩
  · rw [← mem_antiFixed,hj]
    apply face_subset_faceLattice _ _ (he ?_)
    rw [mem_face_iff_faceLattice_dominant,← hlw,mem_antiFixed]
    exact ⟨(b.axis_iff hr).mpr le_rfl,(axis_mem K hr).2⟩
  · rw [mem_face_iff_faceLattice_dominant,← hj]
    refine ⟨antiFixed_two_saturated _ _ ?_,hv.1.2⟩
    have hw := face_subset_faceLattice _ _ hv
    rw [← hlw,mem_antiFixed] at hw
    have he := a.difference b h v
    rwa [mem_antiFixed,← sub_neg_eq_add,← hw]

theorem group_closure : groupIdeal (reductive K n) x ≤ groupIdeal (reductive K n) y ↔ rk y ≤ rk x :=
  (inclusion_iff (reductive K n) x y).symm.trans (a.closure b)

end Label

end
end PhaseTwo.Manuscript.Special
