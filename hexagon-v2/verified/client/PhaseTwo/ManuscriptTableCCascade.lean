import PhaseTwo.ManuscriptTableCAction
import PhaseTwo.RepRank
import ExtensionA204.OrbitAndOrdinary

/-! # Determining the cascade of the anti-fixed Levi for C₃ -/

namespace PhaseTwo.ManuscriptTableC
noncomputable section
open CharTwo CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

open CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptOrbit
open scoped Classical
universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    (red : G.Reductive) (t : HasType d (typeC 3))

open CharTwo.ExtensionA204.OrbitAndOrdinary
def pairSet : Finset F.P := {t.rootMap θ,t.rootMap η}

include red t

theorem reversed :
    d.roots.filter (fun a => action red t a = -a) = pairSet t := by
  ext a
  rw [Finset.mem_filter, pairSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ha,he⟩
    obtain ⟨x,hx,rfl⟩ := (t.mem_roots_iff red a).mp ha
    rw [act_root red t,neg_inj,t.rootMap_injective.eq_iff] at he
    have hx' : x ∈ (typeC 3).posRoots.filter (fun x => reflect x = x) :=
      Finset.mem_filter.mpr ⟨hx,he⟩
    rw [moving,Finset.mem_insert,Finset.mem_singleton] at hx'
    exact hx'.imp (congrArg t.rootMap) (congrArg t.rootMap)
  intro ha
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ (typeC 3).posRoots.filter (fun x => reflect x = x),
      t.rootMap x = a := by
    rw [moving]
    rcases ha with h|h
    · exact ⟨θ,Finset.mem_insert_self _ _,h.symm⟩
    exact ⟨η,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h.symm⟩
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  exact ⟨(t.rootMap_mem_and_coroot red hx).1,by rw [act_root red t,he]⟩

theorem unique {C : Finset F.P} (hc : InvolutionCascade d (action red t) C) :
    C = pairSet t := by
  apply Finset.eq_of_subset_of_card_le
  · rw [← reversed red t]
    intro b hb
    refine Finset.mem_filter.mpr ⟨hc.sub hb,?_⟩
    have h := hc.expand b
    rw [Finset.sum_eq_single b] at h
    · rw [(d.reflection b (hc.sub hb)).1,two_zsmul] at h
      have he : action red t b = b - (b + b) := by rw [← h]; abel
      rw [he]
      abel
    · intro a ha hne
      rw [hc.orth b hb a ha hne.symm,zero_smul]
    · exact fun hn => (hn hb).elim
  rw [cascade_card_eq_r_w hc, (counts red t).2, pairSet,
    Finset.card_pair (t.rootMap_injective.ne distinction)]

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

theorem levi_eq (redL : L.Reductive) (hp : RootPosition d ι dL e (action red t)) :
    levi_cascade dL e = pairSet t := by
  obtain ⟨rankL,_⟩ := root_structure K L redL FL dL
  exact unique red t (cascade_push hp
    (InvolutionCascade.of_w₀ rankL.support.signed (dL.orbit_expansion redL).1))

theorem lift : ∃ n : G.Point K, F.Implements n (action red t).toLinearMap ∧ n^2 = 1 := by
  obtain ⟨h,_,e,⟨p⟩⟩ := reductive_root_hypotheses d red
  exact involutive_lift red d (wOppFace_involutive h (h.opposes e) p (stable red t))
    (d.reflections_normalize (wOppFace_mem_reflections h e (stable red t)))

theorem cascade : InvolutionCascade d (action red t) (pairSet t) := by
  obtain ⟨n,hn,hi⟩ := lift red t
  obtain ⟨redL,_,_,_,FL,dL,e,hp,_⟩ := moving_data red d hn ((invol_iff _).mp hi)
  obtain ⟨rankL,_⟩ := root_structure K _ redL FL dL
  rw [← levi_eq red t redL hp]
  exact cascade_push hp
    (InvolutionCascade.of_w₀ rankL.support.signed (dL.orbit_expansion redL).1)

end
end PhaseTwo.ManuscriptTableC
