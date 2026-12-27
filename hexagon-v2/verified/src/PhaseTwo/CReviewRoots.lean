import PhaseTwo.CReviewWeights

/-!
# The fixed positive roots of an open representative
-/

noncomputable section
namespace PhaseTwo.CReview

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
open _root_.PhaseTwo.Chart
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {I J : Finset F.P} {w v : F.P ≃ₗ[ℤ] F.P} {n y : G.Point K} {x x₀ : Null G}
    {red : G.Reductive}


omit [Algebra.FiniteType K A] [CharP K 2] in
theorem fixed_zero (hw : F.Implements n w.toLinearMap)
    {a b : F.P} (ha : a ∈ d.roots) (he : w a = a) (hb : w b = -b) :
    Lattice.pair b (d.coroot a) = 0 := by
  have hp := fixed_pair hw ha he b
  rw [hb,neg_pair] at hp
  omega

/-- The positive roots of the fixed subsystem are exactly the positive roots
on the face index. -/
theorem fixed_iff_subsystem (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hn : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) {a : F.P} (ha : a ∈ d.roots) :
    w a = a ↔ a ∈ subsystem d J := by
  obtain ⟨h,hd,e,_⟩ := reductive_root_hypotheses d red
  have hm := face_iff hx hn ho hw
  constructor
  · intro he
    have hδ := (hm _).mp (deltaFace_mem_face h hd (h.opposes e) hj).1
    by_contra hnot
    exact (deltaFace_pair_pos h hd (h.opposes e) hj
      (Finset.mem_sdiff.mpr ⟨ha,hnot⟩)).ne' (fixed_zero hw ha he hδ.2)
  intro hm'
  have hy : n^2 = 1 := by
    obtain ⟨g,hg⟩ := isConj_iff.mp hn
    rw [← hg,conj_pow,(expPoint red x).property,mul_one,mul_inv_cancel]
  obtain ⟨wi,_,hs⟩ := open_label red d hy hw (open_cell_self ho)
  have hi := action_involutive hw ((invol_iff _).mp hy)
  have hδ : d.rootSum - w d.rootSum ∈ FaceData.face d J := by
    apply (hm _).mpr
    refine ⟨?_,by rw [map_sub,wi.involutive,neg_sub]⟩
    intro b hb
    rcases hs b hb with he|he
    · rw [sub_pair,fixed_pair hw hb he,sub_self]
    exact (moved_pair h hw hi hb he).le
  have hz := faceLattice_pair_zero (hj.1.trans fun _ ha => (mem_simpleRoots.mp ha).1)
    (face_subset_faceLattice d J hδ) hm'
  exact (hs a ha).resolve_right fun ha' => (moved_pair h hw hi ha ha').ne' hz

theorem fixed_iff_index (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hn : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) {a : F.P} (ha : a ∈ simpleRoots d.roots) :
    w a = a ↔ a ∈ J := by
  obtain ⟨h,hd,e,_⟩ := reductive_root_hypotheses d red
  constructor
  · intro he
    have hδ := deltaFace_mem_face h hd (h.opposes e) hj
    have hz := fixed_zero hw (mem_simpleRoots.mp ha).1 he ((face_iff hx hn ho hw _).mp hδ.1).2
    by_contra hnot
    have hh := hδ.2 _ (Finset.mem_sdiff.mpr ⟨ha,hnot⟩)
    omega
  intro ha'
  exact (fixed_iff_subsystem hj hx hn ho hw (mem_simpleRoots.mp ha).1).mpr
    (mem_subsystem.mpr ⟨(mem_simpleRoots.mp ha).1,AddSubmonoid.subset_closure ha'⟩)

theorem fixed_roots (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hn : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) :
    d.roots.filter (fun a => w a = a) = subsystem d J := by
  ext a
  rw [Finset.mem_filter]
  exact ⟨fun h => (fixed_iff_subsystem hj hx hn ho hw h.1).mp h.2,fun h =>
    ⟨subsystem_subset d J h,(fixed_iff_subsystem hj hx hn ho hw (subsystem_subset d J h)).mpr h⟩⟩

end PhaseTwo.CReview
end
