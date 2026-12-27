import PhaseTwo.CReviewAction
import PhaseTwo.IntervalNested

/-!
# The interval of face indices and its residual action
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


theorem antitone_face (red : G.Reductive) (hi : OppositionStable d I)
    (hj : OppositionStable d J) :
    FaceData.face d J ≤ FaceData.face d I ↔ I ⊆ J := by
  obtain ⟨h,hd,e,_⟩ := reductive_root_hypotheses d red
  constructor
  · intro ht a ha
    have hδ := deltaFace_mem_face h hd (h.opposes e) hj
    have hz := (ht hδ.1).2 a ha
    by_contra hnot
    have hh := hδ.2 _ (Finset.mem_sdiff.mpr ⟨hi.1 ha,hnot⟩)
    omega
  exact fun h _ ha => ⟨ha.1,fun a h' => ha.2 a (h h')⟩

theorem interval_order (hi : OppositionStable d I) (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d I (lieAct red x) (lieU red x))
    (hx₀ : FaceConclusion.{u} red d J (lieAct red x₀) (lieU red x₀)) :
    (coneIdeal x ≤ coneIdeal x₀ ↔ I ⊆ J) ∧ (groupIdeal red x ≤ groupIdeal red x₀ ↔ I ⊆ J) :=
  ⟨(face_order red hx hx₀).trans (antitone_face red hi hj),
    (group_face_order red hx hx₀).trans (antitone_face red hi hj)⟩

theorem fixed_indices (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hn : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) :
    (simpleRoots d.roots).filter (fun a => w a = a) = J := by
  ext a
  rw [Finset.mem_filter]
  exact ⟨fun h => (fixed_iff_index hj hx hn ho hw h.1).mp h.2,
    fun h => ⟨hj.1 h,(fixed_iff_index hj hx hn ho hw (hj.1 h)).mpr h⟩⟩

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {M : AffineGroup K B} {D : M.Flag} {dM : D.Data} {e : M.Hom G}
  {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ} {m : M.Point K}
  {uM : D.P ≃ₗ[ℤ] D.P} {Q : AffineGroup K C} {V : Q.Flag} {dQ : V.Data}
  {α : M.Hom Q} {j : V.P →ₗ[ℤ] F.P} {uQ : V.P ≃ₗ[ℤ] V.P}
  {IM : Finset D.P} {IQ : Finset V.P}

/-- The two residual actions both come from the product of the parabolic
longest elements, with their order specified on the ambient lattice. -/
theorem interval_actions (h : d.RootSupport) (hi : OppositionStable d I) (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d I (lieAct red x) (lieU red x))
    (hx₀ : FaceConclusion.{u} red d J (lieAct red x₀) (lieU red x₀))
    (hn : IsConj (expPoint red x₀).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap)
    (hy : IsConj (expPoint red x).val y) (ho' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (p : Plus F w n hρ) (pr : Projected d w dQ j)
    (lab : Matched d w v n y e α dM dQ ρ j m uM uQ) :
    I ⊆ J ∧
    (∀ a, (w.symm.trans v) a = w_J h hj.1 (w_J h hi.1 a)) ∧
    (∀ a, uM (ρ a) = ρ (w_J h hj.1 (w_J h hi.1 a))) ∧
    (∀ a, j (uQ a) = w_J h hj.1 (w_J h hi.1 (j a))) := by
  obtain ⟨_,_,ex,⟨r⟩⟩ := reductive_root_hypotheses d red
  have hs : I ⊆ J := by
    apply (antitone_face red hi hj).mp
    intro a ha
    obtain ⟨hd,ha'⟩ := (face_iff hx₀ hn ho hw _).mp ha
    exact (face_iff hx hy ho' hv _).mpr ⟨hd,lab.nested _ ha'⟩
  have hinv : (e.point m)⁻¹ = e.point m := by rw [← map_inv,lab.label.inv]
  have him := action_involutive lab.ambient hinv
  have hiv := action_involutive hv (conjugate_inv ((invol_iff _).mp (expPoint red x).property) hy)
  have hmul (a : F.P) : (w.symm.trans v) a = w (v a) := by
    rw [← him]
    change w (v.symm a) = _
    rw [hiv]
  have hm (a : F.P) : w (v a) = w_J h hj.1 (w_J h hi.1 a) := by
    rw [open_action h hj hx₀ hn ho hw,open_action h hi hx hy ho' hv,
      w_J_comm_w₀ h (h.opposes ex) r hj,r.involutive]
  refine ⟨hs,fun a => (hmul a).trans (hm a),?_,?_⟩
  · intro a
    rw [← hm,p.restrict,lab.restriction]
  intro a
  rw [← hm,← hmul,LinearEquiv.trans_apply,lab.projection]
  have hj' : w.symm (j a) = j a := w.symm_apply_eq.mpr (pr.fixed _).symm
  rw [hj']

end PhaseTwo.CReview
end
