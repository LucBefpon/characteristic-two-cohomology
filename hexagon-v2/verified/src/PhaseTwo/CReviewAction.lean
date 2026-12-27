import PhaseTwo.CReviewRoots

/-!
# The longest-element formula and integral face lattice for open representatives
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


/-- The normalizer at the open orbit has the prescribed action on every
character, including the central characters. -/
theorem open_action (h : d.RootSupport) (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hn : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) (a : F.P) :
    w a = d.w₀ (w_J h hj.1 a) := by
  have hi : n^2 = 1 := (invol_iff _).mpr
    (conjugate_inv ((invol_iff _).mp (expPoint red x).property) hn)
  have hs := (open_label red d hi hw (open_cell_self ho)).2.2
  have hl : F.Longest ((w_J h hj.1).trans w) := by
    apply (d.longest_iff_signs red _).mpr
    refine ⟨F.normalizerMaps.mul_mem ⟨_,hw⟩ (w_J_normalizes h hj.1),?_⟩
    intro b hb
    rw [LinearEquiv.trans_apply]
    by_cases hm : b ∈ subsystem d J
    · have hb' := w_J_neg_subsystem h hj.1 hm
      have hr := subsystem_subset d J hb'
      rw [← map_neg,(fixed_iff_subsystem hj hx hn ho hw hr).mpr hb']
      exact hr
    have hm' := Finset.mem_sdiff.mp (w_J_perm_outside h hj.1 (Finset.mem_sdiff.mpr ⟨hb,hm⟩))
    exact (hs _ hm'.1).resolve_left fun e => hm'.2 ((fixed_iff_subsystem hj hx hn ho hw hm'.1).mp e)
  have he := DFunLike.congr_fun (Longest.unique red hl d.longest) (w_J h hj.1 a)
  rwa [LinearEquiv.trans_apply,w_J_involutive] at he

theorem anti_eq_faceLattice (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hn : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) :
    antiFixed w = faceLattice d J := by
  obtain ⟨h,_,_,_⟩ := reductive_root_hypotheses d red
  ext a
  rw [mem_antiFixed]
  constructor
  · intro ha
    have hz {b : F.P} (hb : b ∈ subsystem d J) : Lattice.pair a (d.coroot b) = 0 :=
      fixed_zero hw (subsystem_subset d J hb)
        ((fixed_iff_subsystem hj hx hn ho hw (subsystem_subset d J hb)).mpr hb) ha
    have he : w_J h hj.1 a = a := by
      rw [w_J_apply,reflectSum]
      have hh : ∑ c ∈ faceCascade h hj.1, Lattice.pair a (d.coroot c) • c = 0 :=
        Finset.sum_eq_zero fun c hc => by
          rw [hz (faceCascade_subset h hj.1 hc),zero_smul]
      rw [hh,sub_zero]
    have hl := open_action h hj hx hn ho hw a
    rw [he,ha] at hl
    exact ⟨(d.mem_Γ _).mpr (by rw [← hl,neg_neg]),fun b hb =>
      hz (mem_subsystem.mpr ⟨(mem_simpleRoots.mp (hj.1 hb)).1,AddSubmonoid.subset_closure hb⟩)⟩
  intro ha
  rw [open_action h hj hx hn ho hw,w_J_fix_faceLattice h hj.1 ha]
  exact neg_injective (by rw [neg_neg,← (d.mem_Γ a).mp ha.1])

/-- The shared affine factor has the dimension attached to the face. -/
theorem counts (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hn : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) :
    p_w d w = d.N - N_J d J ∧ r_w w = r_J d J ∧ p_w d w + r_w w = D_J d J := by
  obtain ⟨h,_,_,_⟩ := reductive_root_hypotheses d red
  have hp : p_w d w = d.N - N_J d J := by
    rw [p_w_eq_N_sub_fixed_pos h.signed,fixed_roots hj hx hn ho hw,N_J]
  have hr : r_w w = r_J d J := by
    rw [r_w,anti_eq_faceLattice hj hx hn ho hw,reductive_finrank_faceLattice d red hj]
  exact ⟨hp,hr,by rw [hp,hr,D_J]⟩

end PhaseTwo.CReview
end
