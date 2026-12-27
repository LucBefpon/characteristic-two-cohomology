import PhaseTwo.ManuscriptVolumeRootMotion
import PhaseTwo.ManuscriptOrdinary

/-!
# Identification of the defect and the canonical degree at every open label
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open CharTwo.Vertex CharTwo.Vertex.Free CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

open _root_.PhaseTwo.ManuscriptOrdinary

omit [Algebra.FiniteType K A] in
theorem additive_zero (redL : L.Reductive) (dL : FL.Data) :
    additive dL = 0 ↔ CascadeCorootsMod2Indep redL := by
  obtain ⟨_,_,h₀,_⟩ := full_dense_model redL dL
  obtain ⟨_,_,ex,⟨r⟩⟩ := reductive_root_hypotheses dL redL
  rw [← single_point_iff redL h₀,single_point_iff_at_flag redL h₀ dL,
    coroot_indep_iff_orbitPsi_ker_bot,← Submodule.finrank_eq_zero,additive]
  have hr := (dL.orbitPsi (ZMod 2)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_coe,ex.rank r.involutive] at hr
  omega

theorem canonical_at (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (hl : (ι.point (R := K)).range ≤ moving_group F n)
    (hn : F.Implements n w.toLinearMap) (ho : OpenAt F n)
    (h : RootPosition d ι dL e w) (x : Null G) (hc : IsConj (expPoint red x).val n)
    (hj : OppositionStable d J) (hs : FaceConclusion.{0} red d J (lieAct red x) (lieU red x)) :
    d.degree (deltaFace d J) = 2 * (d.degree (deltaFace d J) / 2) ∧
    CanonicalForm (scale red x) (ordinary red x) (D_J d J)
      (d.degree (deltaFace d J) / 2 + additive dL) := by
  have hi : n^2 = 1 := (invol_iff _).mpr
    (conjugate_inv ((invol_iff _).mp (expPoint red x).property) hc)
  have ha := fun h' => CReview.open_action h' hj hs hc ho hn
  have hb := fun a ha => CReview.fixed_iff_subsystem hj hs hc ho hn (a := a) ha
  obtain ⟨r⟩ := dL.cascadeParameters_exist redL
  obtain ⟨hu,_⟩ := cascade_scheme red redL hι h hn hi ho hb r
  let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
  obtain ⟨J',⟨hj',hs',_⟩,_⟩ := paired_face.{0} red d y
  obtain ⟨h₁,h₂,_⟩ := reductive_root_hypotheses d red
  have he : J' = J := face_unique_of_opp h₁ h₂ (d.orderSectionData red).opposes hj' hj
    (fun a => (CReview.face_iff hs' hu.symm ho hn a.val).trans (CReview.face_iff hs hc ho hn a.val).symm)
  subst J'
  refine ⟨(degree_det red redL hι hj ha hb h).1,canonical_of_generator hs ?_⟩
  exact (generator red redL hι hl hn hi ho h r hj hs' hu.symm).move (hu.symm.trans hc.symm)

end
end PhaseTwo.ManuscriptVolume
