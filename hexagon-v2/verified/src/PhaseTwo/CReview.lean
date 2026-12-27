import PhaseTwo.CReviewRanks

/-!
# Theorem C with the explicit labels of the interval corollary

This version applies to any choice of the common residual data in
`Spectrum.Products`. The same face indices work on both sides, including
both residual groups, with the expected order, affine dimensions and actions.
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


structure PairedIndex (red : G.Reductive) (d : F.Data) (x : Null G) (J : Finset F.P) : Prop where
  stable : OppositionStable d J
  lie : FaceConclusion.{u} red d J (lieAct red x) (lieU red x)
  group : FaceConclusion.{u} red d J (groupAction red x) (groupU red x)

theorem index_unique (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃! J, PairedIndex.{u} red d x J := by
  obtain ⟨J,⟨hj,l,g⟩,hu⟩ := paired_face.{u} red d x
  exact ⟨J,⟨hj,l,g⟩,fun I hI => hu I ⟨hI.stable,hI.lie,hI.group⟩⟩

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {M : AffineGroup K B} {D : M.Flag} {dM : D.Data} {e : M.Hom G}
  {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ} {m : M.Point K}
  {uM : D.P ≃ₗ[ℤ] D.P} {Q : AffineGroup K C} {V : Q.Flag} {dQ : V.Data}
  {α : M.Hom Q} {j : V.P →ₗ[ℤ] F.P} {uQ : V.P ≃ₗ[ℤ] V.P}
  {IM : Finset D.P} {IQ : Finset V.P}

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redM : M.Reductive} {redQ : Q.Reductive} {zM : Null M} {z : Null Q}

open _root_.PhaseTwo.Slice

theorem theoremC_labels (hn : IsConj (expPoint red x₀).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap)
    (hy : IsConj (expPoint red x).val y) (ho' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (b : FixedBase d w e dM ρ) (p : Plus F w n hρ) (pr : Projected d w dQ j)
    (lab : Matched d w v n y e α dM dQ ρ j m uM uQ)
    (hm : (expPoint redM zM).val = m) (hz : (expPoint redQ z).val = α.point m) :
    let h := (reductive_root_hypotheses d red).1
    ∃ (I J : Finset F.P) (IM : Finset D.P) (IQ : Finset V.P)
      (i : PairedIndex.{u} red d x I) (t : PairedIndex.{u} red d x₀ J),
      PairedIndex.{u} redM dM zM IM ∧ PairedIndex.{u} redQ dQ z IQ ∧
      I ⊆ J ∧ coneIdeal x ≤ coneIdeal x₀ ∧ groupIdeal red x ≤ groupIdeal red x₀ ∧
      (simpleRoots dQ.roots).image j = J ∧ J.image ρ = simpleRoots dM.roots ∧
      IQ.image j = I ∧ I.image ρ = IM ∧
      antiFixed w = faceLattice d J ∧ antiFixed v = faceLattice d I ∧
      (∀ a, w a = d.w₀ (w_J h t.stable.1 a)) ∧
      (∀ a, v a = d.w₀ (w_J h i.stable.1 a)) ∧
      (∀ a, (w.symm.trans v) a = w_J h t.stable.1 (w_J h i.stable.1 a)) ∧
      (∀ a, uM (ρ a) = ρ (w_J h t.stable.1 (w_J h i.stable.1 a))) ∧
      (∀ a, j (uQ a) = w_J h t.stable.1 (w_J h i.stable.1 (j a))) ∧
      p_w d w + r_w w = D_J d J ∧ p_w d v + r_w v = D_J d I ∧
      p_w d w + p_w dQ uQ = p_w d v ∧ r_w w + r_w uQ = r_w v ∧
      p_w dM uM = p_w dQ uQ ∧ r_w uM = r_w uQ ∧
      D_J d J + D_J dQ IQ = D_J d I ∧ D_J d J + D_J dM IM = D_J d I := by
  intro h
  obtain ⟨I,i,_⟩ := index_unique.{u} red d x
  obtain ⟨J,t,_⟩ := index_unique.{u} red d x₀
  obtain ⟨IM,iM,_⟩ := index_unique.{u} redM dM zM
  obtain ⟨IQ,iQ,_⟩ := index_unique.{u} redQ dQ z
  obtain ⟨hs,hwv,huM,huQ⟩ := interval_actions h i.stable t.stable i.lie t.lie
    hn ho hw hy ho' hv p pr lab
  obtain ⟨hL,hG⟩ := interval_order i.stable t.stable i.lie t.lie
  obtain ⟨hQ,hM⟩ := simple_images t.stable t.lie hn ho hw b p pr
  obtain ⟨heQ,heM⟩ := residual_indices i.stable t.stable i.lie t.lie
    hn ho hw hy ho' hv b p pr lab hm hz iM.stable iQ.stable iM.lie iQ.lie
  have hn' := conjugate_inv ((invol_iff _).mp (expPoint red x₀).property) hn
  have hy' := conjugate_inv ((invol_iff _).mp (expPoint red x).property) hy
  have hi := (open_label red d ((invol_iff _).mpr hn') hw (open_cell_self ho)).1
  have hi' := (open_label red d ((invol_iff _).mpr hy') hv (open_cell_self ho')).1
  have hMs := (reductive_root_hypotheses dM redM).1.signed
  have hQs := (reductive_root_hypotheses dQ redQ).1.signed
  have hp := p_add pr hi hi' h.signed hQs lab.nested lab.projection
  have hr := rank_add hw hn' hv hy' hi hi' pr lab
  have hp' := residual_p hMs hQs b p pr lab
  have hr' := residual_r hw hn' p pr lab
  have hc := (counts t.stable t.lie hn ho hw).2.2
  have hc' := (counts i.stable i.lie hy ho' hv).2.2
  have hcM := (counts iM.stable iM.lie (by rw [hm]) lab.label.dense lab.label.imp).2.2
  have hcQ := (counts iQ.stable iQ.lie (by rw [hz]) lab.dense lab.quotient).2.2
  exact ⟨I,J,IM,IQ,i,t,iM,iQ,hs,hL.mpr hs,hG.mpr hs,hQ,hM,heQ,heM,
    anti_eq_faceLattice t.stable t.lie hn ho hw,anti_eq_faceLattice i.stable i.lie hy ho' hv,
    open_action h t.stable t.lie hn ho hw,open_action h i.stable i.lie hy ho' hv,
    hwv,huM,huQ,hc,hc',hp,hr,hp',hr',by omega,by omega⟩

end PhaseTwo.CReview
end
