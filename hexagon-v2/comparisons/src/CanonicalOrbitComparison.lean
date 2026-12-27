import CanonicalOrbitMatch
import CanonicalOrbitNatural

/-!
# Comparison with the volume form in Proposition 10.1

The module on the left consists of finite-support families in the
reversed dual of local cohomology. The module on the right is the
release's dual of top alternating multiderivations. The map preserves
degree in both directions, intertwines the actual actions, and takes
the section of the residue generator to the form dual to the frame.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.TheoremD
open CharTwo.AstraSprint.Lines (Null)
open CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Extension
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptVolume
open _root_.PhaseTwo.OrbitFieldStabilizer
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (x : Null G)

open CharTwo.Vertex.Injective
open _root_.PhaseTwo.ManuscriptPicard (poly canonical)
open _root_.PhaseTwo.ManuscriptVolume (Perfect Dilated)
open Commutator (symbol squared)
attribute [local instance] ring_char

variable (d : F.Data) {D : ℕ} {j : ℤ}

include d in
theorem identify (h : CanonicalForm (scale red x) (ordinary red x) D j) :
    let U := ordinaryIndex red x
    let L : Internal U := ordinaryGrading red x
    let X := ringAction red x
    ∃ (w : Omega U D j) (P : poly K (Fin D) (S red x))
      (M : Module (S red x) (sections U D)) (_ : IsScalarTower K (S red x) (sections U D))
      (e : S red x ≃ₗ[S red x] sections U D)
      (θ : sections U D ≃ₗ[S red x] canonical K (Fin D) (S red x))
      (V : G.Representation (sections U D))
      (W : G.Representation (canonical K (Fin D) (S red x))),
      Generates w ∧ (∀ g, (action_graded red x).omegaAction D j g w = w) ∧
      SectionMultiplication M ∧
      (∀ a i, (e a).val (i+j) = omegaMul (L.projection i a) w) ∧
      (e 1).val j = w ∧ (∀ q, q ≠ j → (e 1).val q = 0) ∧
      Function.Bijective (fun a : S red x => a • P) ∧
      PhaseTwo.ManuscriptPicard.Frame (S red x).val (fun s => (P.val s).val) ∧
      (∀ a, θ (e a) P = a) ∧
      (∀ c a, pushForm (scale red x c) (θ (e a)) =
        (↑(c^j) : K) • θ (e (scale red x c a))) ∧
      (∀ q z, (∀ i, i ≠ q → z.val i = 0) ↔
        ∀ c : Kˣ, pushForm (scale red x c) (θ z) = (↑(c^q) : K) • θ z) ∧
      (∀ g z i, (V.onPoints g z).val i = (action_graded red x).omegaAction D i g (z.val i)) ∧
      (∀ g z, W.onPoints g z = pushForm (Isomorphism.actEquiv X g) z) ∧
      Stage.Fixed V (e 1) ∧ Stage.Fixed W (θ (e 1)) ∧
      X.rep.TestMap V (e.restrictScalars K).toLinearMap ∧
      V.TestMap X.rep (e.restrictScalars K).symm.toLinearMap ∧
      V.TestMap W (θ.restrictScalars K).toLinearMap ∧
      W.TestMap V (θ.restrictScalars K).symm.toLinearMap := by
  intro U L X
  obtain ⟨w,P,hw,hg,hP,hgP,hdP⟩ := matched_generators red x d h
  let M := hw.sectionModule L
  let := hw.section_tower L
  let e := hw.moduleEquiv L
  let θ := e.symm.trans (volumeEquiv hP)
  have he (a : S red x) : θ (e a) = volumeEquiv hP a := by
    rw [show θ = e.symm.trans (volumeEquiv hP) from rfl,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  obtain ⟨V,hV,hv,hf,hb⟩ := hw.section_representation L (action_graded red x) hg
  have sep := G.separating_of_smooth red.smooth
  obtain ⟨W,hW,ht,hu⟩ := along_equiv sep V (θ.restrictScalars K)
  have hv' : Stage.Fixed V (e 1) := Stage.fixed_coact hv
  have hw' : Stage.Fixed W (θ (e 1)) := hv'.map ht
  have hne : ∃ s, P.val s ≠ 0 := by
    let := (normal red x).target
    by_contra! hn
    have hz : P = 0 := Subtype.ext (funext hn)
    exact one_ne_zero (hP.injective (show (1 : S red x) • P = (0 : S red x) • P
      from by rw [hz,smul_zero,smul_zero]))
  refine ⟨w,P,M,hw.section_tower L,e,θ,V,W,hw,hg,hw.section_multiplication L,
    hw.moduleEquiv_component L,(hw.section_generator L).1,(hw.section_generator L).2,hP,
    open_frame red x h.dimension hne hgP,?_,?_,?_,hV,?_,hv',hw',hf,hb,ht,hu⟩
  · intro a
    rw [he,volumeEquiv_apply]
  · intro c a
    rw [he,he]
    exact volume_natural hP (scale red x c) _ (hdP c) a
  · intro q z
    obtain ⟨a,rfl⟩ := e.surjective z
    obtain ⟨i,rfl⟩ : ∃ i, q = i+j := ⟨q-j,(sub_add_cancel q j).symm⟩
    rw [he]
    exact (pure_section L hw a i).symm.trans (homogeneous_form hP (scale red x) j hdP a i)
  intro g z
  obtain ⟨z,rfl⟩ := θ.surjective z
  obtain ⟨a,rfl⟩ := e.surjective z
  have ha : V.onPoints g (e a) = e (X.act g a) := by
    have hi := (Representation.intertwines_test _ _ _).mpr hf
    have hi' := (Representation.intertwines_points sep _ _ _).mp hi g a
    rw [AlgebraAction.act_rep] at hi'
    exact hi'
  have ht' : W.onPoints g (θ (e a)) = θ (V.onPoints g (e a)) := hW g _
  rw [ht',ha,he,he]
  have he' := volume_natural hP (Isomorphism.actEquiv X g) 1
    (fun s => (hgP g s).trans (one_smul K _).symm) a
  rw [one_smul] at he'
  exact he'.symm

#print axioms CanonicalOrbit.identify

end
end CanonicalOrbit
