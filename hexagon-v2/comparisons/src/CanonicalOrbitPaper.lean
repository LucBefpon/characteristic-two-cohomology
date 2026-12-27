import CanonicalOrbitTheorem
import CanonicalOrbitComparison

/-!
# The canonical module and its invariant generator

For each null element, take the label, moving Levi and face of the
release proposition. Both module descriptions and their comparison
use the same dimension and ordinary degree.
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

variable (d : F.Data)

open CharTwo.Extension.Rigidity
open _root_.PhaseTwo.ManuscriptOrdinary _root_.PhaseTwo.Criteria

theorem paper :
    Normalizes (lieAct red x) (ringAction red x) (inj red x) ∧
    ∃ (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P), F.Implements n w.toLinearMap ∧ OpenAt F n ∧
    IsConj (expPoint red x).val n ∧
    let H := moving_group F n
    ∃ (redL : (Hull.scheme H).Reductive) (FL : (Hull.scheme H).Flag)
      (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P) (J : Finset F.P),
    IsLevi (Hull.incl H) ∧ RootPosition d (Hull.incl H) dL e w ∧
    OppositionStable d J ∧ FaceConclusion.{0} red d J (lieAct red x) (lieU red x) ∧
    (∀ hs : d.RootSupport, ∀ hj : OppositionStable d J, ∀ a, w a = d.w₀ (w_J hs hj.1 a)) ∧
    (additive dL = 0 ↔ CascadeCorootsMod2Indep redL) ∧
    d.degree (deltaFace d J) = 2 * (d.degree (deltaFace d J) / 2) ∧
    let D := D_J d J
    let j := d.degree (deltaFace d J) / 2 + (additive dL : ℤ)
    CanonicalForm (scale red x) (ordinary red x) D j ∧
    (action_graded red x).FixedGenerator D j ∧
    (action_graded red x).RationalShift D j ∧
    (action_graded red x).ModuleShift (ordinaryGrading red x) D j ∧
    LowestLine (ordinaryIndex red x) D j ∧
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
  obtain ⟨hN,n,w,hn,ho,hc,redL,FL,dL,e,J,hι,hr,hj,hs,hw,hz,he,h,hf,hq,hm,hl⟩ := orbit red x d
  exact ⟨hN,n,w,hn,ho,hc,redL,FL,dL,e,J,hι,hr,hj,hs,hw,hz,he,h,hf,hq,hm,hl,identify red x d h⟩

#print axioms CanonicalOrbit.paper

end
end CanonicalOrbit
