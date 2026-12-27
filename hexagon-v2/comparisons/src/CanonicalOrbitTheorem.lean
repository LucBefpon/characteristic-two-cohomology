import CanonicalOrbitRational

/-!
# Proposition 10.1 in the intrinsic canonical module

Here both the ring and the action are the ordinary Lie normalization of
the release. In particular the dimension and the generator degree are
computed from the same face and moving Levi as in the proposition.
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

open CharTwo.Extension.Rigidity
open _root_.PhaseTwo.ManuscriptOrdinary _root_.PhaseTwo.Criteria
variable (d : F.Data)

/-- Arbitrary matching open label, Levi and face. -/
theorem orbit_at {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} {ι : L.Hom G} {FL : L.Flag} {dL : FL.Data}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {J : Finset F.P}
    (redL : L.Reductive) (hι : IsLevi ι)
    (hl : (ι.point (R := K)).range ≤ moving_group F n)
    (hn : F.Implements n w.toLinearMap) (ho : OpenAt F n)
    (hr : RootPosition d ι dL e w) (hc : IsConj (expPoint red x).val n)
    (hj : OppositionStable d J) (hs : FaceConclusion.{0} red d J (lieAct red x) (lieU red x)) :
    d.degree (deltaFace d J) = 2 * (d.degree (deltaFace d J) / 2) ∧
    (action_graded red x).FixedGenerator (D_J d J) (d.degree (deltaFace d J) / 2 + additive dL) ∧
    (action_graded red x).RationalShift (D_J d J) (d.degree (deltaFace d J) / 2 + additive dL) ∧
    (action_graded red x).ModuleShift (ordinaryGrading red x) (D_J d J)
      (d.degree (deltaFace d J) / 2 + additive dL) ∧
    LowestLine (ordinaryIndex red x) (D_J d J) (d.degree (deltaFace d J) / 2 + additive dL) := by
  obtain ⟨he,h⟩ := canonical_at red redL hι hl hn ho hr x hc hj hs
  exact ⟨he,fixed_generator red x d h,rational_shift red x d h,
    module_shift red x d h,lowest_line red x d h⟩

/-- No given normalization, parameters, canonical isomorphism, depth,
good filtration, face or open orbit label is required. -/
theorem orbit :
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
    CanonicalForm (scale red x) (ordinary red x) (D_J d J)
      (d.degree (deltaFace d J) / 2 + additive dL) ∧
    (action_graded red x).FixedGenerator (D_J d J) (d.degree (deltaFace d J) / 2 + additive dL) ∧
    (action_graded red x).RationalShift (D_J d J) (d.degree (deltaFace d J) / 2 + additive dL) ∧
    (action_graded red x).ModuleShift (ordinaryGrading red x) (D_J d J)
      (d.degree (deltaFace d J) / 2 + additive dL) ∧
    LowestLine (ordinaryIndex red x) (D_J d J) (d.degree (deltaFace d J) / 2 + additive dL) := by
  obtain ⟨n,w,hn,ho,hc,_,hN,redL,FL,dL,e,J,hι,hr,hj,hs,hw,hz,_,_,_,he,h⟩ :=
    proposition10_1.{0} red d x
  exact ⟨hN,n,w,hn,ho,hc,redL,FL,dL,e,J,hι,hr,hj,hs,hw,hz,he,h,
    fixed_generator red x d h,rational_shift red x d h,module_shift red x d h,lowest_line red x d h⟩

#print axioms CanonicalOrbit.orbit_at
#print axioms CanonicalOrbit.orbit

end
end CanonicalOrbit
