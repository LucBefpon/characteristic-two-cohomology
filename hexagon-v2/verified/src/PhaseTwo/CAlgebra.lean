import PhaseTwo.OrbitFace
import PhaseTwo.OrbitActual
import PhaseTwo.RepCentralizer
import PhaseTwo.RepRank
import PhaseTwo.RepIntegration
import PhaseTwo.CCommon

/-!
# Theorem C on the paired coordinate algebras

For every null vector the orbit ideals are matched by the order isomorphism
of OrbitOrder. Here the equality of the two reduced stabilizers is given
on defining ideals. The restriction of the splitting is characterized
on the actual invariant algebras and satisfies the symbol condition.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

theorem reduced_stabilizers (red : G.Reductive) (x : Null G) :
    ((G.involutionAction red.smooth).schemeStabilizer (atE red x)).ideal.radical =
    ((G.coneAction red.smooth).schemeStabilizer (coneEval x.val x.property)).ideal.radical ∧
    ((groupAction red x).schemeStabilizer (groupPoint red x)).ideal.radical =
    ((lieAct red x).schemeStabilizer (atRep x.property)).ideal.radical := by
  rw [stabilizer_radical,stabilizer_radical,stabilizer_pair,stabilizer_radical,
    stabilizer_radical,stabilizer_close]
  exact ⟨rfl,rfl⟩

structure RestrictedSplitting (red : G.Reductive) (x : Null G)
    (e : lieRing red x ≃ₐ[K] groupRing red x) : Prop where
  equiv : (firstAction (lieAct red x) red.smooth).Equivariant
    (firstAction (groupAction red x) red.smooth) e.toAlgHom
  inverse : (firstAction (groupAction red x) red.smooth).Equivariant
    (firstAction (lieAct red x) red.smooth) e.symm.toAlgHom
  descends : ∀ v, e (cupL red x v) = cupG red x v
  leading : ∀ q : ℕ, ∀ v ∈ G.Hq q, ∃ h : e (cupL red x v) ∈ orderAtOne red x q,
    actualSymbols red x (term _ q _ h) = cupL red x v

theorem unique_restriction (red : G.Reductive) (x : Null G) :
    ∃! e, RestrictedSplitting red x e := by
  obtain ⟨e,he,h⟩ := paired_invariants red x
  have sep := G.separating_of_smooth red.smooth
  refine ⟨e,⟨equivariant_of_points sep (fun g v => (he g v).symm),
    equivariant_of_points sep ?_,h,?_⟩,?_⟩
  · intro g v
    apply e.injective
    change e ((firstAction (lieAct red x) red.smooth).act g (e.symm v)) = e (e.symm _)
    rw [AlgEquiv.apply_symm_apply]
    exact (he g (e.symm v)).trans (by rw [AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply])
  · intro q v hv
    rw [h]
    exact actualSymbols_lift red x q v hv
  intro e' he'
  ext a
  obtain ⟨v,rfl⟩ := cupL_surj red x a
  rw [he'.descends,h]

structure PairedAlgebras (red : G.Reductive) (d : F.Data) (x : Null G) : Prop where
  stabilizers : ((G.involutionAction red.smooth).schemeStabilizer (atE red x)).ideal.radical =
    ((G.coneAction red.smooth).schemeStabilizer (coneEval x.val x.property)).ideal.radical
  connected : G.Connected ((G.coneAction red.smooth).stabilizer
    (coneEval x.val x.property) : Set (G.Point K))
  ranks : finrank K ((G.involutionAction red.smooth).orbitDifferential (atE red x)).range =
    finrank K ((G.coneAction red.smooth).orbitDifferential (coneEval x.val x.property)).range
  cone : ∀ p, tangentMap red x (initialMap G (groupIdeal red x) p) =
    quotient x.property (G.polyD.restrict p)
  reduction : ∀ z, tangentMap red x z = 0 ↔ z^2 = 0
  lie_res : (G.coneAction red.smooth).lieInvariants.map (quotient x.property) =
    (lieAct red x).lieInvariants
  group_res : (G.involutionAction red.smooth).lieInvariants.map (groupRes red x) =
    (groupAction red x).lieInvariants
  lie_chain : Chain (lieAct red x) (atRep x.property)
  group_chain : Chain (groupAction red x) (groupPoint red x)
  splitting : ∃! e, RestrictedSplitting red x e
  face : ∃! J, OppositionStable d J ∧
    FaceConclusion.{u} red d J (lieAct red x) (lieU red x) ∧
    FaceConclusion.{u} red d J (groupAction red x) (groupU red x)

theorem theoremC_orbit (red : G.Reductive) (d : F.Data) (x : Null G) :
    PairedAlgebras.{u} red d x := by
  obtain ⟨l,g,h,k⟩ := restriction_and_images red x
  exact ⟨(reduced_stabilizers red x).1,Rep.cone_stabilizer_connected red x.property,
    Rep.orbit_differential_rank red x,embedded red x,tangentMap_zero red x,l,g,h,k,
    unique_restriction red x,paired_face red d x⟩

end
end PhaseTwo.Orbit
