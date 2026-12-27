import FrobBridgeRealize
import FrobBridgeLie

/-! The simultaneous application. One coordinate choice precedes all
dense parameters and all paired closures. For each mark onSource_spec
gives the very operator used by Attached and Linked, uniformly across
the target quantifiers. The operators on Lie invariants are their
ring transports, with the correspondence of PhaseTwo.theoremC_splitting.
AtTarget.support is in FrobBridgeSupportResult. -/
namespace FrobBridge
open Char2Atlas QuotAtlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}

omit [CharP K 2] [IsAlgClosed K] in
theorem inverse_action {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {e : R ≃ₐ[K] S} {C : R →+ R} {D : S →+ S} (h : ∀ a, D (e a) = e (C a)) :
    ∀ b, C (e.symm.toAlgHom b) = e.symm.toAlgHom (D b) := by
  intro b
  obtain ⟨a,rfl⟩ := e.surjective b
  change C (e.symm (e a)) = e.symm (D (e a))
  rw [h,e.symm_apply_apply,e.symm_apply_apply]

/-- Only the release group, flag and their indicated structure are
inputs. The ambient, open and target operators, and the comparisons
to the reduced affine closures, are outputs. -/
theorem simultaneous_sheaves (red : G.Reductive) (d : F.Data) :
    ∃ (_ : d.RootGroups) (C : Untwist K G.T →+ Untwist K G.T)
      (D : Untwist K G.H →+ Untwist K G.H)
      (P : coneM red →+ coneM red) (Q : involutionM red →+ involutionM red),
      OnCharts d (G.tateUntwist red.smooth) C ∧ OnCharts d (G.cupUntwist red.smooth) D ∧
      OnCharts d (coneActionM red) P ∧ OnCharts d (involutionActionM red) Q ∧
      PhaseTwo.RestrictionSplitting (G.coneAction red.smooth)
        (lieOperator (G.coneAction red.smooth) P) ∧
      PhaseTwo.RestrictionSplitting (G.involutionAction red.smooth)
        (lieOperator (G.involutionAction red.smooth) Q) ∧
      (∀ x : G.FirstExt,
        lieOperator (G.involutionAction red.smooth) Q
          (PhaseTwo.groupEvalLie red (PhaseTwo.splitting red x)) =
        PhaseTwo.groupEvalLie red (PhaseTwo.splitting red ((PhaseTwo.coneEvalLie red).symm
          (lieOperator (G.coneAction red.smooth) P (PhaseTwo.coneEvalLie red x))))) ∧
      (∀ a, D (cupMap red a) = cupMap red (C a)) ∧
      (∀ a, P (coneV red a) = coneV red (C a)) ∧
      (∀ a, Q (involutionV red a) = involutionV red (C a)) ∧
      ∃ (t : Base.Splits d (G.tateUntwist red.smooth) C)
        (b : Base.Splits d (coneActionM red) P) (c : Base.Splits d (involutionActionM red) Q),
        (∀ p : d.RootGroups, ∃ hn : p.n^2 = 1,
          let X := G.tateUntwist red.smooth
          let j := tateRoot red hn
          Chart p X (G.σ.comp j) ∧
          ∃ h : SourceAndTargets red d X j C (splittingOnly X),
            Attached (coneV red).symm.toAlgHom b t h ∧
            Attached (involutionV red).symm.toAlgHom c t h) ∧
        ∀ x : Null G, RealizedPair red d D b c x := by
  obtain ⟨p,C,D,hc,hd,hcd,dense,pairs⟩ := coordinated red d
  obtain ⟨t,P,Q,hp,hq,cp,cq,b,c⟩ := ambient_choices red p hc
  refine ⟨p,C,D,P,Q,hc,hd,cp,cq,lieOperator_splits _ _ cp,lieOperator_splits _ _ cq,
    lie_pair red hp hq,hcd,hp,hq,t,b,c,?_,
    fun x => realize_pair red hcd hp hq cp cq b c x (pairs x)⟩
  intro p'
  obtain ⟨hn,chart,h⟩ := dense p'
  let := cp.all.choose
  let := cq.all.choose
  exact ⟨hn,chart,h,attach (coneV red).symm.surjective (inverse_action hp) b t h,
    attach (involutionV red).symm.surjective (inverse_action hq) c t h⟩

#check simultaneous_sheaves
#print axioms simultaneous_sheaves

end
end FrobBridge
