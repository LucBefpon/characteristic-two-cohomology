import PhaseTwo.AutoLiftAdjoin

/-!
# Extending a field automorphism to any algebraically closed overfield

The overfield can have arbitrary transcendence degree and the ground
extension can be inseparable. Only the auxiliary automatic algebraicity
over the maximal graph domain enters the algebraic-closure theorem.
-/
namespace PhaseTwo.AutoLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {L : Type} [Field L] {S : Subring (L × L)}
variable [IsAlgClosed L]

theorem maximal_extension (h : Maximal Graph S) :
    ∃ φ : L ≃+* L, ∀ p ∈ S, φ p.1 = p.2 := by
  let : IsAlgClosure (domain S) L :=
    { isAlgClosed := inferInstance, isAlgebraic := maximal_algebraic h }
  refine ⟨IsAlgClosure.equivOfEquiv L L h.1.auto,fun p hp => ?_⟩
  exact (IsAlgClosure.equivOfEquiv_algebraMap L L h.1.auto (left S ⟨p,hp⟩)).trans
    (h.1.auto_spec ⟨p,hp⟩)

theorem ring {B : Type} [CommRing B] (j : B →+* L) (hj : Function.Injective j)
    (τ : B ≃+* B) : ∃ σ : L ≃+* L, ∀ b : B, σ (j b) = j (τ b) := by
  obtain ⟨S,hS,h⟩ := (graph_relation j τ hj).maximal
  obtain ⟨σ,hσ⟩ := maximal_extension h
  exact ⟨σ,fun b => hσ _ (hS ⟨b,rfl⟩)⟩

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L]

theorem exists_lift (L : Type) [Field L] [IsAlgClosed L] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] (τ : E ≃ₐ[K] E) :
    ∃ σ : L ≃ₐ[K] L, ∀ b : E, σ (algebraMap E L b) = algebraMap E L (τ b) := by
  obtain ⟨e,he⟩ := ring (algebraMap E L) (algebraMap E L).injective τ.toRingEquiv
  have hc : ∀ c : K, e (algebraMap K L c) = algebraMap K L c := by
    intro c
    rw [IsScalarTower.algebraMap_apply K E L,he]
    exact congrArg (algebraMap E L) (τ.commutes c)
  exact ⟨{ e with commutes' := hc },he⟩

theorem onto [Normal K E] :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E) := by
  intro τ
  obtain ⟨σ,h⟩ := exists_lift L τ
  refine ⟨σ,AlgEquiv.ext fun b => (algebraMap E L).injective ?_⟩
  exact (σ.restrictNormal_commutes E b).trans (h b)

end
end PhaseTwo.AutoLift
