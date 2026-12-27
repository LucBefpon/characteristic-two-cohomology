import PhaseTwo.ManuscriptEmbeddingChartConeField

/-!
# A common denominator in the normalization
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {J : Type} [Field J] [Algebra K J] (D : Subalgebra K J) [IsFractionRing D J]
    [Algebra.FiniteType K D] [CharP K 2] [IsAlgClosed K]

theorem normalization_finite : Module.Finite D (integralClosure D J) := by
  let h := Model.finite (K := K) (S := D)
  let e := FractionRing.algEquiv D J
  rw [← integralClosure_map_algEquiv e]
  let i := (integralClosure D (FractionRing D)).equivMapOfInjective e.toAlgHom e.injective
  exact Module.Finite.of_surjective i.toLinearMap i.surjective

theorem normalization : ∃ (U : Subalgebra K J) (_ : IsFractionRing U J)
    (_ : IsNoetherianRing U) (_ : IsIntegrallyClosed U), D ≤ U ∧
    ∃ a : J, a ≠ 0 ∧ ∀ x ∈ U, a*x ∈ D := by
  let N := integralClosure D J
  let U := N.restrictScalars K
  let hf := normalization_finite D
  let hn := Algebra.FiniteType.isNoetherianRing K D
  have h₁ : IsFractionRing N J := integralClosure.isFractionRing_of_finite_extension J J
  have h₂ : IsNoetherianRing N := IsNoetherianRing.of_finite D N
  have h₃ : IsIntegrallyClosed N := integralClosure.isIntegrallyClosedOfFiniteExtension J
  refine ⟨U,h₁,h₂,h₃,fun x hx => N.algebraMap_mem (⟨x,hx⟩ : D),?_⟩
  obtain ⟨a,ha,h⟩ := Model.common (S := D) (E := J)
  refine ⟨a,(map_ne_zero_iff (algebraMap D J) (IsFractionRing.injective D J)).mpr ha,
    fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := h ⟨x,hx⟩
  exact (show (a : J)*x = (u : J) from hu).symm ▸ u.property

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
