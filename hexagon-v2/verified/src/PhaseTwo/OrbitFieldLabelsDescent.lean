import PhaseTwo.OrbitFieldLabelsSemilinear

/-! Descent of ideals by coefficient projections. No finiteness of the algebra is required. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K E R S : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra E S]
    {j : R →+* S} (h : Scalar.Extends K E j)
    (σ τ : E ≃ₐ[K] E)
open Module
variable [FiniteDimensional K E] [IsGalois K E]

theorem automorphism_span [Fintype (E ≃ₐ[K] E)] (f : E →ₗ[K] E) :
    ∃ c : (E ≃ₐ[K] E) → E, ∀ z, ∑ σ, c σ * σ z = f z := by
  let v := fun σ : E ≃ₐ[K] E => σ.toAlgHom.toLinearMap
  have hv : LinearIndependent E v :=
    (linearIndependent_algHom_toLinearMap K E E).comp _ AlgEquiv.coe_toAlgHom_injective
  have hs : Submodule.span E (Set.range v) = ⊤ := by
    apply hv.span_eq_top_of_card_eq_finrank
    rw [finrank_linearMap,finrank_self,mul_one,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp
    (show f ∈ Submodule.span E (Set.range v) by rw [hs];trivial)
  refine ⟨c,fun z => ?_⟩
  have hz := DFunLike.congr_fun hc z
  rw [LinearMap.sum_apply] at hz
  exact hz

omit [FiniteDimensional K E] [IsGalois K E] in
theorem projection_sum [Fintype (E ≃ₐ[K] E)] (f : E →ₗ[K] K) {c : (E ≃ₐ[K] E) → E}
    (hc : ∀ z, ∑ σ, c σ * σ z = algebraMap K E (f z)) (x : S) :
    j (h.part f x) = ∑ σ, c σ • coefficient h σ x := by
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs]
  simp only [map_sum,h.part_smul,coefficient_smul,coefficient_ground,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul,← Finset.sum_smul,hc]
  rw [Algebra.smul_def,map_mul,h.scalar,Algebra.smul_def]

theorem fixed_descent (I : Ideal S) :
    (∀ σ, translate h σ I = I) ↔ (I.comap j).map j = I := by
  constructor
  · intro hi
    refine le_antisymm Ideal.map_comap_le (fun x hx => (h.mem_map x).mpr (fun f => ?_))
    classical
    let := Fintype.ofFinite (E ≃ₐ[K] E)
    obtain ⟨c,hc⟩ := automorphism_span ((Algebra.linearMap K E).comp f)
    change j (h.part f x) ∈ I
    rw [projection_sum h f (c := c) hc]
    apply Ideal.sum_mem
    intro σ _
    have hσ := (translate_mem h σ I x).mpr hx
    rw [hi] at hσ
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left I _ hσ
  intro he σ
  rw [← he,translate_map]

theorem defined_iff (I : Ideal S) :
    (∃ J : Ideal R, J.map j = I) ↔ ∀ σ, translate h σ I = I := by
  constructor
  · rintro ⟨J,rfl⟩ σ
    exact translate_map h σ J
  exact fun hI => ⟨_,(fixed_descent h I).mp hI⟩

end
end PhaseTwo.OrbitFieldLabels
