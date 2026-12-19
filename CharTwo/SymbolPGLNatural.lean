import CharTwo.SymbolPGLCohomology

/-! # Restriction along SL₂ → PGL₂ on evaluation and symbols -/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

theorem natural :
    (SL2.reductive K).comparisonActions.Natural (reductive K).comparisonActions
      (projection K) (SL2.reductive K).maps (maps K) :=
  (SL2.reductive K).rational_natural (reductive K) _ _ _

theorem pullN_U : (projection K).pullN (fromPlane K (U K)) =
    (S K).polyD.restrict (SL2.u K) := by
  rw [from_U]
  change (S K).polyD.restrict ((projection K).pullQ (u K)) = _
  rw [pull_u]

theorem pullN_V : (projection K).pullN (fromPlane K (V K)) =
    (S K).polyD.restrict (SL2.v K) := by
  rw [from_V]
  change (S K).polyD.restrict ((projection K).pullQ (v K)) = _
  rw [pull_v]

abbrev slValue : P K →ₐ[K] (S K).Cone :=
  ((S K).coneAction (SL2.reductive K).smooth).firstInvariants.val.comp
    ((SL2.reductive K).maps.cup.toAlgHom.comp (SL2.cohomology K).toAlgHom)

theorem slValue_apply (p : P K) :
    slValue K p = ((SL2.reductive K).maps.cup (SL2.cohomology K p)).val := rfl

theorem pullN_plane (p : P K) :
    (projection K).pullN (fromPlane K p) = slValue K p := by
  have h : (projection K).pullN.comp (fromPlane K) = slValue K := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,slValue_apply,SL2.generator_value]
    fin_cases i
    · exact pullN_U K
    · exact pullN_V K
  exact DFunLike.congr_fun h p

theorem slValue_injective : Function.Injective (slValue K) :=
  fun _ _ h => (SL2.cohomology K).injective
    ((SL2.reductive K).maps.cup.injective (Subtype.ext h))

theorem pullN_injective : Function.Injective (projection K).pullN := by
  intro z w h
  obtain ⟨p,rfl⟩ := (plane K).symm.surjective z
  obtain ⟨q,rfl⟩ := (plane K).symm.surjective w
  change (projection K).pullN (fromPlane K p) = (projection K).pullN (fromPlane K q) at h
  rw [pullN_plane,pullN_plane] at h
  rw [slValue_injective K h]

/-- The actual restriction of derived endomorphisms is the inclusion
of the even subalgebra in the two-variable polynomial cohomology of SL₂. -/
theorem pullExt (z : (group K).FirstExt) :
    (projection K).pullExt z = SL2.cohomology K (value K z) := by
  apply (SL2.reductive K).maps.cup.injective
  rw [(natural K).squares.cup]
  apply Subtype.ext
  change (projection K).pullN ((maps K).cup z).val = slValue K (value K z)
  rw [←pullN_plane]
  exact congrArg (projection K).pullN ((plane K).symm_apply_apply _).symm

theorem pullExt_injective : Function.Injective (projection K).pullExt := by
  intro z w he
  rw [pullExt,pullExt] at he
  exact value_injective K ((SL2.cohomology K).injective he)

theorem pullExt_polynomial (p : E K) :
    (projection K).pullExt ((cohomology K).symm p) = SL2.cohomology K p.val := by
  rw [pullExt,←cohomology_val,AlgEquiv.apply_symm_apply]

theorem pullExt_range (p : P K) :
    SL2.cohomology K p ∈ (projection K).pullExt.range ↔ p ∈ E K := by
  constructor
  · rintro ⟨z,hz⟩
    change (projection K).pullExt z = SL2.cohomology K p at hz
    rw [pullExt] at hz
    exact (SL2.cohomology K).injective hz ▸ value_mem K z
  intro h
  exact ⟨_,pullExt_polynomial K ⟨p,h⟩⟩

theorem pullH (z : (group K).H) :
    (projection K).pullH z = SL2.cup K (cup K z).val := by
  exact (AlgEquiv.eq_symm_apply (S K).barExt).mpr
    (((projection K).pullExt_barExt z).symm.trans (pullExt K ((group K).barExt z)))

def graded : (group K).GrT ≃ₐ[K] E K := (maps K).symbol.trans (cohomology K)

theorem graded_degree (n : ℕ) (z : (group K).GrT) :
    z ∈ Symbol.grade K (group K).F n ↔ (graded K z).val.IsHomogeneous n :=
  ((reductive K).extSymbol_degree n z).symm.trans (degree K n _)

theorem pullGrT (z : (group K).GrT) :
    (projection K).pullGrT z = SL2.graded K (graded K z).val := by
  apply (SL2.reductive K).maps.symbol.injective
  rw [(natural K).squares.symbol,pullExt]
  rfl

theorem pullGrT_injective : Function.Injective (projection K).pullGrT := by
  intro z w he
  rw [pullGrT,pullGrT] at he
  exact (graded K).injective (Subtype.ext ((SL2.graded K).injective he))

end
end CharTwo.PGL2
