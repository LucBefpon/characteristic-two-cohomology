import FrobBridgeOpenPull

/-! The comparison induced by matching two marked coordinate algebras
is an isomorphism of the actual locally ringed opens. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas Space
open CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R S : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {U : Set R} {V : Set S}
    (E Q : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E] [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q]
    [IsFractionRing S Q]

theorem coordinate_cancel (p : R →ₐ[K] S) (q : S →ₐ[K] R)
    (i : Set.MapsTo (comap p.toRingHom) (locus V) (locus U))
    (j : Set.MapsTo (comap q.toRingHom) (locus U) (locus V))
    (e : ∀ s, p (q s) = s) :
    overCoordinates p i E Q ≫ overCoordinates q j Q E = 𝟙 (source K Q V) := by
  have he : compose (coordinateMap q j Q E) (coordinateMap p i E Q) =
      unitMap (openRings K Q V) := by
    apply toTests_injective
    rw [toTests_comp,coordinateMap_tests,coordinateMap_tests,toTests_unit]
    apply Morphism.ext
    intro T _ _ x
    exact Subtype.ext (AlgHom.ext fun s => congrArg x.val (e s))
  change between Q Q (compose (coordinateMap q j Q E) (coordinateMap p i E Q)) = _
  rw [he]
  rfl

variable (e : R ≃ₐ[K] S) (h : comap e.toAlgHom.toRingHom ⁻¹' locus U = locus V)

include h in
omit [CharP K 2] in
theorem forward : Set.MapsTo (comap e.toAlgHom.toRingHom) (locus V) (locus U) :=
  fun x hx => (Set.ext_iff.mp h x).mpr hx

include h in
omit [CharP K 2] in
theorem backward : Set.MapsTo (comap e.symm.toAlgHom.toRingHom) (locus U) (locus V) := by
  intro x hx
  apply (Set.ext_iff.mp h _).mp
  change comap e.toAlgHom.toRingHom (comap e.symm.toAlgHom.toRingHom x) ∈ locus U
  have he : comap e.toAlgHom.toRingHom (comap e.symm.toAlgHom.toRingHom x) = x := by
    apply PrimeSpectrum.ext
    ext r
    change e.symm (e r) ∈ x.asIdeal ↔ _
    rw [e.symm_apply_apply]
  exact he.symm ▸ hx

def coordinateIso : source K Q V ≅ source K E U where
  hom := overCoordinates e.toAlgHom (forward e h) E Q
  inv := overCoordinates e.symm.toAlgHom (backward e h) Q E
  hom_inv_id := coordinate_cancel E Q _ _ _ _ e.apply_symm_apply
  inv_hom_id := coordinate_cancel Q E _ _ _ _ e.symm_apply_apply

theorem coordinateIso_app (r : R) :
    (coordinateIso E Q e h).hom.app ⊤ (openCoord K E U r) = openCoord K Q V (e r) :=
  coordinateMap_app _ _ _ _ _

theorem iso_along [IsDomain R] {C : R →+ R} {D : S →+ S}
    {ψ : Operator (openRings K E U) 1} {σ : Operator (openRings K Q V) 1}
    (he : ∀ r, D (e r) = e (C r))
    (hψ : ∀ r, ψ.app ⊤ (openCoord K E U r) = openCoord K E U (C r))
    (hσ : ∀ t, σ.app ⊤ (openCoord K Q V t) = openCoord K Q V (D t)) :
    Along (coordinateIso E Q e h).hom (sourceEquiv σ) (sourceEquiv ψ) :=
  along_over e.toAlgHom (forward e h) he hψ hσ

theorem source_unique [IsDomain R] (ψ τ : (source K E U).FromFrob)
    (h : ∀ r, sectionsOf ψ ⊤ (openCoord K E U r) = sectionsOf τ ⊤ (openCoord K E U r)) :
    ψ = τ :=
  Modules.ext (coordinate_pull (unitMap (openRings K E U)) (ψ := sourceEquiv.symm ψ)
    (σ := sourceEquiv.symm τ) h)

#print axioms coordinate_cancel
#print axioms coordinateIso
#print axioms coordinateIso_app
#print axioms iso_along
#print axioms source_unique

end
end FrobBridge
