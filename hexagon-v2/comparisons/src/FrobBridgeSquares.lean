import FrobBridgeSpectrum

/-! The triangles of ambient restrictions are equalities of the
locally ringed maps as well as identities on the coordinates. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas Space
open CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R S T : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (E Q D : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E] [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q]
    [IsFractionRing S Q] [Field D] [Algebra K D] [Algebra T D] [IsScalarTower K T D]
    [IsFractionRing T D]
    (p : R →ₐ[K] S) (q : S →ₐ[K] T) {U : Set R} {V : Set S} {W : Set T}

theorem overCoordinates_comp
    (i : Set.MapsTo (comap p.toRingHom) (locus V) (locus U))
    (j : Set.MapsTo (comap q.toRingHom) (locus W) (locus V))
    (k : Set.MapsTo (comap (q.comp p).toRingHom) (locus W) (locus U)) :
    overCoordinates q j Q D ≫ overCoordinates p i E Q =
      overCoordinates (q.comp p) k E D := by
  have eq : compose (coordinateMap p i E Q) (coordinateMap q j Q D) =
      coordinateMap (q.comp p) k E D := by
    apply toTests_injective
    rw [toTests_comp,coordinateMap_tests,coordinateMap_tests,coordinateMap_tests]
    rfl
  exact congrArg (between E D) eq

theorem spectrumMap_comp :
    spectrumMap Q D q ≫ spectrumMap E Q p = spectrumMap E D (q.comp p) := by
  unfold spectrumMap toAmbient
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]
  exact congrArg (fun z => (wholeIso K T D).inv ≫ z ≫ (wholeIso K R E).hom)
    (overCoordinates_comp E Q D p q (U := Set.univ) (V := Set.univ) (W := Set.univ)
      (fun _ _ => full_mem _) (fun _ _ => full_mem _) (fun _ _ => full_mem _))

theorem open_square (V : Set S) :
    intoSpectrum K S Q V ≫ spectrumMap E Q p = toAmbient E Q p V := by
  let i : Set.MapsTo (comap p.toRingHom) (locus Set.univ) (locus Set.univ) :=
    fun _ _ => full_mem _
  let j : Set.MapsTo (comap p.toRingHom) (locus V) (locus Set.univ) :=
    fun _ _ => full_mem _
  let l := compose (unbundle K S Q) (subspaceMap (Base.rings K S Q) (zariski V))
  have eq : compose (coordinateMap p i E Q) l = coordinateMap p j E Q := by
    apply Gives.unique (v := (IsScalarTower.toAlgHom K S Q).comp p)
    · intro x r
      change ((coordinateMap p i E Q).app ⊤ (openCoord K E Set.univ r)).val
        ⟨fullPoint x.val,trivial⟩ = _
      rw [coordinateMap_app]
      rfl
    · intro x r
      rw [coordinateMap_app]
      rfl
  exact congrArg (fun u => between E Q u ≫ (wholeIso K R E).hom) eq

theorem ambient_square
    (j : Set.MapsTo (comap q.toRingHom) (locus W) (locus V)) :
    overCoordinates q j Q D ≫ toAmbient E Q p V = toAmbient E D (q.comp p) W := by
  exact congrArg (fun z => z ≫ (wholeIso K R E).hom)
    (overCoordinates_comp E Q D p q (U := Set.univ) (fun _ _ => full_mem _) j
      (fun _ _ => full_mem _))

#print axioms overCoordinates_comp
#print axioms spectrumMap_comp
#print axioms open_square
#print axioms ambient_square

end
end FrobBridge
