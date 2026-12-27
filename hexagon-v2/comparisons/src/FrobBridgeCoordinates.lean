import FrobBridgeImmersion

/-! Apply the quotient full-faithfulness theorem to the actual maps
of coordinates. The comparison is on all tests and all primes. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas
open CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {U : Set R} {V : Set S} (p : R →ₐ[K] S)
    (i : Set.MapsTo (comap p.toRingHom) (locus V) (locus U))

def testMap : Morphism (represented K V) (represented K U) where
  app q := ⟨q.val.comp p,(covers_iff _ _).mpr fun x => i ((covers_iff _ _).mp q.property x)⟩
  nat _ _ := rfl

variable (E Q : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E] [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q]
    [IsFractionRing S Q]

def coordinateMap : RingedMap (openRings K E U) (openRings K Q V) :=
  (morphismEquiv K E Q V U).symm (testMap p i)

theorem coordinateMap_tests : toTests (coordinateMap p i E Q) = testMap p i :=
  (morphismEquiv K E Q V U).apply_symm_apply _

theorem coordinateMap_app (r : R) :
    (coordinateMap p i E Q).app ⊤ (openCoord K E U r) = openCoord K Q V (p r) := by
  have h := (pull_functions (coordinateMap p i E Q) (restrictGlobal K U r)).symm
  rw [coordinateMap_tests] at h
  exact h

theorem coordinateMap_pt (x : zariski V) :
    ((coordinateMap p i E Q).pt x).val = comap p.toRingHom x.val := by
  let F := coordinateMap p i E Q
  have h : Gives F ((IsScalarTower.toAlgHom K S Q).comp p) := by
    intro y r
    change (F.app ⊤ (openCoord K E U r)).val ⟨y,trivial⟩ = _
    rw [show F.app ⊤ (openCoord K E U r) = _ from coordinateMap_app p i E Q r]
    rfl
  apply PrimeSpectrum.ext
  ext r
  apply not_iff_not.mp
  exact (h.unit x r (a := Sections.coord K Q x.val (p r)) rfl).symm.trans
    (coord_unit_iff (K := K) (E := Q) x.val (p r))

variable [CharP K 2]

def between (f : RingedMap (openRings K E U) (openRings K Q V)) :
    source K Q V ⟶ source K E U :=
  letI := Base.localRings K R E
  letI := Base.localRings K S Q
  forgetMap (open_reps K E U) (open_reps K Q V) f

theorem between_comp {T D : Type} [CommRing T] [Algebra K T] [Field D] [Algebra K D]
    [Algebra T D] [IsScalarTower K T D] [IsFractionRing T D] {W : Set T}
    (f : RingedMap (openRings K E U) (openRings K Q V))
    (g : RingedMap (openRings K Q V) (openRings K D W)) :
    between Q D g ≫ between E Q f = between E D (compose f g) := rfl

def overCoordinates : source K Q V ⟶ source K E U := between E Q (coordinateMap p i E Q)

theorem overCoordinates_app (r : R) :
    (overCoordinates p i E Q).app ⊤ (openCoord K E U r) = openCoord K Q V (p r) :=
  coordinateMap_app p i E Q r

#print axioms coordinateMap_tests
#print axioms coordinateMap_app
#print axioms coordinateMap_pt
#print axioms between_comp
#print axioms overCoordinates_app

end
end FrobBridge
