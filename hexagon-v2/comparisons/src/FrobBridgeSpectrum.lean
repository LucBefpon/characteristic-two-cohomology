import FrobBridgeIso

/-! The full affine object is the atlas on the original PrimeSpectrum
with Base.rings. Its comparison with the open indexed by all elements
is over the identity and has the original restrictions. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas Space
open CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {R : Type} [CommRing R]

theorem full_mem (x : PrimeSpectrum R) : x ∈ locus (Set.univ : Set R) := by
  intro h
  exact x.isPrime.ne_top (top_unique fun r _ => (mem_zeroLocus _ _).mp h (Set.mem_univ r))

def fullPoint (x : PrimeSpectrum R) : zariski (Set.univ : Set R) := ⟨x,full_mem x⟩

theorem full_cont : Continuous (fullPoint (R := R)) := continuous_id.subtype_mk full_mem

variable (K R E : Type) [Field K] [CommRing R] [Field E] [Algebra K R] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

theorem base_reps : Representatives (Base.rings K R E) :=
  representatives (fun _ : Unit => Base.chart K R E) (fun p => ⟨(),Base.cover K R E p⟩)

def unbundle : RingedMap (openRings K E (Set.univ : Set R)) (Base.rings K R E) where
  pt := fullPoint
  cont := full_cont
  app V := {
    toFun s := ⟨fun x => s.val ⟨fullPoint x.val,x.property⟩,by
      intro x
      obtain ⟨W,hw,i,he⟩ := sec_locally s ⟨fullPoint x.val,x.property⟩
      exact ⟨preimage full_cont W,hw,preimage_le _ i,fun y hy =>
        he ⟨fullPoint y.val,y.property⟩ hy⟩,fun x => sec_mem s ⟨fullPoint x.val,x.property⟩⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    commutes' _ := rfl }
  natural _ _ := rfl
  localOnGerms _ _ _ _ hu := hu

variable [CharP K 2]

def spectrum : Space :=
  letI := Base.localRings K R E
  atlas _ (base_reps K R E)

def baseEquiv : Operator (Base.rings K R E) 1 ≃ (spectrum K R E).FromFrob :=
  letI := Base.localRings K R E
  operatorEquiv (base_reps K R E)

def intoSpectrum (U : Set R) : source K E U ⟶ spectrum K R E :=
  letI := Base.localRings K R E
  forgetMap (base_reps K R E) (open_reps K E U) (subspaceMap (Base.rings K R E) (zariski U))

def wholeIso : source K E (Set.univ : Set R) ≅ spectrum K R E :=
  letI := Base.localRings K R E
  { hom := intoSpectrum K R E Set.univ
    inv := forgetMap (open_reps K E _) (base_reps K R E) (unbundle K R E)
    hom_inv_id := rfl
    inv_hom_id := rfl }

variable {K R} {S : Type} [CommRing S] [Algebra K S] (Q : Type)
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]
    (p : R →ₐ[K] S) (V : Set S)

def toAmbient : source K Q V ⟶ spectrum K R E :=
  overCoordinates p (V := V) (U := Set.univ) (fun _ _ => full_mem _) E Q ≫ (wholeIso K R E).hom

def spectrumMap : spectrum K S Q ⟶ spectrum K R E :=
  (wholeIso K S Q).inv ≫ toAmbient E Q p Set.univ

theorem toAmbient_pt (x : zariski V) :
    (toAmbient E Q p V).pt x = comap p.toRingHom x.val :=
  coordinateMap_pt p _ E Q x

theorem spectrumMap_pt : (spectrumMap E Q p).pt = comap p.toRingHom :=
  funext fun x => toAmbient_pt E Q p Set.univ (fullPoint x)

theorem toAmbient_app (r : R) :
    (toAmbient E Q p V).app ⊤ (baseOn (Base.regular K R E) le_rfl r) = openCoord K Q V (p r) :=
  overCoordinates_app p (fun _ _ => full_mem _) E Q r

theorem spectrumMap_app (r : R) :
    (spectrumMap E Q p).app ⊤ (baseOn (Base.regular K R E) le_rfl r) =
      baseOn (Base.regular K S Q) le_rfl (p r) :=
  congrArg ((wholeIso K S Q).inv.app ⊤) (toAmbient_app E Q p Set.univ r)

#print axioms wholeIso
#print axioms toAmbient_pt
#print axioms spectrumMap_pt
#print axioms toAmbient_app
#print axioms spectrumMap_app

end
end FrobBridge
