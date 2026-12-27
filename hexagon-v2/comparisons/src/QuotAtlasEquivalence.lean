import QuotAtlasPoints

/-! Full faithfulness for arbitrary unions of principal opens in integral
affines. The test category is the whole release category, including
algebras with nilpotents. No nonemptiness is required. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K R S E Q : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {U : Set R} {V : Set S}
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]
    {F H : RingedMap (openRings K E U) (openRings K Q V)}

def atGeneric (Q : Type) [Field Q] [Algebra K Q] [Algebra S Q]
    [IsScalarTower K S Q] [IsFractionRing S Q]
    (m : Morphism (represented K V) (represented K U)) (x : zariski V) : R →ₐ[K] Q :=
  (Base.rings K S Q x.val).val.comp (m.app (Sections.localTest K Q x)).val

theorem gives_atGeneric (x : zariski V) :
    Gives F (atGeneric Q (toTests F) x) := by
  intro y r
  exact (congrArg Subtype.val (toTests_local F y r)).symm.trans
    (local_values (Q := Q) (toTests F) y x r)

theorem toTests_injective : Function.Injective
    (toTests (K := K) (U := U) (V := V) (E := E) (Q := Q)) := by
  intro F H h
  by_cases hv : Nonempty (zariski V)
  · obtain ⟨x⟩ := hv
    have he := gives_atGeneric (F := F) x
    rw [h] at he
    exact he.unique (gives_atGeneric x)
  exact RingedMap.ext (funext fun x => (hv ⟨x⟩).elim) (fun _ _ x => (hv ⟨x⟩).elim)

theorem toTests_surjective : Function.Surjective
    (toTests (K := K) (U := U) (V := V) (E := E) (Q := Q)) := by
  intro m
  by_cases hv : Nonempty (zariski V)
  · obtain ⟨x⟩ := hv
    obtain ⟨F,⟨_,h⟩,_⟩ := ringed_of_coordinates (E := E) (M := openRings K Q V)
      (inducedPoint m Q) (induced_continuous m) (atGeneric Q m x)
      (fun y => (m.app (Sections.localTest K Q y)).val)
      (fun y r => local_values (Q := Q) m y x r) (induced_unit m)
    refine ⟨F,tests_ext (Q := Q) fun y r => ?_⟩
    exact (congrArg Subtype.val (toTests_local F y r)).trans
      ((h y r).trans (local_values (Q := Q) m x y r))
  let M := openRings K Q V
  have h (W : Opens (zariski V)) : Subsingleton (Sec M W) :=
    ⟨fun _ _ => sec_ext fun x => (hv ⟨x.val⟩).elim⟩
  let F : RingedMap (openRings K E U) M := {
    pt := inducedPoint m Q
    cont := induced_continuous m
    app W := {
      toFun _ := 0
      map_zero' := rfl
      map_one' := (h _).elim _ _
      map_add' _ _ := (h _).elim _ _
      map_mul' _ _ := (h _).elim _ _
      commutes' _ := (h _).elim _ _ }
    natural := fun _ _ => (h _).elim _ _
    localOnGerms := fun _ x => (hv ⟨x⟩).elim }
  exact ⟨F,tests_ext (Q := Q) fun x => (hv ⟨x⟩).elim⟩

def morphismEquiv (K E Q : Type) [Field K] [Algebra K R] [Algebra K S] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [Field Q] [Algebra K Q]
    [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q] (V : Set S) (U : Set R) :
    RingedMap (openRings K E U) (openRings K Q V) ≃
      Morphism (represented K V) (represented K U) :=
  Equiv.ofBijective toTests ⟨toTests_injective,toTests_surjective⟩

theorem actual_point (F : RingedMap (openRings K E U) (openRings K Q V)) :
    inducedPoint (toTests F) Q = F.pt := by
  funext x
  apply Subtype.ext
  apply PrimeSpectrum.ext
  ext r
  apply not_iff_not.mp
  rw [←induced_unit,toTests_local]
  exact (gives_atGeneric (F := F) x).unit x r
    (congrArg Subtype.val (toTests_local F x r)).symm

theorem pull_functions (F : RingedMap (openRings K E U) (openRings K Q V))
    (a : global (represented K U)) :
    onQuotient Q V (onFunctions (toTests F) a) = F.app ⊤ (onQuotient E U a) := by
  apply sec_ext
  intro x
  obtain ⟨u,_,hu⟩ := F.stalk (open_reps K E U) x.val
  have he : push u (Sections.localTest K E (F.pt x.val)) =
      (toTests F).app (Sections.localTest K Q x.val) := by
    apply Subtype.ext
    apply AlgHom.ext
    intro r
    exact (hu ⊤ trivial (openCoord K E U r)).trans (toTests_local F x.val r).symm
  have hn := a.property u (Sections.localTest K E (F.pt x.val))
  rw [show (represented K U).map u _ = _ from he] at hn
  exact congrArg Subtype.val (hn.symm.trans (hu ⊤ trivial (onQuotient E U a)))

#print axioms morphismEquiv
#print axioms actual_point
#print axioms pull_functions

end
end QuotAtlas
