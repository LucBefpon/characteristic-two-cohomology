import JointEightArrow

/-! Compare the action on the rational open with the actual localized
pullback of X.act. Coordinates also determine the marked map before a
target or a projective presentation is specified. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptEmbedding (translate_base)
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 145000

variable {K R A : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction R}
    {U : Set R} (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q]
    [IsFractionRing R Q]
    (w : (Base.action X Q).Invariant ⊤ (zariski U : Set (PrimeSpectrum R)))

omit [CharP K 2] in
theorem move_eq (v : G.Point K) :
    move ((Base.action X Q).onOpen w) v =
      openRinged Q Q (openMap (U := U) (V := U) (X.act v)
        (fun x => w v (Subgroup.mem_top _) x.property)) := by
  have h : Gives (move ((Base.action X Q).onOpen w) v)
      ((IsScalarTower.toAlgHom K R Q).comp (X.act v)) :=
    fun _ r => translate_base (X := X) (E := Q) v r
  exact h.unique (openMap_gives Q Q (X.act v) _)

def translatedOpen (v : G.Point K) :
    absoluteSpace (openSpec K (zariski U)) ≅ absoluteSpace (openSpec K (zariski U)) :=
  letI := Base.localRings K R Q
  (sourceIso K Q U).symm ≪≫
    translation ((Base.action X Q).onOpen w) (open_reps K Q U) v ≪≫ sourceIso K Q U

theorem open_translation (v : G.Point K) :
    (translatedOpen Q w v).hom = arrow (openMap (U := U) (V := U) (X.act v)
      (fun x => w v (Subgroup.mem_top _) x.property)) := by
  let := Base.localRings K R Q
  let f := openMap (U := U) (V := U) (X.act v) (fun x => w v (Subgroup.mem_top _) x.property)
  let r := open_reps K Q U
  change (sourceIso K Q U).inv ≫ forgetMap r r (move ((Base.action X Q).onOpen w) v) ≫
    (sourceIso K Q U).hom = arrow f
  rw [move_eq]
  refine hom_ext rfl ?_
  apply heq_of_eq
  funext W
  apply RingHom.ext
  intro s
  exact (congrArg (openCompare K Q (preimage f.cont W)).symm
    (openRinged_app Q Q f W s)).trans (AlgEquiv.symm_apply_apply _ _)

variable [Algebra.FiniteType K A] {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {j : R →ₐ[K] A} {C : R →+ R} {H : Further X} (m : SourceAndTargets red d X j C H)

theorem marked_coords (r : R) :
    sectionsOf (marked m) ⊤ (openSection K ⊤ r) = openSection K ⊤ (C r) := by
  let := m.choose
  let E := FractionRing R
  have a := (along_iff _ _ _).mp (marked_along E m) ⊤ (openSection K ⊤ r)
  apply (openCompare K E (U := charts j) ⊤).injective
  refine a.trans ?_
  change (onSource m E).app ⊤ (openCompare K E (U := charts j) ⊤ (openSection K ⊤ r)) =
    openCompare K E (U := charts j) ⊤ (openSection K ⊤ (C r))
  rw [compare_coord,onSource_coords,compare_coord]

#print axioms move_eq
#print axioms open_translation
#print axioms marked_coords
end JointEight
end
