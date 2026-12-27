import TargetBridgeTests
import TargetBridgePoint

/-! At a point of the immersion the actual residue field of the target
gives a common test in the source and in any chart containing the point. -/
namespace TargetBridge.LRS.Hom.IsOpenImmersion
open TopologicalSpace PrimeSpectrum CharTwo.OrbitOpen QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K Y Z R : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : LRS K Y} {S : LRS K Z} [CommRing R] [Algebra K R] {U : Set R}

theorem liftField {i : Hom S P} (hi : i.IsOpenImmersion) (x : Z)
    {L : Type} [Field L] [Algebra K L] (v : P.stalk (i.pt x) →ₐ[K] L) (hv : IsLocalHom v) :
    ∃ f : Hom (Spec K L) S, f.pt ⊥ = x ∧ i.comp f = fieldPoint v hv := by
  let e := AlgEquiv.ofBijective (i.map x) (hi.iso x)
  let u := v.comp e.symm.toAlgHom
  have hu : IsLocalHom u := by
    constructor
    intro t h
    have h' := hv.map_nonunit (e.symm t) h
    exact (congrArg IsUnit (e.apply_symm_apply t)).mp (h'.map e)
  refine ⟨fieldPoint u hu,rfl,?_⟩
  refine Hom.ext ?_ ?_
  · rfl
  intro p V m _ s
  exact congrArg (Chart.atCoord K p) (congrArg v (e.symm_apply_apply (P.germ m s)))

theorem liftPoint {i : Hom S P} (hi : i.IsOpenImmersion) (x : Z) :
    ∃ f : Hom (Spec K (kappa P (i.pt x))) S,
      f.pt ⊥ = x ∧ i.comp f = canonicalPoint P (i.pt x) :=
  hi.liftField x (residue P (i.pt x)) (residue_local P (i.pt x))

theorem residueTest {i : Hom (openSpec K (zariski U)) P} (hi : i.IsOpenImmersion)
    (x : zariski U) :
    ∃ p : Test K U (kappa P (i.pt x)), comap p.val.toRingHom ⊥ = x.val ∧
      i.comp (asMap p) = canonicalPoint P (i.pt x) := by
  obtain ⟨f,h,e⟩ := hi.liftPoint x
  obtain ⟨p,rfl⟩ := asMap_bijective.2 f
  exact ⟨p,congrArg Subtype.val h,e⟩

#print axioms liftField
#print axioms liftPoint
#print axioms residueTest

end
end TargetBridge.LRS.Hom.IsOpenImmersion
