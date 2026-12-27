import FrobBridgeLocalLift
import FrobBridgeCompare
import Char2AtlasReducedSplitting

/-! Factorization on the ideal is also equivalent to descent to the
actual reduced closed subspace. The descended map is unique among
all module maps, even before requiring a retraction. -/
namespace FrobBridge.Closed
open CategoryTheory TopologicalSpace Char2Atlas Char2Atlas.Reduced Space
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [CharP K 2] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)] {Z : Set Y}
    (r : Representatives L) (hz : IsClosed Z) {σ : Operator L 1}

/-- The atlas quotient construction, now on opens of Z. -/
def induced (h : Preserves σ Z) : (space r hz).FromFrob :=
  ofSections _ (fun A => Reduced.app r h (ambient hz A)) (fun _ _ => rfl)
    (fun _ => app_linear r h _)

theorem induced_sections (h : Preserves σ Z) (U : Opens Y)
    (s : Sections L Z (ambient hz (cut Z U))) :
    compare L hz U (sectionsOf (induced r hz h) (cut Z U) s) =
      Reduced.app r h U (compare L hz U s) := rfl

theorem induced_along (h : Preserves σ Z) :
    Along (embed r hz) (induced r hz h) (operatorEquiv r σ) := by
  apply (along_iff _ _ _).mpr
  change ∀ U (s : Sec L U), quotient L hz U (σ.app U s) =
    sectionsOf (induced r hz h) (cut Z U) (quotient L hz U s)
  intro U s
  apply (compare L hz U).injective
  change compare L hz U (quotient L hz U (σ.app U s)) =
    Reduced.app r h U (compare L hz U (quotient L hz U s))
  rw [compare_quotient, compare_quotient]
  exact Reduced.ext fun x => (value_eq r h x.property s).symm

theorem descends_iff :
    Preserves σ Z ↔ ∃! τ : (space r hz).FromFrob, Along (embed r hz) τ (operatorEquiv r σ) := by
  constructor
  · intro h
    exact ⟨induced r hz h,induced_along r hz h,fun _ e =>
      Along.unique (lifts r hz) e (induced_along r hz h)⟩
  · rintro ⟨τ,hτ,_⟩ U s hs
    rw [←kernel r hz, RingHom.mem_ker] at hs ⊢
    have he : quotient L hz U (σ.app U s) =
        sectionsOf τ (cut Z U) (quotient L hz U s) := (along_iff _ _ _).mp hτ U s
    rw [he,hs]
    exact map_zero (show Sections L Z (ambient hz (cut Z U)) →+
      Sections L Z (ambient hz (cut Z U)) from sectionsOf τ (cut Z U))

theorem induced_retract (h : Preserves σ Z) (hn : σ.Normalized) :
    unit (space r hz).absolute ≫ induced r hz h = 𝟙 (space r hz).structureModule :=
  (retract_iff_one _).mpr fun A => (Reduced.descend r h hn).one (ambient hz A)

/-- A comparison for an independently given atlas splitting on the reduced sheaf. -/
def fromReduced (τ : Reduced.Splitting L Z) : (space r hz).FromFrob :=
  ofSections _ (fun A => τ.app (ambient hz A))
    (fun i s => τ.natural (ambient_mono hz i) s) (fun _ => τ.linear _)

theorem along_iff_induced (τ : Reduced.Splitting L Z) :
    Along (embed r hz) (fromReduced r hz τ) (operatorEquiv r σ) ↔ τ.Induced σ := by
  rw [along_iff]
  have eq (U : Opens Y) (s : Sec L U) :
      quotient L hz U (σ.app U s) = τ.app _ (quotient L hz U s) ↔
        τ.app U (reduce L Z U s) = reduce L Z U (σ.app U s) := by
    rw [←(compare L hz U).injective.eq_iff (a := quotient L hz U (σ.app U s)),
      compare_quotient]
    have he : compare L hz U (τ.app _ (quotient L hz U s)) =
        τ.app U (compare L hz U (quotient L hz U s)) :=
      τ.natural (subset_ambient hz U) _
    rw [he,compare_quotient,eq_comm]
  exact ⟨fun h U s => (eq U s).mp (h U s),fun h U s => (eq U s).mpr (h U s)⟩

#print axioms induced_sections
#print axioms induced_along
#print axioms descends_iff
#print axioms induced_retract
#print axioms along_iff_induced

end
end FrobBridge.Closed
