import Char2AtlasMapEquivalence
import Char2AtlasBaseLocalization

/-! The product spectrum with its own fraction field. The comparison
uses the natural inclusion of this field into Frac(E ⊗ k[G]). -/
namespace Char2Atlas
open TopologicalSpace CharTwo CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Y A R H S S' : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {B : Subalgebra K E}

section Equiv
variable [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] [CommRing H]
    {j : S →+* H} {k : S' →+* H} {φ : E →+* H} {y : Y}

omit [TopologicalSpace Y] in
theorem Center.map (e : S ≃ₐ[K] S') (he : ∀ s, k (e s) = j s)
    (h : Center L j φ y) : Center L k φ y := by
  obtain ⟨u, hu, ha⟩ := h
  refine ⟨e.toAlgHom.comp u, ⟨fun z hz => hu.map_nonunit _ ?_⟩, fun a => (he _).trans (ha a)⟩
  have h' : IsUnit (e (u z)) := hz
  have hh := h'.map e.symm
  rwa [AlgEquiv.symm_apply_apply] at hh

omit [TopologicalSpace Y] in
theorem Center.equiv (e : S ≃ₐ[K] S') (he : ∀ s, k (e s) = j s) :
    Center L j φ y ↔ Center L k φ y :=
  ⟨Center.map e he, Center.map e.symm (fun s => by rw [← he, AlgEquiv.apply_symm_apply])⟩
end Equiv

omit [TopologicalSpace Y] in
theorem Base.center_iff {Q : Type} [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q]
    [IsFractionRing R Q] [CommRing H] (p : PrimeSpectrum R) (j : Q →+* H)
    (k : Localization.AtPrime p.asIdeal →+* H) (φ : E →+* H) (y : Y)
    (h : ∀ r, k (algebraMap R _ r) = j (algebraMap R Q r)) :
    Center (S := Localization.AtPrime p.asIdeal) L k φ y ↔
      CenterAt L (Base.rings K R Q) j φ p y := by
  obtain ⟨e, he⟩ := Base.localization K p j k h
  exact Center.equiv (j := k) (k := j.comp (Base.rings K R Q p).val.toRingHom) e he

namespace Product
variable [IsDomain (E ⊗[K] A)]
local notation "Q₀" => FractionRing (B ⊗[K] A)
local notation "H₀" => FractionRing (E ⊗[K] A)

theorem chartDomain (B : Subalgebra K E) (A : Type) [CommRing A] [Algebra K A]
    [IsDomain (E ⊗[K] A)] : IsDomain (B ⊗[K] A) :=
  Function.Injective.isDomain (chart B A) chart_inj

def intoField (B : Subalgebra K E) (A : Type) [CommRing A] [Algebra K A] [IsDomain (E ⊗[K] A)]
    [IsDomain (B ⊗[K] A)] :
    FractionRing (B ⊗[K] A) →+* FractionRing (E ⊗[K] A) :=
  IsFractionRing.lift (K := FractionRing (B ⊗[K] A)) (g := chart B A) chart_inj

theorem intoField_base [IsDomain (B ⊗[K] A)] (a : B ⊗[K] A) :
    intoField B A (algebraMap _ _ a) = chart B A a :=
  IsFractionRing.lift_algebraMap (K := Q₀) (g := chart B A) chart_inj a

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

theorem same_scalars [IsDomain (B ⊗[K] A)] : SameScalars K (intoField B A) (rational X E) := by
  intro a
  rw [IsScalarTower.algebraMap_apply K (B ⊗[K] A) Q₀, intoField_base,
    IsScalarTower.algebraMap_apply K R E, rational_base, AlgHom.commutes]
  change algebraMap _ H₀ (Algebra.TensorProduct.map B.val (AlgHom.id K A)
    (algebraMap K (B ⊗[K] A) a)) = _
  rw [AlgHom.commutes]

set_option maxHeartbeats 540000 in
omit [TopologicalSpace Y] in
theorem centers [IsDomain (B ⊗[K] A)] (p : PrimeSpectrum (B ⊗[K] A)) (y : Y) :
    Center (S := Localization.AtPrime p.asIdeal) L (localIn p) (rational X E) y ↔
      CenterAt L (Base.rings K (B ⊗[K] A) Q₀) (intoField B A) (rational X E) p y := by
  exact Base.center_iff (R := B ⊗[K] A) (Q := Q₀) (H := H₀) p (intoField B A) (localIn p)
    (rational X E) y (fun a => (localIn_base p a).trans (intoField_base a).symm)

end Product
end
end Char2Atlas
