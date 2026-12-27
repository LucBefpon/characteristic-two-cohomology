import PhaseTwo.ManuscriptLateSpinClosure

/-! # Corollary 12.5, testing divisibility in a normal overring -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

section
variable {D E : Type} [CommRing D] [CommRing E] [IsDomain D] [IsDomain E]
    (i : D →+* E) (hi : Function.Injective i)
include hi

theorem normal_of_relative [IsIntegrallyClosed E]
    (h : ∀ x : E, i.IsIntegralElem x → ∀ a b : D, b ≠ 0 → i a = i b * x → ∃ c, i c = x) :
    IsIntegrallyClosed D := by
  let := i.toAlgebra
  let F := FractionRing E
  let U := FractionRing D
  have he : Function.Injective (algebraMap D F) := by
    rw [IsScalarTower.algebraMap_eq D E F]
    exact (IsFractionRing.injective E F).comp hi
  let j : U →ₐ[D] F := IsFractionRing.liftAlgHom
    (show Function.Injective (Algebra.ofId D F) from he)
  apply (isIntegrallyClosed_iff U).mpr
  intro x hx
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((hx.map j).tower_top (A := E))
  have hiy : i.IsIntegralElem y := by
    apply RingHom.IsIntegralElem.of_map (IsFractionRing.injective E F)
    rw [hy]
    exact hx.map j
  obtain ⟨a,b,hb,ha⟩ := IsFractionRing.div_surjective D x
  have hb' : algebraMap D U b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D U)).mpr (nonZeroDivisors.ne_zero hb)
  have hh := congrArg j ((div_eq_iff hb').mp ha)
  rw [map_mul,← hy,j.commutes,j.commutes,IsScalarTower.algebraMap_apply D E F,
    IsScalarTower.algebraMap_apply D E F,mul_comm,← map_mul] at hh
  obtain ⟨c,hc⟩ := h y hiy a b (nonZeroDivisors.ne_zero hb) (IsFractionRing.injective E F hh)
  refine ⟨c,j.injective ?_⟩
  change j (algebraMap D U c) = j x
  rw [j.commutes,IsScalarTower.algebraMap_apply D E F,← hy]
  exact congrArg _ hc

theorem relative [IsIntegrallyClosed D] {x : E} (hx : i.IsIntegralElem x)
    {a b : D} (hb : b ≠ 0) (he : i a = i b * x) : ∃ c, i c = x := by
  let := i.toAlgebra
  let F := FractionRing E
  let U := FractionRing D
  have hv : Function.Injective (algebraMap D F) := by
    rw [IsScalarTower.algebraMap_eq D E F]
    exact (IsFractionRing.injective E F).comp hi
  let j : U →ₐ[D] F := IsFractionRing.liftAlgHom
    (show Function.Injective (Algebra.ofId D F) from hv)
  let z := algebraMap D U a / algebraMap D U b
  have hz : j z = algebraMap E F x := by
    rw [show z = _ from rfl,map_div₀,j.commutes,j.commutes,
      div_eq_iff ((map_ne_zero_iff _ hv).mpr hb),IsScalarTower.algebraMap_apply D E F,
      IsScalarTower.algebraMap_apply D E F,mul_comm,← map_mul]
    exact congrArg _ he
  have hi' : IsIntegral D (j z) := by
    rw [hz]
    exact hx.map (algebraMap E F)
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff j j.injective).mp hi')
  refine ⟨c,IsFractionRing.injective E F ?_⟩
  change algebraMap E F (algebraMap D E c) = _
  rw [← IsScalarTower.algebraMap_apply D E F,← j.commutes,hc,hz]

end

end
end PhaseTwo.ManuscriptLate.Mixed
