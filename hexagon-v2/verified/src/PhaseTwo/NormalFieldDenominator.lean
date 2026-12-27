import PhaseTwo.NormalFieldCriterion

/-! # Ground denominators and the canonical map between normalizations -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable [IsDomain B] [IsDomain U]

def normMap : Norm B →+* Norm U :=
  ((Degree.fieldMap f hb.injective).comp (integralClosure B (FractionRing B)).val.toRingHom).codRestrict
    _ (fun z => IsIntegral.map_of_comp_eq f (Degree.fieldMap f hb.injective)
      (RingHom.ext fun b => (Degree.fieldMap_apply _ hb.injective b).symm) z.property)

theorem normMap_apply (b : B) :
    normMap hb (toNorm K B b) = toNorm L U (f b) :=
  Subtype.ext (Degree.fieldMap_apply _ hb.injective b)

theorem normMap_scalar (t : K) :
    normMap hb (algebraMap K (Norm B) t) =
      algebraMap L (Norm U) (algebraMap K L t) := by
  rw [← (toNorm K B).commutes,normMap_apply,hb.scalar,(toNorm L U).commutes]

variable [Algebra.IsIntegral K L]

omit [IsDomain B] [IsDomain U] in
include hb in
theorem integral_extension : letI := f.toAlgebra; Algebra.IsIntegral B U := by
  let := f.toAlgebra
  constructor
  intro u
  obtain ⟨s,hs⟩ := hb.expand u
  rw [← hs]
  refine IsIntegral.sum _ fun t _ => ?_
  rw [Algebra.smul_def]
  exact IsIntegral.mul
    (IsIntegral.map_of_comp_eq (algebraMap K B) (algebraMap L U)
      (RingHom.ext hb.scalar) (Algebra.IsIntegral.isIntegral (Scalar.basis K L t)))
    (isIntegral_algebraMap (R := B) (x := _))

include hb in
theorem denominator {u : U} (hu : u ≠ 0) :
    ∃ (b : B) (w : U), b ≠ 0 ∧ u * w = f b := by
  let := f.toAlgebra
  let := integral_extension hb
  obtain ⟨w,_,b,hb',he⟩ := (Algebra.IsIntegral.isIntegral (R := B) u).isAlgebraic
    |>.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_iff_ne_zero.mpr hu)
  exact ⟨b,w,hb',he⟩

theorem integral_reflected (z : FractionRing B)
    (h : IsIntegral U (Degree.fieldMap f hb.injective z)) : IsIntegral B z := by
  let := f.toAlgebra
  let := integral_extension hb
  let := (algebraMap U (FractionRing U)).comp f |>.toAlgebra
  let := IsScalarTower.of_algebraMap_eq (R := B) (S := U) (A := FractionRing U) fun _ => rfl
  let j : FractionRing B →ₐ[B] FractionRing U := {
    Degree.fieldMap f hb.injective with
    commutes' := Degree.fieldMap_apply _ hb.injective }
  exact (isIntegral_algHom_iff j j.injective).mp (isIntegral_trans _ h)

end PhaseTwo.NormalField
