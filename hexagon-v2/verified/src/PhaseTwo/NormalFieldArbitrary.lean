import PhaseTwo.NormalFieldTower

/-! # Arbitrary base change from geometric square containment -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B]
    [CommRing U] [Algebra L U]
    {M V : Type} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [CommRing V] [Algebra M V] {f : B →+* U} {q : U →+* V} {r : B →+* V}
    (hb : Scalar.Extends K L f) (hu : Scalar.Extends L M q) (hv : Scalar.Extends K M r)
open Algebra.TensorProduct

variable [IsDomain B] [IsDomain U] [IsDomain V]
    {D E : Type} [Field E] [Algebra K E] [IsAlgClosed E] [Algebra.IsIntegral K E]
    [CommRing D] [Algebra E D] [IsDomain D] {p : B →+* D} (hd : Scalar.Extends K E p)
    [CharP M 2] [CharP E 2] [IsAlgClosed M]

theorem comparison_closed
    (hp : Scalar.Extends K E (normMap hd))
    (hs : Local.Squares (toNorm M V).toRingHom) :
    Scalar.Extends K M (normMap hv) := by
  let k : E →ₐ[K] M := IsAlgClosed.lift
  let := k.toRingHom.toAlgebra
  let : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun c => (k.commutes c).symm
  obtain ⟨t,ht,he⟩ := above hd hv
  let hu' := comparison_perfect ht (fun c => IsAlgClosed.exists_pow_nat_eq c (by decide))
    (fun c => IsAlgClosed.exists_pow_nat_eq c (by decide)) hs
  exact composed hp hu' (normMap_tower hd ht hv he)

include hv in
theorem comparison_arbitrary
    (hp : Scalar.Extends K E (normMap hd))
    (hs : Local.Squares (toNorm M V).toRingHom) :
    Scalar.Extends K L (normMap hb) := by
  obtain ⟨q,hq,he⟩ := above hb hv
  exact comparison_below hb hq hv he (comparison_closed hv hd hp hs)

end PhaseTwo.NormalField
