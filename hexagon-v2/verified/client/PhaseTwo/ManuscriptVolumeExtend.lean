import PhaseTwo.ManuscriptVolumeClear

/-!
# Base change of a relative functional to the fraction field
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [IsDomain B] [IsDomain R] [Algebra R E] [IsFractionRing R E]
    [Algebra B K] [IsFractionRing B K] [Algebra B E] [IsScalarTower B R E]
    [IsScalarTower B K E]

theorem extend_dual (hs : Squares B R) (f : R →ₗ[B] B) :
    ∃ F : E →ₗ[K] E, (∀ a : R, F (algebraMap R E a) = algebraMap B E (f a)) ∧
      ∀ z, F z ∈ Set.range (algebraMap K E) := by
  choose a b hn he using (hs.present (E := E))
  let i := algebraMap R E
  let j := algebraMap B E
  have hj (r : B) (hr : r ≠ 0) : j r ≠ 0 := by
    unfold j
    rw [IsScalarTower.algebraMap_apply B K E]
    exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hr)
  have sm (r : B) (x : R) : i (r • x) = j r * i x := by
    rw [Algebra.smul_def,map_mul,IsScalarTower.algebraMap_apply B R E]
  let u (z : E) := j (f (a z)) / j (b z)
  have hv (z : E) (r : R) (t : B) (h : j t * z = i r) :
      j t * u z = j (f r) := by
    have hh : t • a z = b z • r := by
      apply IsFractionRing.injective R E
      change i _ = i _
      rw [sm,sm,← h]
      change j t * algebraMap R E (a z) = _
      rw [←he,mul_left_comm]
    have h' := congrArg f hh
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h'
    unfold u
    rw [←mul_div_assoc,div_eq_iff (hj _ (hn z)),←map_mul,h',map_mul,mul_comm]
  have add (z w : E) : u (z+w) = u z + u w := by
    apply mul_left_cancel₀ (hj _ (mul_ne_zero (hn z) (hn w)))
    have h : j (b z*b w) * (z+w) = i (b w • a z + b z • a w) := by
      rw [map_add,sm,sm,map_mul,mul_add]
      have hz : j (b z) * z = i (a z) := he z
      have hw : j (b w) * w = i (a w) := he w
      rw [←hz,←hw]
      ring
    rw [hv _ _ _ h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      map_mul,mul_add,mul_comm (j (b z)) (j (b w)),mul_assoc,hv z _ _ (he z),
      mul_comm (j (b w)) (j (b z)),mul_assoc,hv w _ _ (he w)]
  let δ : E →+ E := { toFun := u, map_zero' := by
                        have hh := add 0 0
                        rw [zero_add] at hh
                        exact add_eq_left.mp hh.symm
                      map_add' := add }
  have lin (r : B) (z : E) : δ (j r * z) = j r * δ z := by
    apply mul_left_cancel₀ (hj _ (hn z))
    have h : j (b z) * (j r * z) = i (r • a z) := by
      rw [sm,mul_left_comm];exact congrArg (j r * ·) (he z)
    change j _ * u _ = j _ * (j _ * u _)
    rw [hv _ _ _ h,map_smul,smul_eq_mul,map_mul,mul_left_comm (j (b z)),hv z _ _ (he z)]
  obtain ⟨F,hF⟩ := extend_linear (K := K) δ lin
  refine ⟨F,fun x => ?_,fun z => ?_⟩
  · rw [hF]
    change u (i x) = j (f x)
    simpa only [map_one,one_mul] using hv (i x) x 1 (by rw [map_one,one_mul])
  refine ⟨algebraMap B K (f (a z)) / algebraMap B K (b z),?_⟩
  rw [map_div₀,hF,← IsScalarTower.algebraMap_apply B K E,← IsScalarTower.algebraMap_apply B K E]
  rfl

end
end PhaseTwo.ManuscriptVolume
