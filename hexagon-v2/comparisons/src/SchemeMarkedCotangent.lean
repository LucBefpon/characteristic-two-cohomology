import PhaseTwo.ConeLinear
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# The linear part of a marked affine cone

The identifications use the class of a function, with no choice of basis.
They apply to arbitrary rational marks, including nonreduced affine algebras.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.Symbol CharTwo.AffineGroup.OrbitRank PhaseTwo.Multiplicity
set_option autoImplicit false

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

section FirstPiece
variable (K) (I : Ideal R)

/-- Send a function in I to its homogeneous term of degree one. -/
def firstTerm : I →ₗ[K] piece K I 1 :=
  (initialLinear (W := adic I) (I.subtype.restrictScalars K) 1
    (fun a => by rw [adic, pow_one]; exact a.property)).codRestrict _
    (fun a => mem_piece.mpr ⟨a.val, by rw [adic, pow_one]; exact a.property, rfl⟩)

theorem firstTerm_zero (a : I) : firstTerm K I a = 0 ↔ (a : R) ∈ I ^ 2 := by
  rw [Subtype.ext_iff]
  exact term_eq_zero_iff (adic I) (n := 1) (a := a.val) (by rw [adic, pow_one]; exact a.property)

/-- Mathlib's I/I² maps by initial forms to the release's first piece. -/
def firstMap : I.Cotangent →ₗ[K] piece K I 1 :=
  Ideal.Cotangent.lift (firstTerm K I) fun a b =>
    (firstTerm_zero K I _).mpr (by rw [sq]; exact Ideal.mul_mem_mul a.property b.property)

theorem firstMap_bijective : Function.Bijective (firstMap K I) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨a, rfl⟩ := I.toCotangent_surjective z
    exact (I.toCotangent_eq_zero a).mpr ((firstTerm_zero K I a).mp hz)
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha, rfl⟩ := mem_piece.mp hz
    have h : a ∈ I := by simpa only [adic, pow_one] using ha
    exact ⟨I.toCotangent ⟨a, h⟩, rfl⟩

def cotangentPiece : I.Cotangent ≃ₗ[K] piece K I 1 :=
  LinearEquiv.ofBijective _ (firstMap_bijective K I)

theorem cotangentPiece_class (a : I) :
    (cotangentPiece K I (I.toCotangent a)).val =
      term (adic I) 1 a.val (by rw [adic, pow_one]; exact a.property) := rfl

end FirstPiece

section Duality
variable (x : R →ₐ[K] K)

/-- Subtract the value at the mark, regarded as a constant function. -/
def center : R →ₗ[K] RingHom.ker x :=
  (LinearMap.id - (Algebra.linearMap K R).comp x.toLinearMap).codRestrict ((RingHom.ker x).restrictScalars K) (by
    intro a
    change x (a - algebraMap K R (x a)) = 0
    rw [map_sub, x.commutes, Algebra.algebraMap_self_apply, sub_self])

theorem center_val (a : R) : (center x a).val = a - algebraMap K R (x a) := rfl

theorem center_mem (a : RingHom.ker x) : center x a.val = a := by
  apply Subtype.ext
  rw [center_val, show x a.val = 0 from a.property, map_zero, sub_zero]

/-- The class of a centered function in the cotangent space. -/
def classAt : R →ₗ[K] (RingHom.ker x).Cotangent :=
  ((RingHom.ker x).toCotangent.restrictScalars K).comp (center x)

theorem classAt_mul (a b : R) :
    classAt x (a * b) = x a • classAt x b + x b • classAt x a := by
  let m := RingHom.ker x
  let π := m.toCotangent.restrictScalars K
  change π (center x (a * b)) = x a • π (center x b) + x b • π (center x a)
  rw [← map_smul π, ← map_smul π, ← map_add π]
  apply m.toCotangent_eq.mpr
  change (center x (a * b)).val - (x a • (center x b).val + x b • (center x a).val) ∈ m ^ 2
  have he : (center x (a * b)).val - (x a • (center x b).val + x b • (center x a).val) =
      (center x a).val * (center x b).val := by
    simp only [center_val, Algebra.smul_def, map_mul]
    ring
  rw [he, sq]
  exact Ideal.mul_mem_mul (center x a).property (center x b).property

def restrictTangent (v : tangentSpace x) : Module.Dual K (RingHom.ker x).Cotangent :=
  Ideal.Cotangent.lift (v.val.comp ((RingHom.ker x).subtype.restrictScalars K)) (by
    intro a b
    change v.val (a.val * b.val) = 0
    rw [v.property, show x a.val = 0 from a.property, show x b.val = 0 from b.property,
      zero_mul, zero_mul, zero_add])

theorem restrictTangent_class (v : tangentSpace x) (a : RingHom.ker x) :
    restrictTangent x v ((RingHom.ker x).toCotangent a) = v.val a.val := rfl

theorem restrictTangent_center (v : tangentSpace x) (a : R) :
    restrictTangent x v (classAt x a) = v.val a := by
  have hv : v.val 1 = 0 := by
    have h := v.property 1 1
    simp only [one_mul, map_one x] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  change v.val (center x a).val = _
  rw [center_val, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hv, smul_zero, sub_zero]

/-- Duality for the actual derivations in the release, including its inverse. -/
def affineDual : tangentSpace x ≃ₗ[K] Module.Dual K (RingHom.ker x).Cotangent where
  toFun := restrictTangent x
  invFun l := ⟨l.comp (classAt x), fun a b => by
    simp only [LinearMap.comp_apply, classAt_mul, map_add, map_smul, smul_eq_mul]⟩
  left_inv v := Subtype.ext (LinearMap.ext (restrictTangent_center x v))
  right_inv l := by
    apply LinearMap.ext
    intro z
    obtain ⟨a, rfl⟩ := (RingHom.ker x).toCotangent_surjective z
    change l ((RingHom.ker x).toCotangent (center x a.val)) = _
    rw [center_mem]
  map_add' v w := by
    apply LinearMap.ext
    intro z
    obtain ⟨a, rfl⟩ := (RingHom.ker x).toCotangent_surjective z
    rfl
  map_smul' c v := by
    apply LinearMap.ext
    intro z
    obtain ⟨a, rfl⟩ := (RingHom.ker x).toCotangent_surjective z
    rfl

theorem affineDual_class (v : tangentSpace x) (a : RingHom.ker x) :
    affineDual x v ((RingHom.ker x).toCotangent a) = v.val a.val := rfl

end Duality

end
end SchemeMarked

#print axioms SchemeMarked.cotangentPiece
#print axioms SchemeMarked.affineDual
