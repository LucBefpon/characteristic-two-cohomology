import CharTwo.FamilyChange
import CharTwo.FamilyParameter

/-!
# The tensor product at a rational parameter

We keep the evaluation algebra local. A surjective specialization with
the stated principal kernel identifies the actual base change of
algebras, with the prescribed formula on simple tensors.
-/
namespace CharTwo.Family
noncomputable section
open scoped TensorProduct
open Polynomial Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K : Type*} [CommRing K] {R : Type*} [CommRing R] [Algebra K R]
  [Algebra (Polynomial K) R] [IsScalarTower K (Polynomial K) R]
  {S : Type*} [CommRing S] [Algebra K S]

abbrev point (c : K) : Algebra (Polynomial K) K :=
  (aeval c).toRingHom.toAlgebra

variable (c : K) (f : R →ₐ[K] S)

theorem point_scalars (h : f (algebraMap (Polynomial K) R X) = algebraMap K S c)
    (p : Polynomial K) : f (algebraMap (Polynomial K) R p) = algebraMap K S (aeval c p) := by
  have he : f.comp (IsScalarTower.toAlgHom K (Polynomial K) R) =
      (Algebra.ofId K S).comp (aeval c) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
    exact h
  exact DFunLike.congr_fun he p

def pointMap (h : f (algebraMap (Polynomial K) R X) = algebraMap K S c) :
    letI := point c
    K ⊗[Polynomial K] R →ₐ[K] S := by
  letI := point c
  letI := Algebra.compHom S (algebraMap (Polynomial K) K)
  letI : IsScalarTower (Polynomial K) K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : R →ₐ[Polynomial K] S :=
    { f.toRingHom with commutes' := point_scalars c f h }
  exact Algebra.TensorProduct.lift (Algebra.ofId K S) g (fun _ _ => Algebra.commutes _ _)

theorem pointMap_tmul (h : f (algebraMap (Polynomial K) R X) = algebraMap K S c)
    (a : K) (x : R) :
    letI := point c
    pointMap c f h (a ⊗ₜ[Polynomial K] x) = a • f x := by
  let := point c
  exact (show _ = algebraMap K S a * f x from rfl).trans (Algebra.smul_def a _).symm

theorem pointMap_one (h : f (algebraMap (Polynomial K) R X) = algebraMap K S c)
    (x : R) :
    letI := point c
    pointMap c f h (1 ⊗ₜ[Polynomial K] x) = f x :=
  (pointMap_tmul c f h 1 x).trans (one_smul K _)

theorem point_surjective :
    letI := point c
    Function.Surjective (algebraMap (Polynomial K) K) :=
  fun a => ⟨C a,aeval_C c a⟩

theorem point_relation :
    letI := point c
    (1 : K) ⊗ₜ[Polynomial K] (algebraMap (Polynomial K) R X - algebraMap K R c) = 0 := by
  let := point c
  have he : algebraMap (Polynomial K) K (X - C c) = 0 := by
    change aeval c (X - C c) = 0
    rw [map_sub,aeval_X,aeval_C]
    exact sub_self c
  have hR : algebraMap (Polynomial K) R (X - C c) =
      algebraMap (Polynomial K) R X - algebraMap K R c := by
    rw [map_sub,IsScalarTower.algebraMap_apply K (Polynomial K) R]
    rfl
  rw [← hR,← Algebra.TensorProduct.algebraMap_apply',
    IsScalarTower.algebraMap_apply (Polynomial K) K (K ⊗[Polynomial K] R),he,map_zero]

variable (h : f (algebraMap (Polynomial K) R X) = algebraMap K S c)
  (onto : Function.Surjective f)
  (ker : ∀ x, f x = 0 → algebraMap (Polynomial K) R X - algebraMap K R c ∣ x)

include onto ker in
theorem pointMap_bijective :
    letI := point c
    Function.Bijective (pointMap c f h) := by
  let := point c
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := includeRight_surjective R (point_surjective c) y
    change pointMap c f h (1 ⊗ₜ[Polynomial K] x) = 0 at hy
    rw [pointMap_one] at hy
    obtain ⟨z,rfl⟩ := ker x hy
    rw [map_mul]
    exact (congrArg (· * _) (point_relation (R := R) c)).trans (zero_mul _)
  · intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨1 ⊗ₜ[Polynomial K] x,pointMap_one c f h x⟩

def pointEquiv (onto : Function.Surjective f)
    (ker : ∀ x, f x = 0 → algebraMap (Polynomial K) R X - algebraMap K R c ∣ x) :
    letI := point c
    K ⊗[Polynomial K] R ≃ₐ[K] S :=
  AlgEquiv.ofBijective _ (pointMap_bijective c f h onto ker)

theorem pointEquiv_tmul (a : K) (x : R) :
    letI := point c
    pointEquiv c f h onto ker (a ⊗ₜ[Polynomial K] x) = a • f x :=
  pointMap_tmul c f h a x

end
end CharTwo.Family
