import CharTwo.FamilyPoint
import CharTwo.FamilyAway

/-!
# Constant family over the open set on which the parameter is a unit

The base here may be a nonflat or nonreduced algebra over the punctured
line. The map from the constant family is just extension of the map on
constant monomials.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
  (W : ℕ → Ideal R) [Filtration W]


open scoped TensorProduct
open Algebra.TensorProduct
variable (C : Type*) [CommRing C] [Algebra K C] [Algebra (Polynomial K) C]
  [IsScalarTower K (Polynomial K) C]

theorem parameter_X : algebraMap (Polynomial K) (Rees K W) Polynomial.X = t K W :=
  Polynomial.aeval_X _

def constants : C ⊗[K] R →ₐ[C] C ⊗[Polynomial K] Rees K W := by
  let u : Rees K W →ₐ[Polynomial K] C ⊗[Polynomial K] Rees K W := includeRight
  exact Algebra.TensorProduct.lift (Algebra.ofId C _)
    ((u.restrictScalars K).comp (constant K W)) (fun _ _ => Algebra.commutes _ _)

theorem constants_tmul (c : C) (x : R) :
    constants K W C (c ⊗ₜ[K] x) = c ⊗ₜ[Polynomial K] constant K W x := by
  change algebraMap C (C ⊗[Polynomial K] Rees K W) c *
    (1 ⊗ₜ[Polynomial K] constant K W x) = _
  rw [← Algebra.smul_def,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

omit [Algebra K C] [IsScalarTower K (Polynomial K) C] in
theorem parameter_tensor :
    1 ⊗ₜ[Polynomial K] t K W = algebraMap C (C ⊗[Polynomial K] Rees K W)
      (algebraMap (Polynomial K) C Polynomial.X) := by
  rw [← IsScalarTower.algebraMap_apply,Algebra.TensorProduct.algebraMap_apply',parameter_X]

theorem clear_mon (i : ℤ) (x : R) (hx : x ∈ W (-i).toNat) :
    mon K W i x hx * (t K W)^(-i).toNat = constant K W x * (t K W)^i.toNat := by
  apply Subtype.ext
  change AddMonoidAlgebra.single i x * AddMonoidAlgebra.single 1 (1 : R) ^ (-i).toNat =
    AddMonoidAlgebra.single (0 : ℤ) x * AddMonoidAlgebra.single 1 (1 : R) ^ i.toNat
  simp only [AddMonoidAlgebra.single_pow,one_pow,AddMonoidAlgebra.single_mul_single,
    nsmul_eq_mul,mul_one,zero_add,show i + ((-i).toNat : ℤ) = (i.toNat : ℤ) by omega]

theorem constants_surjective (h : IsUnit (algebraMap (Polynomial K) C Polynomial.X)) :
    Function.Surjective (constants K W C) := by
  have mem (a : Rees K W) : 1 ⊗ₜ[Polynomial K] a ∈ (constants K W C).range := by
    induction a using CharTwo.Family.induction with
    | zero => rw [TensorProduct.tmul_zero]; exact Subalgebra.zero_mem _
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact Subalgebra.add_mem _ hx hy
    | term i x hx =>
      let u := h.unit
      let E : C →+* C ⊗[Polynomial K] Rees K W := algebraMap _ _
      let j : Rees K W →ₐ[Polynomial K] C ⊗[Polynomial K] Rees K W := includeRight
      have hj : j (t K W) = E u := parameter_tensor _ _ _
      have he := congrArg j (clear_mon K W i x hx)
      simp only [map_mul,map_pow,hj] at he
      change j _ ∈ _
      let n := (-i).toNat
      have he' : j (mon K W i x hx) = j (constant K W x) * E u ^ i.toNat * E (↑u⁻¹) ^ n := by
        rw [← he,mul_assoc,← mul_pow,← map_mul,u.mul_inv,map_one,one_pow,mul_one]
      rw [he']
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ⟨1 ⊗ₜ[K] x,constants_tmul K W C 1 x⟩
        (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ _) _))
        (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ _) _)
  intro y
  change y ∈ (constants K W C).range
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy
  | tmul c a =>
    have he := Subalgebra.smul_mem (constants K W C).range (mem a) c
    rwa [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at he

variable (h : IsUnit (algebraMap (Polynomial K) C Polynomial.X))

def unitEval (h : IsUnit (algebraMap (Polynomial K) C Polynomial.X)) :
    Rees K W →ₐ[K] C ⊗[K] R where
  __ := (LaurentPolynomial.eval₂
    (includeRight : R →ₐ[K] C ⊗[K] R).toRingHom
    (h.map (algebraMap C (C ⊗[K] R))).unit).comp (Rees K W).val.toRingHom
  commutes' c := by
    let f : R →ₐ[K] C ⊗[K] R := includeRight
    exact (LaurentPolynomial.eval₂_C f.toRingHom _ (algebraMap K R c)).trans (f.commutes c)

omit [IsScalarTower K (Polynomial K) C] in
theorem unitEval_constant (x : R) :
    unitEval K W C h (constant K W x) = 1 ⊗ₜ[K] x :=
  LaurentPolynomial.eval₂_C (includeRight : R →ₐ[K] C ⊗[K] R).toRingHom
    (h.map (algebraMap C (C ⊗[K] R))).unit x

omit [IsScalarTower K (Polynomial K) C] in
theorem unitEval_t : unitEval K W C h (t K W) =
    algebraMap C (C ⊗[K] R) (algebraMap (Polynomial K) C Polynomial.X) := by
  let u := (h.map (algebraMap C (C ⊗[K] R))).unit
  exact (LaurentPolynomial.eval₂_T (includeRight : R →ₐ[K] C ⊗[K] R).toRingHom u 1).trans
    (congrArg Units.val (zpow_one u))

def parameterEval (h : IsUnit (algebraMap (Polynomial K) C Polynomial.X)) :
    Rees K W →ₐ[Polynomial K] C ⊗[K] R where
  __ := (unitEval K W C h).toRingHom
  commutes' p := by
    have eq : (unitEval K W C h).comp (IsScalarTower.toAlgHom K (Polynomial K) (Rees K W)) =
        (IsScalarTower.toAlgHom K C (C ⊗[K] R)).comp (IsScalarTower.toAlgHom K (Polynomial K) C) := by
      apply Polynomial.algHom_ext
      change unitEval K W C h (algebraMap (Polynomial K) (Rees K W) Polynomial.X) = _
      rw [parameter_X,unitEval_t]
      rfl
    exact (DFunLike.congr_fun eq p).trans (IsScalarTower.algebraMap_apply _ C _ p).symm

def unitInverse (h : IsUnit (algebraMap (Polynomial K) C Polynomial.X)) :
    C ⊗[Polynomial K] Rees K W →ₐ[C] C ⊗[K] R :=
  Algebra.TensorProduct.lift (Algebra.ofId C _) (parameterEval K W C h)
    (fun _ _ => Algebra.commutes _ _)

theorem unitInverse_tmul (c : C) (x : Rees K W) :
    unitInverse K W C h (c ⊗ₜ[Polynomial K] x) = c • unitEval K W C h x := by
  rw [Algebra.smul_def]
  rfl

theorem unitInverse_constants :
    Function.LeftInverse (unitInverse K W C h) (constants K W C) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c a =>
    rw [constants_tmul,unitInverse_tmul,unitEval_constant,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

def punctured (h : IsUnit (algebraMap (Polynomial K) C Polynomial.X)) :
    C ⊗[K] R ≃ₐ[C] C ⊗[Polynomial K] Rees K W :=
  AlgEquiv.ofBijective _ ⟨(unitInverse_constants K W C h).injective,constants_surjective K W C h⟩

theorem punctured_tmul (c : C) (x : R) :
    punctured K W C h (c ⊗ₜ[K] x) = c ⊗ₜ[Polynomial K] constant K W x :=
  constants_tmul K W C c x

theorem punctured_symm (x : C ⊗[Polynomial K] Rees K W) :
    (punctured K W C h).symm x = unitInverse K W C h x := by
  obtain ⟨y,rfl⟩ := (punctured K W C h).surjective x
  rw [AlgEquiv.symm_apply_apply]
  exact (unitInverse_constants K W C h y).symm

end
end CharTwo.Family
