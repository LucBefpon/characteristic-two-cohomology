import CharTwo.SymbolPGLFibers

/-!
# Lifting quotient points after a faithfully flat, finitely presented extension

Base change of the dual frame gives the actual cover over each input algebra.
This gives local existence in addition to the fiber-product calculation.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct

/-- The monomorphism test for faithful flatness. -/
def FaithfulTensor (R U : Type) [CommRing R] [CommRing U] [Algebra R U] : Prop :=
  ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N), Function.Injective (f.lTensor U) ↔ Function.Injective f

namespace Frame
variable {T U : Type} [CommRing T] [CommRing U] [Algebra T U]
    (R : Type) [CommRing R] [Algebra T R]
    {ι : Type} [Fintype ι] (v : ι → U) (d : ι → U →ₗ[T] T)
    (h : ∀ z, ∑ i, d i z • v i = z)

def baseCoeff (p : U →ₗ[T] T) : R ⊗[T] U →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid T R R).toLinearMap.comp (p.baseChange R)

theorem baseCoeff_tmul (p : U →ₗ[T] T) (r : R) (a : U) :
    baseCoeff R p (r ⊗ₜ[T] a) = p a • r := by
  rw [baseCoeff,LinearMap.comp_apply,LinearMap.baseChange_tmul,LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.rid_tmul]

include h in
theorem baseFrame (z : R ⊗[T] U) :
    ∑ i, baseCoeff R (d i) z • ((1:R) ⊗ₜ[T] v i) = z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add,add_smul,Finset.sum_add_distrib,hz,hw]
  | tmul r a =>
    simp only [baseCoeff_tmul,TensorProduct.smul_tmul',smul_eq_mul,mul_one,
      TensorProduct.smul_tmul,←TensorProduct.tmul_sum,h]

include h in
theorem baseFaithful {p : U →ₗ[T] T} (hp : p 1 = 1) : FaithfulTensor R (R ⊗[T] U) := by
  intro M N _ _ _ _ f
  have h1 : baseCoeff R p ((1:R) ⊗ₜ[T] 1) = 1 := by rw [baseCoeff_tmul,hp,one_smul]
  exact faithful (fun i => (1:R) ⊗ₜ[T] v i) (fun i => baseCoeff R (d i))
    (baseFrame R v d h) h1 f

end Frame

variable {K T U R : Type} [Field K] [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    [CommRing R] [Algebra K R]

theorem extension [Algebra T U] [IsScalarTower K T U] [Algebra.FinitePresentation T U]
    {ι : Type} [Fintype ι] (v : ι → U) (d : ι → U →ₗ[T] T)
    (h : ∀ z, ∑ i, d i z • v i = z) {p : U →ₗ[T] T} (hp : p 1 = 1) (f : T →ₐ[K] R) :
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra K W) (_ : Algebra R W)
      (_ : IsScalarTower K R W) (_ : Algebra.FinitePresentation R W),
      FaithfulTensor R W ∧ ∃ g : U →ₐ[K] W,
        g.comp (IsScalarTower.toAlgHom K T U) = (IsScalarTower.toAlgHom K R W).comp f := by
  let : Algebra T R := f.toRingHom.toAlgebra
  let : IsScalarTower K T R := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let W := R ⊗[T] U
  let g : U →ₐ[K] W := (includeRight (R := T) (A := R) (B := U)).restrictScalars K
  refine ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,
    Algebra.FinitePresentation.baseChange R,Frame.baseFaithful R v d h hp,g,?_⟩
  apply AlgHom.ext
  intro t
  change (1:R) ⊗ₜ[T] algebraMap T U t = algebraMap R (R ⊗[T] U) (algebraMap T R t)
  rw [←algebraMap_apply',IsScalarTower.algebraMap_apply T R (R ⊗[T] U)]

variable (K) [CharP K 2]

/-- Every quotient point admits a determinant-one representative fppf locally. -/
theorem local_lift (z : (group K).Point R) :
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra K W) (_ : Algebra R W)
      (_ : IsScalarTower K R W) (_ : Algebra.FinitePresentation R W),
      FaithfulTensor R W ∧ ∃ y : (S K).Point W,
        (projection K).point y = AffineGroup.Point.extend (IsScalarTower.toAlgHom K R W) z := by
  let := presented K
  obtain ⟨W,c,b,a,t,f,h,g,hg⟩ :=
    extension (elt K) (coeff K) (dual_frame K) (project_one K) z.eval
  exact ⟨W,c,b,a,t,f,h,⟨g⟩,AffineGroup.Point.ext hg⟩

end
end CharTwo.PGL2
