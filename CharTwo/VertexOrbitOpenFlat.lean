import CharTwo.VertexOrbitOpenBase
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Faithful flatness tested on all modules

Flatness means that tensoring preserves injections. Faithfulness is
recorded by injectivity of m ↦ 1 ⊗ m for every module. Together these
give preservation and reflection of injections under scalar extension.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open Module
open scoped TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def Flat (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N), Function.Injective f → Function.Injective (f.lTensor S)

def Pure (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M],
    Function.Injective (TensorProduct.mk R S M 1)

structure Faithful (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop where
  flat : Flat R S
  pure : Pure R S

def FaithfullyFlat (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Faithful R S

structure Fppf (f : R →+* S) : Prop where
  ff : FaithfullyFlat f
  presentation : f.FinitePresentation

variable [Algebra R S] {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem Faithful.injective_iff (h : Faithful R S) (f : M →ₗ[R] N) :
    Function.Injective (f.lTensor S) ↔ Function.Injective f := by
  refine ⟨fun hi x y he => h.pure M (hi ?_),h.flat f⟩
  rw [TensorProduct.mk_apply,TensorProduct.mk_apply,LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul,he]

def coeff (u : S →ₗ[R] R) : S ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp (u.rTensor M)

theorem coeff_tmul (u : S →ₗ[R] R) (s : S) (x : M) :
    coeff u (s ⊗ₜ[R] x) = u s • x := by
  rw [coeff,LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_coe,TensorProduct.lid_tmul]

theorem coeff_natural (u : S →ₗ[R] R) (v : M →ₗ[R] N) (x : S ⊗[R] M) :
    v (coeff u x) = coeff u (v.lTensor S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [coeff_tmul,map_smul,LinearMap.lTensor_tmul,coeff_tmul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem flat_of_free [Free R S] : Flat R S := by
  classical
  intro M N _ _ _ _ f hf x y he
  let b := Free.chooseBasis R S
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply,TensorProduct.equivFinsuppOfBasisLeft_apply]
  apply hf
  exact (coeff_natural (b.coord i) f x).trans
    ((congrArg (coeff (b.coord i)) he).trans (coeff_natural _ _ _).symm)

theorem pure_of_split (u : S →ₗ[R] R) (hu : u 1 = 1) : Pure R S := by
  intro M _ _ x y h
  have e := congrArg (coeff (M := M) u) h
  rwa [TensorProduct.mk_apply,TensorProduct.mk_apply,coeff_tmul,coeff_tmul,hu,
    one_smul,one_smul] at e

theorem split_of_basis {I : Type} (b : Basis I R S) (i : I) :
    ∃ u : S →ₗ[R] R, u 1 = 1 := by
  classical
  refine ⟨(b.coord i).comp (LinearMap.mulRight R (b i)),?_⟩
  rw [LinearMap.comp_apply,LinearMap.mulRight_apply,one_mul,Basis.coord_apply,Basis.repr_self_apply,
    ite_eq_left rfl]

theorem faithful_of_free [Nontrivial S] [Free R S] : Faithful R S := by
  let b := Free.chooseBasis R S
  have hn : Nonempty (Free.ChooseBasisIndex R S) := by
    by_contra! hi
    exact one_ne_zero (b.repr.injective (Subsingleton.elim _ _))
  obtain ⟨i⟩ := hn
  obtain ⟨u,hu⟩ := split_of_basis b i
  exact ⟨flat_of_free,pure_of_split u hu⟩

end
end CharTwo.OrbitOpen
