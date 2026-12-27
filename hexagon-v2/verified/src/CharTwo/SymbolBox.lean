import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Exterior products of finite-dimensional spaces of functions

A function is in the exterior tensor product precisely when every
slice in either variable belongs to the prescribed space. The proof
constructs the inverse tensor by a basis expansion and uses the fact
that point evaluation spans the dual of a finite-dimensional space
of functions.
-/
namespace CharTwo.Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K X Y : Type} [Field K] (U : Submodule K (X → K)) (V : Submodule K (Y → K))

def Box : Submodule K (X × Y → K) where
  carrier := {f | (∀ y, (fun x => f (x,y)) ∈ U) ∧ ∀ x, (fun y => f (x,y)) ∈ V}
  zero_mem' := ⟨fun _ => U.zero_mem,fun _ => V.zero_mem⟩
  add_mem' hf hg := ⟨fun y => U.add_mem (hf.1 y) (hg.1 y),fun x => V.add_mem (hf.2 x) (hg.2 x)⟩
  smul_mem' c _ hf := ⟨fun y => U.smul_mem c (hf.1 y),fun x => V.smul_mem c (hf.2 x)⟩

namespace Box

def atPoint (x : X) : Module.Dual K U := (LinearMap.proj x).comp U.subtype

theorem spanning [Module.Finite K U] : Submodule.span K (Set.range (atPoint U)) = ⊤ := by
  let D := Submodule.span K (Set.range (atPoint U))
  have he : D.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro f hf
    apply Subtype.ext
    funext x
    exact (Submodule.mem_dualCoannihilator f).mp hf (atPoint U x) (Submodule.subset_span ⟨x,rfl⟩)
  exact (Subspace.dualCoannihilator_dualAnnihilator_eq (W := D)).symm.trans
    ((congrArg Submodule.dualAnnihilator he).trans Submodule.dualAnnihilator_bot)

def product : U →ₗ[K] V →ₗ[K] Box U V where
  toFun f := {
    toFun g := ⟨fun z => f.val z.1 * g.val z.2,by
      refine ⟨fun y => ?_,fun x => V.smul_mem (f.val x) g.property⟩
      have h : (fun x => f.val x * g.val y) = g.val y • f.val :=
        funext fun x => mul_comm _ _
      exact h.symm ▸ U.smul_mem _ f.property⟩
    map_add' g h := Subtype.ext (funext fun _ => mul_add ..)
    map_smul' c g := Subtype.ext (funext fun _ => mul_left_comm ..) }
  map_add' f h := LinearMap.ext fun _ => Subtype.ext (funext fun _ => add_mul ..)
  map_smul' c f := LinearMap.ext fun _ => Subtype.ext (funext fun _ => mul_assoc ..)

def tensor : U ⊗[K] V →ₗ[K] Box U V := TensorProduct.lift (product U V)

theorem tensor_tmul (f : U) (g : V) (x : X) (y : Y) :
    (tensor U V (f ⊗ₜ[K] g)).val (x,y) = f.val x * g.val y := rfl

variable {U V}

def slice (f : Box U V) (y : Y) : U := ⟨fun x => f.val (x,y), f.property.1 y⟩

variable [Module.Finite K U]

theorem extract_mem (f : Box U V) (φ : Module.Dual K U) :
    (fun y => φ (slice f y)) ∈ V := by
  have h : φ ∈ Submodule.span K (Set.range (atPoint U)) := by rw [spanning]; trivial
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,rfl⟩ := h
    exact f.property.2 x
  | zero => exact V.zero_mem
  | add _ _ _ _ ha hb => exact V.add_mem ha hb
  | smul a _ _ h => exact V.smul_mem a h

def extract (φ : Module.Dual K U) : Box U V →ₗ[K] V where
  toFun f := ⟨_,extract_mem f φ⟩
  map_add' f g := Subtype.ext (funext fun y => map_add φ (slice f y) (slice g y))
  map_smul' c f := Subtype.ext (funext fun y => map_smul φ c (slice f y))

theorem extract_tensor (φ : Module.Dual K U) (f : U) (g : V) :
    extract φ (tensor U V (f ⊗ₜ[K] g)) = φ f • g := by
  apply Subtype.ext
  funext y
  have he : slice (tensor U V (f ⊗ₜ[K] g)) y = g.val y • f :=
    Subtype.ext (funext fun _ => mul_comm ..)
  change φ (slice _ y) = φ f * g.val y
  rw [he,map_smul,smul_eq_mul,mul_comm]

def unpack (f : Box U V) : U ⊗[K] V :=
  let b := Module.finBasis K U
  ∑ i, b i ⊗ₜ[K] extract (b.coord i) f

theorem tensor_unpack (f : Box U V) : tensor U V (unpack f) = f := by
  let b := Module.finBasis K U
  apply Subtype.ext
  funext z
  obtain ⟨x,y⟩ := z
  change (tensor U V (∑ i, b i ⊗ₜ[K] extract (b.coord i) f)).val (x,y) = _
  rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
  have he := congrArg (fun a : U => a.val x) (b.sum_repr (slice f y))
  rw [Submodule.coe_sum, Finset.sum_apply] at he
  refine Eq.trans ?_ he
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem unpack_tensor (z : U ⊗[K] V) : unpack (tensor U V z) = z := by
  let b := Module.finBasis K U
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    unfold unpack at *
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hz, hw]
  | tmul f g =>
    change ∑ i, b i ⊗ₜ[K] extract (b.coord i) (tensor U V (f ⊗ₜ[K] g)) = _
    conv_rhs => rw [← b.sum_repr f,TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [extract_tensor, Module.Basis.coord_apply, TensorProduct.smul_tmul]

variable (U V)

def equiv : U ⊗[K] V ≃ₗ[K] Box U V :=
  LinearEquiv.ofBijective (tensor U V) ⟨Function.LeftInverse.injective unpack_tensor,
    Function.RightInverse.surjective tensor_unpack⟩

theorem injective : Function.Injective (tensor U V) := (equiv U V).injective

theorem inverse_apply (f : Box U V) : tensor U V ((equiv U V).symm f) = f :=
  (equiv U V).apply_symm_apply f

end Box
end
end CharTwo.Symbol
