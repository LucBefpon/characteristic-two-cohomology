import CharTwo.Distribution
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Representations of a finite affine group scheme

Finite-dimensionality is required of the coordinate algebra only.
Every representation by a comodule corresponds to a module over the
convolution dual, and the two notions of equivariant linear map agree.
-/

namespace CharTwo.Bar.FiniteGroup
noncomputable section
open scoped TensorProduct
open AffineGroup

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Apply a functional on the coefficient algebra in the last slot. -/
def slice (u : A →ₗ[K] K) : M ⊗[K] A →ₗ[K] M :=
  (TensorProduct.rid K M).toLinearMap.comp (TensorProduct.map LinearMap.id u)

@[simp] theorem slice_simple (u : A →ₗ[K] K) (m : M) (a : A) :
    slice u (m ⊗ₜ[K] a) = u a • m := by
  rw [slice, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, LinearMap.id_apply]

theorem slice_map (u : A →ₗ[K] K) (T : M →ₗ[K] N) (t : M ⊗[K] A) :
    slice u (TensorProduct.map T LinearMap.id t) = T (slice u t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m a => simp
  | add t s ht hs => simp only [map_add, ht, hs]

theorem slice_add (u v : A →ₗ[K] K) (t : M ⊗[K] A) :
    slice (u + v) t = slice u t + slice v t := by
  induction t using TensorProduct.inductionOn with
  | tmul m a => simp [add_smul]
  | add t s ht hs => simp only [map_add, ht, hs, add_add_add_comm]

theorem slice_smul (c : K) (u : A →ₗ[K] K) (t : M ⊗[K] A) :
    slice (c • u) t = c • slice u t := by
  induction t using TensorProduct.inductionOn with
  | tmul m a => simp [mul_smul]
  | add t s ht hs => simp only [map_add, ht, hs, smul_add]

theorem slice_assoc (u v : A →ₗ[K] K) (t : M ⊗[K] (A ⊗[K] A)) :
    slice u (slice v ((TensorProduct.assoc K M A A).symm t)) = slice (pair u v) t := by
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul m t =>
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [TensorProduct.tmul_add, map_add, ht, hs]
    | tmul a b =>
      rw [TensorProduct.assoc_symm_tmul, slice_simple, map_smul, slice_simple, slice_simple,
        pair_tmul, mul_comm, mul_smul]

theorem slice_separates [Module.Finite K A] {x y : M ⊗[K] A}
    (h : ∀ u : A →ₗ[K] K, slice u x = slice u y) : x = y := by
  let b := Module.finBasis K A
  have recover (t : M ⊗[K] A) :
      ∑ i, slice (b.coord i) t ⊗ₜ[K] b i = t := by
    induction t using TensorProduct.inductionOn with
    | add a c ha hc => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ha, hc]
    | tmul m a =>
      simp only [slice_simple, Module.Basis.coord_apply, TensorProduct.smul_tmul,
        ← TensorProduct.tmul_sum, b.sum_repr]
  rw [← recover x, ← recover y]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[K] b i) (h (b.coord i))

variable (G : AffineGroup K A)

theorem slice_coproduct (u v : G.Dual) (t : M ⊗[K] A) :
    slice u.lin (slice v.lin ((TensorProduct.assoc K M A A).symm
      (TensorProduct.map LinearMap.id G.Δ.toLinearMap t))) = slice (u * v).lin t := by
  rw [slice_assoc]
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul m a =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, slice_simple, slice_simple, Dual.mul_apply]
    rfl

/-- A rational left representation in right-comodule form. -/
structure Comodule (G : AffineGroup K A) (M : Type) [AddCommGroup M] [Module K M] where
  coact : M →ₗ[K] M ⊗[K] A
  counit : ∀ m, slice G.ε.toLinearMap (coact m) = m
  coassoc : ∀ m, TensorProduct.map coact LinearMap.id (coact m) =
    (TensorProduct.assoc K M A A).symm (TensorProduct.map LinearMap.id G.Δ.toLinearMap (coact m))

namespace Comodule
variable {G}

@[ext] theorem ext {X Y : Comodule G M} (h : ∀ m, X.coact m = Y.coact m) : X = Y := by
  cases X
  cases Y
  congr
  exact LinearMap.ext h

/-- The action of the convolution dual of the coordinate algebra. -/
def action (X : Comodule G M) : G.Dual →ₐ[K] Module.End K M where
  toFun u := (slice u.lin).comp X.coact
  map_one' := LinearMap.ext (fun m => X.counit m)
  map_mul' u v := by
    apply LinearMap.ext
    intro m
    change slice (u * v).lin (X.coact m) = slice u.lin (X.coact (slice v.lin (X.coact m)))
    rw [← slice_map v.lin X.coact, X.coassoc, slice_coproduct]
  map_zero' := by
    apply LinearMap.ext
    intro m
    change slice (0 : G.Dual).lin (X.coact m) = 0
    generalize X.coact m = t
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs, zero_add]
    | tmul m a => simp
  map_add' u v := LinearMap.ext fun m => slice_add u.lin v.lin (X.coact m)
  commutes' c := by
    apply LinearMap.ext
    intro m
    have he : (algebraMap K G.Dual c).lin = c • G.ε.toLinearMap := by
      rw [Algebra.algebraMap_eq_smul_one, Dual.lin_smul, Dual.lin_one]
    change slice (algebraMap K G.Dual c).lin (X.coact m) = c • m
    rw [he, slice_smul, X.counit]

@[simp] theorem action_apply (X : Comodule G M) (u : G.Dual) (m : M) :
    X.action u m = slice u.lin (X.coact m) := rfl

/-- Equivariant maps of representations, expressed in coordinates. -/
def Intertwines (X : Comodule G M) (Y : Comodule G N) (T : M →ₗ[K] N) : Prop :=
  ∀ m, Y.coact (T m) = TensorProduct.map T LinearMap.id (X.coact m)

theorem intertwines_iff [Module.Finite K A] (X : Comodule G M) (Y : Comodule G N)
    (T : M →ₗ[K] N) :
    X.Intertwines Y T ↔ ∀ (u : G.Dual) m, Y.action u (T m) = T (X.action u m) := by
  constructor
  · intro h u m
    rw [action_apply, action_apply, h, slice_map]
  · intro h m
    apply slice_separates
    intro u
    rw [slice_map]
    exact h (Dual.ofLin G u) m

end Comodule
end
end CharTwo.Bar.FiniteGroup
