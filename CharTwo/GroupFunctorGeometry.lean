import CharTwo.GroupFunctorHom
import CharTwo.Reductive

/-!
# Intrinsic geometric tests on a group functor

The regular functions are natural functions to the affine line, with
scalar coefficients over an extension field. The group law, the lifting
property and the geometric topology can all be specified without choosing
a coordinate algebra.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A B C L R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [Field L] [Algebra K L]

namespace GroupFunctor
variable {F H J : GroupFunctor K}


structure FunctionToLine (F : GroupFunctor K) where
  app : ∀ (R : Type) [CommRing R] [Algebra K R], F.obj R → R
  natural : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (p : R →ₐ[K] S) (x : F.obj R), app S (F.map p x) = p (app R x)

variable (F)

def Regular (f : F.obj L → L) : Prop :=
  ∃ (n : ℕ) (a : Fin n → F.FunctionToLine) (c : Fin n → L),
    ∀ x, f x = ∑ i, c i * (a i).app L x

def Closed (Z : Set (F.obj L)) : Prop :=
  ∀ x ∉ Z, ∃ f : F.obj L → L, F.Regular f ∧ f x ≠ 0 ∧ ∀ y ∈ Z, f y = 0

def Connected (Z : Set (F.obj L)) : Prop :=
  Z.Nonempty ∧ ∀ U V : Set (F.obj L), F.Closed U → F.Closed V →
    Z ⊆ U ∪ V → (Z ∩ U ∩ V) = ∅ → Z ⊆ U ∨ Z ⊆ V

def Smooth : Prop :=
  ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (p : R →ₐ[K] S),
    Function.Surjective p → (∀ x y : R, p x = 0 → p y = 0 → x * y = 0) →
      Function.Surjective (F.map p)

structure Reductive : Prop where
  smooth : F.Smooth
  connected : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
    F.Connected (Set.univ : Set (F.obj L))
  radical : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (U : Subgroup (F.obj L)),
    U.Normal → F.Closed (U : Set (F.obj L)) → F.Connected (U : Set (F.obj L)) →
      (∀ u ∈ U, ∃ n : ℕ, u ^ (2 ^ n : ℕ) = 1) → U = ⊥

variable {F}

namespace Coordinates
variable (P : F.Coordinates A)

def function (a : A) : F.FunctionToLine where
  app R _ _ x := ((P.points R).symm x).eval a
  natural p x := congrArg (fun y => y.eval a) (P.natural_inverse p x).symm

def value (f : F.FunctionToLine) : A := f.app A (P.points A P.groupScheme.generic)

theorem function_apply (a : A) (x : P.groupScheme.Point R) :
    (P.function a).app R (P.points R x) = x.eval a :=
  congrArg (fun y : P.groupScheme.Point R => y.eval a) ((P.points R).symm_apply_apply x)

theorem value_apply (f : F.FunctionToLine) (x : P.groupScheme.Point R) :
    f.app R (P.points R x) = x.eval (P.value f) := by
  simpa only [value,←P.points_natural,extend_generic] using
    f.natural x.eval (P.points A P.groupScheme.generic)

def regularEquiv : A ≃ F.FunctionToLine where
  toFun := P.function
  invFun := P.value
  left_inv a := P.function_apply a P.groupScheme.generic
  right_inv f := by
    have h : (P.function (P.value f)).app = f.app := by
      funext R _ _ x
      obtain ⟨y,rfl⟩ := (P.points R).surjective x
      rw [P.function_apply,P.value_apply]
    generalize P.function (P.value f) = g at *
    cases g
    cases f
    cases h
    rfl

theorem regular_iff (f : F.obj L → L) :
    F.Regular f ↔ P.groupScheme.Regular (fun x => f (P.points L x)) := by
  constructor
  · rintro ⟨n,a,c,h⟩
    exact ⟨n,P.value ∘ a,c,fun x => (h _).trans (Finset.sum_congr rfl fun i _ =>
      congrArg (c i * ·) (P.value_apply _ x))⟩
  rintro ⟨n,a,c,h⟩
  refine ⟨n,P.function ∘ a,c,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := (P.points L).surjective x
  exact (h y).trans (Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (P.function_apply _ y).symm)

theorem closed_iff (Z : Set (F.obj L)) :
    F.Closed Z ↔ P.groupScheme.Closed (P.points L ⁻¹' Z) := by
  constructor
  · intro h x hx
    obtain ⟨f,hf,hx',hz⟩ := h (P.points L x) hx
    exact ⟨_,(P.regular_iff _).mp hf,hx',fun y hy => hz _ hy⟩
  intro h x hx
  obtain ⟨a,rfl⟩ := (P.points L).surjective x
  obtain ⟨f,hf,ha,hz⟩ := h a hx
  refine ⟨fun x => f ((P.points L).symm x),(P.regular_iff _).mpr ?_,?_,?_⟩
  · simpa only [MulEquiv.symm_apply_apply]
  · simpa only [MulEquiv.symm_apply_apply] using ha
  intro y hy
  apply hz
  rwa [Set.mem_preimage,MulEquiv.apply_symm_apply]

theorem smooth_iff : F.Smooth ↔ P.groupScheme.Smooth := by
  constructor
  · intro h R S _ _ _ _ p hp hz y
    obtain ⟨x,hx⟩ := h p hp hz (P.chart S y)
    refine ⟨(P.chart R).symm x,(P.chart S).injective ?_⟩
    rw [P.natural,Equiv.apply_symm_apply,hx]
  intro h R S _ _ _ _ p hp hz y
  obtain ⟨x,hx⟩ := h p hp hz ((P.chart S).symm y)
  exact ⟨P.chart R x,by rw [←P.natural,hx,Equiv.apply_symm_apply]⟩

end Coordinates
end GroupFunctor
end
end CharTwo

