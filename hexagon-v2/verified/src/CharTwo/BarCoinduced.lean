import CharTwo.Bar
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Injective coinduced modules

The module `Coind K A M` is the space of linear functions from the
augmented algebra `A` to a vector space `M`. Left multiplication on
this module comes from precomposition with right multiplication in
`A`. We prove the injective extension property for arbitrary modules.
-/
namespace CharTwo.Bar
noncomputable section

/-- The extension property along every injective linear map of left
modules. In this project all algebras and their modules belong to Type. -/
def IsInjectiveModule (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  ∀ {U W : Type} [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
    (j : U →ₗ[A] W), Function.Injective j → ∀ f : U →ₗ[A] M, ∃ g : W →ₗ[A] M, g.comp j = f

/-- Coinduction from the base field. -/
def Coind (K A M : Type) [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M] :=
  A →ₗ[K] M

namespace Coind
variable {K A M N : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

def lin (x : Coind K A M) : A →ₗ[K] M := x

def ofLin (f : A →ₗ[K] M) : Coind K A M := f

instance : CoeFun (Coind K A M) (fun _ => A → M) := ⟨fun x => x.lin⟩

@[simp] theorem ofLin_apply (f : A →ₗ[K] M) (u : A) : ofLin f u = f u := rfl

@[ext] theorem ext {x y : Coind K A M} (h : ∀ a, x a = y a) : x = y := LinearMap.ext h

instance : AddCommGroup (Coind K A M) := inferInstanceAs (AddCommGroup (A →ₗ[K] M))
instance : Module K (Coind K A M) := inferInstanceAs (Module K (A →ₗ[K] M))

@[simp] theorem zero_apply (a : A) : (0 : Coind K A M) a = 0 := rfl
@[simp] theorem add_apply (x y : Coind K A M) (a : A) : (x + y) a = x a + y a := rfl
@[simp] theorem sub_apply (x y : Coind K A M) (a : A) : (x - y) a = x a - y a := rfl
@[simp] theorem smul_apply (c : K) (x : Coind K A M) (a : A) : (c • x) a = c • x a := rfl

instance : Module A (Coind K A M) where
  smul a x := ofLin (x.lin.comp (LinearMap.mulRight K a))
  mul_smul a b x := by
    ext u
    exact congrArg x (mul_assoc u a b).symm
  one_smul x := by
    ext u
    exact congrArg x (mul_one u)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b x := by
    ext u
    change x.lin (u * (a + b)) = x.lin (u * a) + x.lin (u * b)
    rw [mul_add, map_add]
  zero_smul x := by
    ext u
    change x.lin (u * 0) = 0
    rw [mul_zero, map_zero]

@[simp] theorem act_apply (a : A) (x : Coind K A M) (u : A) : (a • x) u = x (u * a) := rfl

instance : SMulCommClass A K (Coind K A M) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass K A (Coind K A M) := ⟨fun _ _ _ => rfl⟩

instance : IsScalarTower K A (Coind K A M) :=
  IsScalarTower.of_algebraMap_smul fun c x => by
    ext u
    change x.lin (u * algebraMap K A c) = c • x.lin u
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul]

def post (A : Type) [Ring A] [Algebra K A] (f : M →ₗ[K] N) : Coind K A M →ₗ[A] Coind K A N where
  toFun x := ofLin (f.comp x.lin)
  map_add' _ _ := ext (fun _ => map_add f _ _)
  map_smul' _ _ := rfl

@[simp] theorem post_apply (f : M →ₗ[K] N) (x : Coind K A M) (a : A) :
    post A f x a = f (x a) := rfl

/-- Corestriction to the identity of the algebra. -/
def atOne (K A M : Type) [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M] :
    Coind K A M →ₗ[K] M where
  toFun x := x 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable {U : Type} [AddCommGroup U] [Module A U] [Module K U] [IsScalarTower K A U]

/-- The adjunction map from a field-linear map to an `A`-linear map. -/
def adjoint (f : U →ₗ[K] M) : U →ₗ[A] Coind K A M where
  toFun x := ofLin {
    toFun a := f (a • x)
    map_add' a b := by rw [add_smul, map_add]
    map_smul' c a := by rw [smul_assoc, map_smul]; rfl }
  map_add' x y := by
    ext a
    change f (a • (x + y)) = f (a • x) + f (a • y)
    rw [smul_add, map_add]
  map_smul' a x := by
    ext b
    exact congrArg f (mul_smul b a x).symm

@[simp] theorem adjoint_apply (f : U →ₗ[K] M) (u : U) (a : A) :
    adjoint f u a = f (a • u) := rfl

end

/-- Coinduced modules are injective, by linear extension over the field. -/
theorem injective (K A M : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] : IsInjectiveModule A (Coind K A M) := by
  intro U W _ _ _ _ j hj f
  let : Module K U := Module.compHom U (algebraMap K A)
  let : Module K W := Module.compHom W (algebraMap K A)
  let : IsScalarTower K A U := IsScalarTower.of_compHom K A U
  let : IsScalarTower K A W := IsScalarTower.of_compHom K A W
  obtain ⟨r, hr⟩ := (j.restrictScalars K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hj)
  let g := (atOne K A M).comp ((f.restrictScalars K).comp r)
  refine ⟨adjoint g, ?_⟩
  ext x a
  change (f (r (a • j x))) 1 = f x a
  rw [← map_smul, show r (j (a • x)) = a • x from LinearMap.congr_fun hr _, map_smul,
    act_apply, one_mul]

end Coind

/-- A direct summand of an injective module is injective. -/
theorem IsInjectiveModule.retract {A M N : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (h : IsInjectiveModule A M)
    (i : N →ₗ[A] M) (r : M →ₗ[A] N) (hr : ∀ x, r (i x) = x) : IsInjectiveModule A N := by
  intro U W _ _ _ _ j hj f
  obtain ⟨g, hg⟩ := h j hj (i.comp f)
  exact ⟨r.comp g, LinearMap.ext fun x =>
    (congrArg r (LinearMap.congr_fun hg x)).trans (hr _)⟩

end
end CharTwo.Bar
