import CharTwo.VertexInjExact
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Relative coinduction over a commutative ring

Generalize the construction in CharTwo.BarCoinduced from the field
to a base ring. Coinduction preserves injectives by adjunction.
When the extension is free it also preserves exact sequences.
-/

noncomputable section
namespace CharTwo.Vertex.Injective

open Bar
set_option autoImplicit false

/-- Coinduction from an arbitrary commutative base ring. -/
def Coind (K A M : Type) [CommRing K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M] :=
  A →ₗ[K] M

namespace Coind
variable {K A M N : Type} [CommRing K] [CommRing A] [Algebra K A]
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

def post (A : Type) [CommRing A] [Algebra K A] (f : M →ₗ[K] N) : Coind K A M →ₗ[A] Coind K A N where
  toFun x := ofLin (f.comp x.lin)
  map_add' _ _ := ext (fun _ => map_add f _ _)
  map_smul' _ _ := rfl

@[simp] theorem post_apply (f : M →ₗ[K] N) (x : Coind K A M) (a : A) :
    post A f x a = f (x a) := rfl

/-- Corestriction to the identity of the algebra. -/
def atOne (K A M : Type) [CommRing K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M] :
    Coind K A M →ₗ[K] M where
  toFun x := x 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable {U : Type} [AddCommGroup U] [Module A U] [Module K U] [IsScalarTower K A U]

/-- The adjunction map from a base-linear map to an `A`-linear map. -/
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

/-- Extend the map at the unit, then use the adjunction to recover the
entire coinduced map. -/
theorem injective (A : Type) [CommRing A] [Algebra K A] (hm : IsInjectiveModule K M) :
    IsInjectiveModule A (Coind K A M) := by
  intro U W _ _ _ _ j hj f
  let : Module K U := Module.compHom U (algebraMap K A)
  let : Module K W := Module.compHom W (algebraMap K A)
  let : IsScalarTower K A U := IsScalarTower.of_compHom K A U
  let : IsScalarTower K A W := IsScalarTower.of_compHom K A W
  obtain ⟨g,hg⟩ := hm (j.restrictScalars K) hj ((atOne K A M).comp (f.restrictScalars K))
  refine ⟨adjoint g, ?_⟩
  ext x a
  change g (a • j x) = f x a
  rw [← map_smul,show g (j (a • x)) = f (a • x) 1 from LinearMap.congr_fun hg _,
    map_smul,act_apply,one_mul]

variable {ι P : Type} [AddCommGroup P] [Module K P] {i : M →ₗ[K] N} {p : N →ₗ[K] P}

theorem short (e : Module.Basis ι K A) (hs : Short i p) : Short (post A i) (post A p) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    exact ext fun a => hs.mono (congrArg (fun z : Coind K A N => z a) h)
  · apply SetLike.ext
    intro x
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    constructor
    · rintro ⟨y,rfl⟩
      exact ext fun _ => hs.zero _
    intro hx
    have hv (j : ι) : p (x (e j)) = 0 := congrArg (fun z : Coind K A P => z (e j)) hx
    choose f hf using fun j => hs.lift (hv j)
    let y := e.constr K f
    refine ⟨ofLin y,?_⟩
    change i.comp y = x.lin
    apply e.ext
    intro j
    rw [LinearMap.comp_apply,show y (e j) = f j from e.constr_basis K f j]
    exact hf _
  intro x
  choose f hf using fun j => hs.epi (x (e j))
  let y := e.constr K f
  refine ⟨ofLin y,?_⟩
  change p.comp y = x.lin
  apply e.ext
  intro j
  rw [LinearMap.comp_apply,show y (e j) = f j from e.constr_basis K f j]
  exact hf _

theorem bound (e : Module.Basis ι K A) {n : ℕ} (hm : InjDimLE K n M) :
    InjDimLE A n (Coind K A M) := by
  induction n generalizing M with
  | zero =>
    rw [InjDimLE] at hm ⊢
    exact injective A hm
  | succ n ih =>
    obtain ⟨E,N,_,_,_,_,i,p,he,hs,hn⟩ := resolve_iff.mp hm
    exact (short e hs).resolve (injective _ he) (ih hn)

end Coind
end CharTwo.Vertex.Injective
