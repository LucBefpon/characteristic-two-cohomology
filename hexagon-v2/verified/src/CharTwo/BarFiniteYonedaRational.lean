import CharTwo.BarFiniteYonedaNatural

/-!
# The finite category in coaction coordinates

A rational representation can carry its dual module structure along
with the coaction. This redundant field makes the comparison with
distribution-module sequences literal on the underlying vector spaces.
Every finite-dimensional comodule supplies the field canonically.
Every finite module supplies the coaction, and every intertwiner
corresponds to exactly one module map.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

structure Rep (G : AffineGroup K A) where
  V : Type
  [group : AddCommGroup V]
  [base : Module K V]
  [dim : Module.Finite K V]
  ρ : Comodule G V
  [dual : Module G.Dual V]
  acts : ∀ u x, ρ.action u x = u • x

attribute [instance] Rep.group Rep.base Rep.dim Rep.dual

namespace Rep
variable (X : Rep G)

def obj : Obj G.Dual := ⟨X.V⟩

instance tower : IsScalarTower K G.Dual X.V :=
  IsScalarTower.of_algebraMap_smul fun c x =>
    (X.acts _ _).symm.trans (by rw [X.ρ.action.commutes];rfl)

theorem finite : X.obj.Finite := Module.Finite.of_restrictScalars_finite K G.Dual X.V

/-- Any finite-dimensional rational representation can be used as given. -/
def ofComodule {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (R : Comodule G M) : Rep G where
  V := M
  ρ := R
  dual := Module.compHom M R.action.toRingHom
  acts _ _ := rfl

theorem ofComodule_coact {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (R : Comodule G M) (m : M) : (ofComodule R).ρ.coact m = R.coact m := rfl

variable (G)
variable [Module.Finite K A]

attribute [local instance] FiniteGroup.dualFinite Obj.scalars Obj.tower

def ofObj (W : Obj G.Dual) (h : W.Finite) : Rep G where
  V := W.V
  dim := (W.finite_iff (K := K)).mp h
  ρ := W.rational G
  acts := W.rational_action G

theorem ofObj_obj (W : Obj G.Dual) (h : W.Finite) : (ofObj G W h).obj = W := rfl

theorem finite_iff (W : Obj G.Dual) :
    W.Finite ↔ ∃ X : Rep G, X.obj = W := by
  refine ⟨fun h => ⟨ofObj G W h,rfl⟩,?_⟩
  rintro ⟨X,rfl⟩
  exact X.finite

/-- The actual trivial rational representation on the ground field. -/
def unit : Rep G where
  V := Ground (Dual.augmentation G)
  dim := inferInstanceAs (Module.Finite K K)
  ρ := FiniteGroup.trivial G
  acts := ofModule_action G

theorem unit_coact (x : (unit G).V) : (unit G).ρ.coact x = x ⊗ₜ[K] (1 : A) := trivial_coact G x

theorem unit_obj : (unit G).obj = unitObj (Dual.augmentation G) := rfl

end Rep

structure Arrow (X Y : Rep G) where
  val : X.V →ₗ[K] Y.V
  equivariant : X.ρ.Intertwines Y.ρ val

namespace Arrow
variable {X Y : Rep G}

def id (X : Rep G) : Arrow X X where
  val := LinearMap.id
  equivariant x := by rw [TensorProduct.map_id];rfl

variable [Module.Finite K A]

def linear (a : Arrow X Y) : Hom X.obj Y.obj where
  toFun := a.val
  map_add' := map_add a.val
  map_smul' u x := by
    have h := (Comodule.intertwines_iff _ _ _).mp a.equivariant u x
    exact ((Y.acts u (a.val x)).symm.trans (h.trans (congrArg a.val (X.acts u x)))).symm

def ofLinear (a : Hom X.obj Y.obj) : Arrow X Y where
  val := (show X.V →ₗ[G.Dual] Y.V from a).restrictScalars K
  equivariant := by
    apply (Comodule.intertwines_iff _ _ _).mpr
    intro u x
    rw [Y.acts,X.acts]
    exact (a.map_smul u x).symm

theorem ofLinear_linear (a : Arrow X Y) : ofLinear a.linear = a := rfl
theorem linear_ofLinear (a : Hom X.obj Y.obj) : (ofLinear a).linear = a := rfl

def equiv (X Y : Rep G) : Arrow X Y ≃ Hom X.obj Y.obj where
  toFun := linear
  invFun := ofLinear
  left_inv := ofLinear_linear
  right_inv := linear_ofLinear

theorem id_linear (X : Rep G) : (id X).linear = LinearMap.id := rfl

end Arrow

end
end CharTwo.Bar.Yoneda.Rational
