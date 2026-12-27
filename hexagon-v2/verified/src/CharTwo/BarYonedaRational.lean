import CharTwo.BarYonedaSequence
import CharTwo.BarRepresentation

/-!
# Rational representations and the modules in Yoneda extensions

Every middle object is a rational representation of the finite group,
and every map of modules is exactly an intertwiner of the coactions.
The two exactness tests use the same underlying additive groups.
-/
namespace CharTwo.Bar.Yoneda
open FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
    [Module.Finite K A]

namespace Obj
variable (X : Obj G.Dual)

@[instance_reducible] def scalars : Module K X.V := Module.compHom X.V (algebraMap K G.Dual)
attribute [local instance] scalars

omit [Module.Finite K A] in
theorem tower : IsScalarTower K G.Dual X.V := IsScalarTower.of_compHom K G.Dual X.V
attribute [local instance] tower

def rational : Comodule G X.V := ofModule G X.V

theorem rational_action (u : G.Dual) (x : X.V) :
    (X.rational G).action u x = u • x := ofModule_action G u x

theorem morphism (Y : Obj G.Dual) (f : X.V →ₗ[K] Y.V) :
    (X.rational G).Intertwines (Y.rational G) f ↔ ∃! F : Hom X Y, F.restrictScalars K = f := by
  rw [rational,rational,equivariant_iff]
  refine ⟨?_,fun ⟨F,h,_⟩ => ⟨F,h⟩⟩
  rintro ⟨F,rfl⟩
  exact ⟨F,rfl,fun F' h => LinearMap.ext (fun x => LinearMap.congr_fun h x)⟩

end Obj

attribute [local instance] Obj.scalars Obj.tower

theorem Short.rational_exact {X Y : Obj G.Dual} (s : Short X Y) :
    (X.rational G).Intertwines (s.M.rational G) (s.i.restrictScalars K) ∧
    (s.M.rational G).Intertwines (Y.rational G) (s.p.restrictScalars K) ∧
    Function.Injective (s.i.restrictScalars K) ∧ Function.Surjective (s.p.restrictScalars K) ∧
    LinearMap.range (s.i.restrictScalars K) = LinearMap.ker (s.p.restrictScalars K) := by
  refine ⟨equivariant G s.i,equivariant G s.p,s.inj,s.surj,?_⟩
  exact congrArg (fun U : Submodule G.Dual s.M.V => U.restrictScalars K) s.exact

theorem Short.rational_maps {X Y X' Y' : Obj G.Dual} (s : Short X Y) (t : Short X' Y')
    (a : Hom X X') (b : Hom Y Y') :
    s.Maps t a b ↔ ∃ f : s.M.V →ₗ[K] t.M.V, (s.M.rational G).Intertwines (t.M.rational G) f ∧
      (∀ x, f (s.i x) = t.i (a x)) ∧ (∀ m, t.p (f m) = b (s.p m)) := by
  constructor
  · rintro ⟨f,hi,hp⟩
    exact ⟨f.restrictScalars K,equivariant G f,hi,hp⟩
  · rintro ⟨f,hf,hi,hp⟩
    obtain ⟨g,rfl,_⟩ := (s.M.morphism G t.M f).mp hf
    exact ⟨g,hi,hp⟩

end
end CharTwo.Bar.Yoneda
