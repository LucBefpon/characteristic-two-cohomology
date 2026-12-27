import CharTwo.Morphisms
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Smoothness, geometric connectedness and reductivity

We work with finite type affine groups over a field. Formal smoothness is
the lifting property for square-zero extensions. The geometric condition
uses closed connected normal subgroups over algebraically closed extension
fields. Unipotence on geometric points in characteristic two is expressed
by 2-power order. In any faithful linear representation this says precisely
that the difference from the identity is nilpotent.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

/-- Infinitesimal lifting property. The presentation is assumed of finite
type separately, so this tests smoothness over a field. -/
def Smooth (_G : AffineGroup K A) : Prop :=
  ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (p : R →ₐ[K] S),
    Function.Surjective p → (∀ x y : R, p x = 0 → p y = 0 → x * y = 0) →
    ∀ f : A →ₐ[K] S, ∃ g : A →ₐ[K] R, p.comp g = f

variable {L : Type} [Field L] [Algebra K L]

/-- Regular functions after extending the field. The coefficients are
allowed to lie in the extension field. -/
def Regular (f : G.Point L → L) : Prop :=
  ∃ (n : ℕ) (a : Fin n → A) (c : Fin n → L), ∀ x, f x = ∑ i, c i * x.eval (a i)

def Closed (Z : Set (G.Point L)) : Prop :=
  ∀ x ∉ Z, ∃ f : G.Point L → L, G.Regular f ∧ f x ≠ 0 ∧ ∀ y ∈ Z, f y = 0

/-- Connectedness in the Zariski topology, tested by disjoint closed covers. -/
def Connected (Z : Set (G.Point L)) : Prop :=
  Z.Nonempty ∧ ∀ U V : Set (G.Point L), G.Closed U → G.Closed V →
    Z ⊆ U ∪ V → (Z ∩ U ∩ V) = ∅ → Z ⊆ U ∨ Z ⊆ V

def Unipotent (U : Subgroup (G.Point L)) : Prop :=
  ∀ u ∈ U, ∃ n : ℕ, u ^ (2 ^ n : ℕ) = 1

def GeometricallyConnected (G : AffineGroup K A) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L], G.Connected (Set.univ : Set (G.Point L))

/-- Triviality of the geometric unipotent radical. Over algebraically
closed fields a reduced closed subgroup is determined by its points. -/
def TrivialRadical (G : AffineGroup K A) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (U : Subgroup (G.Point L)),
    U.Normal → G.Closed (U : Set (G.Point L)) → G.Connected (U : Set (G.Point L)) →
    G.Unipotent U → U = ⊥

/-- Hypotheses for the main results, in characteristic two. -/
structure Reductive (G : AffineGroup K A) : Prop where
  smooth : G.Smooth
  connected : G.GeometricallyConnected
  radical : G.TrivialRadical

end
end CharTwo.AffineGroup
