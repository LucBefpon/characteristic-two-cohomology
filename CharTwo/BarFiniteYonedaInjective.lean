import CharTwo.BarFiniteYonedaRational

/-!
# Testing injectivity in finite-dimensional representations

Every finite rational representation of a finite group scheme embeds
in a finite injective. Splitting this one embedding suffices to deduce
the extension property against arbitrary rational monomorphisms from
the extension property against finite-dimensional ones.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}


namespace Rep
variable (X : Rep G)

/-- The extension test inside the finite rational category. -/
def FiniteInjective : Prop :=
  ∀ {U W : Rep G} (j : Arrow U W), Function.Injective j.val →
    ∀ f : Arrow U X, ∃ g : Arrow W X, ∀ u, g.val (j.val u) = f.val u

variable [Module.Finite K A]
attribute [local instance] FiniteGroup.dualFinite
local notation "ε" => Dual.augmentation G


theorem rational : ofModule G X.V = X.ρ :=
  (actionEquiv G).injective (AlgHom.ext fun u => LinearMap.ext fun x =>
    (ofModule_action G u x).trans (X.acts u x).symm)

def coinduced : Rep G where
  V := Coind K G.Dual X.V
  dim := inferInstanceAs (Module.Finite K (G.Dual →ₗ[K] X.V))
  ρ := ofModule G _
  acts := ofModule_action G

theorem coinduced_injective : IsInjective G X.coinduced.ρ :=
  injective_of_module G (Coind.injective K G.Dual X.V)

def embedding : Arrow X X.coinduced :=
  Arrow.ofLinear (Coind.adjoint (A := G.Dual) (U := X.V) (M := X.V) (LinearMap.id (R := K) (M := X.V)))

theorem embedding_at (x : X.V) (u : G.Dual) :
    (show Coind K G.Dual X.V from X.embedding.val x) u = u • x := rfl

theorem embedding_mono : Function.Injective X.embedding.val := by
  intro x y h
  have e := congrArg (fun z : Coind K G.Dual X.V => z 1) h
  change (1 : G.Dual) • x = (1 : G.Dual) • y at e
  simpa using e

omit [Module.Finite K A] in
theorem finite_injective (h : IsInjective G X.ρ) : X.FiniteInjective := by
  intro U W j hj f
  obtain ⟨g,hg,he⟩ := h U.ρ W.ρ j.val j.equivariant hj f.val f.equivariant
  exact ⟨⟨g,hg⟩,fun x => LinearMap.congr_fun he x⟩

theorem enough_finite_injectives :
    ∃ Y : Rep G, Y.FiniteInjective ∧ ∃ j : Arrow X Y, Function.Injective j.val :=
  ⟨X.coinduced,X.coinduced.finite_injective X.coinduced_injective,X.embedding,X.embedding_mono⟩

theorem finiteInjective_iff_module : X.FiniteInjective ↔ IsInjectiveModule G.Dual X.V := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := h X.embedding X.embedding_mono (Arrow.id _)
    exact IsInjectiveModule.retract (N := X.V) (Coind.injective K G.Dual X.V) X.embedding.linear r.linear hr
  intro h
  apply X.finite_injective
  rw [← X.rational]
  exact injective_of_module G h

theorem finiteInjective_iff : X.FiniteInjective ↔ IsInjective G X.ρ := by
  refine ⟨fun h => ?_,X.finite_injective⟩
  rw [← X.rational]
  exact injective_of_module G (X.finiteInjective_iff_module.mp h)

end Rep

variable {M : Type} [AddCommGroup M] [Module K M]

def FiniteTest (ρ : Comodule G M) : Prop :=
  ∀ {U W : Type} [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (Y : Comodule G U) (Z : Comodule G W) (j : U →ₗ[K] W), Y.Intertwines Z j →
    Function.Injective j → ∀ f : U →ₗ[K] M, Y.Intertwines ρ f →
      ∃ g : W →ₗ[K] M, Z.Intertwines ρ g ∧ g.comp j = f

theorem finiteTest_iff [Module.Finite K A] [Module.Finite K M] (ρ : Comodule G M) :
    FiniteTest ρ ↔ IsInjective G ρ := by
  constructor
  · intro h
    apply (Rep.ofComodule ρ).finiteInjective_iff.mp
    intro U W j hj f
    obtain ⟨g,hg,he⟩ := h U.ρ W.ρ j.val j.equivariant hj f.val f.equivariant
    exact ⟨⟨g,hg⟩,fun x => LinearMap.congr_fun he x⟩
  intro h U W _ _ _ _ _ _ Y Z j hj hi f hf
  exact h Y Z j hj hi f hf

end
end CharTwo.Bar.Yoneda.Rational
