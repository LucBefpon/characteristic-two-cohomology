import CharTwo.BarCoinduced
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Gorenstein rings

The definition uses finite self-injective dimension. Each successor
witness supplies the actual injective module and a short exact sequence,
ending with an injective module at degree zero. All rings to which we
apply it are affine algebras over fields.
-/
namespace CharTwo
set_option autoImplicit false

/-- A finite injective resolution of length at most n, written as a series
of short exact sequences. The injective extension property quantifies over
all modules, including modules that are not finitely generated. -/
def InjDimLE (R : Type) [CommRing R] : ℕ → ∀ (M : Type) [AddCommGroup M] [Module R M], Prop
  | 0, M, _, _ => Bar.IsInjectiveModule R M
  | n+1, M, _, _ => ∃ (E N : Type) (_ : AddCommGroup E) (_ : AddCommGroup N)
      (_ : Module R E) (_ : Module R N) (i : M →ₗ[R] E) (p : E →ₗ[R] N),
      Bar.IsInjectiveModule R E ∧ Function.Injective i ∧ LinearMap.range i = LinearMap.ker p ∧
        Function.Surjective p ∧ InjDimLE R n N

/-- The global Gorenstein condition for finite-dimensional noetherian rings. -/
def Gorenstein (R : Type) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ ∃ n : ℕ, InjDimLE R n R

end CharTwo
