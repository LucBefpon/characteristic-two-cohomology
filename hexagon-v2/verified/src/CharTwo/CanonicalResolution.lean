import CharTwo.Gorenstein
import CharTwo.Evaluation

/-!
# A functorial coinduced injective resolution of the ring

The augmented complex starts at R in slot zero. Slot n+1 is the term
of resolution degree n. On currying the first input, the differential
is the differential on the remaining inputs plus multiplication in the
first two slots. This works for infinite-dimensional algebras.
-/
namespace CharTwo.Canonical
open Bar
noncomputable section
set_option autoImplicit false

/-- R-modules together with their compatible scalar restriction. -/
structure Space (K R : Type) [Field K] [CommRing R] [Algebra K R] where
  V : Type
  [abelian : AddCommGroup V]
  [modR : Module R V]
  [modK : Module K V]
  [tower : IsScalarTower K R V]

attribute [instance] Space.abelian Space.modR Space.modK Space.tower

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

def ringSpace : Space K R where V := R

def coind (E : Space K R) : Space K R where V := Coind K R E.V

def term : ℕ → Space K R
  | 0 => ringSpace K R
  | n+1 => coind K R (term n)

abbrev I (n : ℕ) := (term K R n).V

/-- The outer variable of a coinduced vector. -/
def atArg (n : ℕ) (x : I K R (n+1)) : R →ₗ[K] I K R n :=
  Coind.lin (A := R) (M := I K R n) x

@[ext] theorem ext (n : ℕ) {x y : I K R (n+1)} (h : ∀ a, atArg K R n x a = atArg K R n y a) :
    x = y := Coind.ext (M := I K R n) h

@[simp] theorem at_zero (n : ℕ) (a : R) : atArg K R n 0 a = 0 := rfl

theorem at_add (n : ℕ) (x y : I K R (n+1)) (a : R) :
    atArg K R n (x+y) a = atArg K R n x a + atArg K R n y a := rfl

theorem at_smul (n : ℕ) (x : I K R (n+1)) (a b : R) :
    atArg K R n (b • x) a = atArg K R n x (a*b) := rfl

theorem at_scalar (n : ℕ) (x : I K R (n+1)) (a : R) (c : K) :
    atArg K R n (c • x) a = c • atArg K R n x a := rfl

theorem injective (n : ℕ) : IsInjectiveModule R (I K R (n+1)) :=
  Coind.injective K R (I K R n)

/-- Characteristic two lets us write the alternating differential with plus signs. -/
def differential : (n : ℕ) → I K R n →ₗ[R] I K R (n+1)
  | 0 => Coind.adjoint (A := R) (U := R) (M := R) (LinearMap.id (R := K) (M := R))
  | n+1 => Coind.post R ((differential n).restrictScalars K) +
      Coind.adjoint (LinearMap.id (R := K) (M := I K R (n+1)))

theorem start (x a : R) : atArg K R 0 (differential K R 0 x) a = (a*x : R) := rfl

theorem step (n : ℕ) (x : I K R (n+1)) (a : R) :
    atArg K R (n+1) (differential K R (n+1) x) a =
      differential K R n (atArg K R n x a) + a • x := rfl

theorem start_injective : Function.Injective (differential K R 0) := by
  intro x y h
  have he := congrArg (fun z => atArg K R 0 z 1) h
  change (1 : R) • x = (1 : R) • y at he
  simpa only [one_smul] using he

variable [CharP K 2]

theorem square (n : ℕ) (x : I K R n) :
    differential K R (n+1) (differential K R n x) = 0 := by
  induction n with
  | zero =>
    apply ext
    intro a
    rw [step, at_zero]
    change differential K R 0 (a • x) + _ = _
    rw [map_smul, twice K]
  | succ n ih =>
    apply ext
    intro a
    rw [step, step, map_add, ih, zero_add, map_smul, twice K, at_zero]

theorem exact (n : ℕ) : LinearMap.range (differential K R n) =
    LinearMap.ker (differential K R (n+1)) := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨y,rfl⟩
    exact square K R n y
  · intro hx
    refine ⟨atArg K R n x 1, ?_⟩
    have he := step K R n x 1
    rw [hx, at_zero, one_smul] at he
    exact add_right_cancel (he.symm.trans (twice K x).symm)

theorem resolution :
    Function.Injective (differential K R 0) ∧
    (∀ n, IsInjectiveModule R (I K R (n+1))) ∧
    ∀ n, LinearMap.range (differential K R n) = LinearMap.ker (differential K R (n+1)) :=
  ⟨start_injective K R, injective K R, exact K R⟩

end
end CharTwo.Canonical
