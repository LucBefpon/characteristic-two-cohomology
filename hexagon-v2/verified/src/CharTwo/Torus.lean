import CharTwo.Lattice
import CharTwo.Reductive
import CharTwo.InvariantOperators
import Mathlib.GroupTheory.Solvable

/-!
# Embedded tori, Borel subgroups and positive roots

Over an algebraically closed field all tori split. We give a closed
embedding by its map on points with Laurent polynomial pullbacks and
regular inverse coordinates. This uses the lattice of the actual torus
in the given group, including any central torus or central quotient.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

/-- A torus chart with a chosen integral basis of its character group.
Inverse characters are regular by composition with inversion in G. -/
structure Torus (r : ℕ) where
  τ : TorusPoints K r →* G.Point K
  closed : G.Closed (τ.range : Set (G.Point K))
  regular : ∀ a : A, ∃ (S : Finset (Lattice r)) (c : Lattice r → K),
    ∀ t, (τ t).eval a = ∑ i ∈ S, c i * (character i t : K)
  coordinates : ∀ i : Fin r, ∃ a : A, ∀ t, (τ t).eval a = (t i : K)

variable {G} {r : ℕ}

namespace Torus
variable (T : G.Torus r)

theorem injective : Function.Injective T.τ := by
  intro x y h
  funext i
  obtain ⟨a, ha⟩ := T.coordinates i
  apply Units.ext
  rw [← ha, ← ha, h]

theorem inverse_coordinates (i : Fin r) : ∃ a : A, ∀ t, (T.τ t).eval a = ((t i)⁻¹ : Kˣ) := by
  obtain ⟨a, h⟩ := T.coordinates i
  exact ⟨G.σ a, fun t => by rw [← Point.inv_eval, ← map_inv, h]; rfl⟩

theorem character_regular (a : Lattice r) : ∃ b : A, ∀ t, (T.τ t).eval b = (character a t : K) := by
  have ex (i : Fin r) : ∃ b : A, ∀ t, (T.τ t).eval b = ((t i) ^ (a i) : Kˣ) := by
    rcases le_total 0 (a i) with h | h
    · obtain ⟨b, hb⟩ := T.coordinates i
      refine ⟨b ^ (a i).natAbs, fun t => ?_⟩
      rw [map_pow, hb, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.natAbs_of_nonneg h]
    · obtain ⟨b, hb⟩ := T.inverse_coordinates i
      refine ⟨b ^ (a i).natAbs, fun t => ?_⟩
      rw [map_pow, hb, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.natCast_natAbs,
        abs_of_nonpos h, zpow_neg, inv_zpow, inv_inv]
  choose b hb using ex
  refine ⟨∏ i, b i, fun t => ?_⟩
  simp only [character, map_prod, hb, Units.coe_prod]

open Classical in
/-- Extend a character to a function on G(k), with values off T unused. -/
def χ (a : Lattice r) (g : G.Point K) : K :=
  if hg : g ∈ T.τ.range then
    ↑(character a ((MonoidHom.mem_range.mp hg).choose)) else 0

@[simp] theorem χ_apply (a : Lattice r) (t : TorusPoints K r) :
    T.χ a (T.τ t) = (character a t : K) := by
  have ht : T.τ t ∈ T.τ.range := ⟨t, rfl⟩
  rw [χ, dite_eq_left ht, T.injective (MonoidHom.mem_range.mp ht).choose_spec]

theorem separate [Infinite K] {a b : Lattice r} (h : a ≠ b) :
    ∃ g ∈ T.τ.range, T.χ a g ≠ T.χ b g := by
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) h
  exact ⟨T.τ t, ⟨t, rfl⟩, by rw [χ_apply, χ_apply]; exact fun he => ht (Units.ext he)⟩

def Maximal : Prop := ∀ {l : ℕ} (S : G.Torus l), T.τ.range ≤ S.τ.range → S.τ.range = T.τ.range

end Torus

/-- A reduced closed connected solvable subgroup. -/
def SolvableConnected (B : Subgroup (G.Point K)) : Prop :=
  G.Closed (B : Set (G.Point K)) ∧ G.Connected (B : Set (G.Point K)) ∧ Group.IsSolvable B

def Borel (B : Subgroup (G.Point K)) : Prop :=
  G.SolvableConnected B ∧ ∀ C : Subgroup (G.Point K), G.SolvableConnected C → B ≤ C → C = B

/-- In a connected solvable linear algebraic group the unipotent elements
are its unipotent radical. The condition uses exactly these elements. -/
def unipotents (B : Subgroup (G.Point K)) : Set (G.Point K) :=
  {g | g ∈ B ∧ ∃ n : ℕ, g ^ (2 ^ n : ℕ) = 1}

/-- Tangents to a reduced closed subgroup, viewed in the Lie algebra of G. -/
def subgroupLie (B : Subgroup (G.Point K)) : Submodule K G.lie where
  carrier := {v | ∀ a : A, (∀ b ∈ B, b.eval a = 0) → v.val.lin a = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy a ha := by
    change _ + _ = (0 : K)
    exact (congrArg₂ (· + ·) (hx a ha) (hy a ha)).trans (add_zero 0)
  smul_mem' k _ hx a ha := by
    change k • _ = (0 : K)
    exact (congrArg (k • ·) (hx a ha)).trans (smul_zero _)

variable (G)

/-- A choice of maximal torus and opposite Borel subgroups. -/
structure Flag where
  rank : ℕ
  T : G.Torus rank
  maximal : T.Maximal
  plus : Subgroup (G.Point K)
  minus : Subgroup (G.Point K)
  positive : G.Borel plus
  negative : G.Borel minus
  opposite : plus ⊓ minus = T.τ.range

namespace Flag
variable {G} (F : G.Flag)

abbrev P := Lattice F.rank
abbrev Y := Lattice F.rank
abbrev U := unipotents F.plus
abbrev Uminus := unipotents F.minus

/-- For this adjoint action the tangent of conjugation by g uses
`conjugate g⁻¹`, since the definition of pullback uses x ↦ g⁻¹ x g. -/
def PositiveRoot (a : F.P) : Prop :=
  a ≠ 0 ∧ ∃ v ∈ subgroupLie F.plus, v ≠ 0 ∧ ∀ t,
    (conjugate (F.T.τ t)⁻¹).tangent v = (character a t : K) • v

end Flag
end
end CharTwo.AffineGroup
