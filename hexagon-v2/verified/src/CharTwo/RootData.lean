import CharTwo.Torus

/-!
# The group-dependent indexing and degrees of Theorem B

All roots are obtained from tangent spaces. The coroot is specified by
the reflection in the normalizer and the longest element by interchange
of the chosen Borel subgroups. In particular none of the lattices is
replaced by the full weight lattice of a simply connected cover.
-/
namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

namespace Lattice
variable {r : ℕ}

/-- The highest root in one of the remaining irreducible components.
Roots in different components are incomparable in the positive ordering. -/
def Highest (S : Finset (Lattice r)) (a : Lattice r) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, b - a ∈ AddSubmonoid.closure (S : Set (Lattice r)) → b = a

/-- Ordering the independent components arbitrarily, choose a highest
root and continue in its perpendicular subsystem. -/
inductive Cascade (coroot : Lattice r → Lattice r) :
    Finset (Lattice r) → Finset (Lattice r) → Prop
  | empty : Cascade coroot ∅ ∅
  | step {S C : Finset (Lattice r)} {a : Lattice r}
      (high : Highest S a)
      (rest : Cascade coroot (S.filter (fun b => pair b (coroot a) = 0)) C) :
      Cascade coroot S (insert a C)

theorem Cascade.subset {coroot : Lattice r → Lattice r} {S C : Finset (Lattice r)}
    (c : Cascade coroot S C) : C ⊆ S := by
  induction c with
  | empty => exact Finset.Subset.refl _
  | step high _ ih =>
    exact Finset.insert_subset high.1 (ih.trans (Finset.filter_subset _ _))

end Lattice

namespace AffineGroup.Flag
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  (F : G.Flag)

/-- The Weyl reflection associated to a root, written on torus points. -/
def Coroot (a : F.P) (y : F.Y) : Prop :=
  Lattice.pair a y = 2 ∧ ∃ n : G.Point K, ∀ t : TorusPoints K F.rank,
    n⁻¹ * F.T.τ t * n = F.T.τ (t * (cocharacter y (character a t))⁻¹)

/-- The action on characters is pullback by inverse conjugation. -/
def Longest (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  ∃ n : G.Point K, (∀ g, g ∈ F.plus ↔ n⁻¹ * g * n ∈ F.minus) ∧
    ∀ t : TorusPoints K F.rank, ∃ t' : TorusPoints K F.rank,
      n⁻¹ * F.T.τ t * n = F.T.τ t' ∧ ∀ a, character (w a) t = character a t'

/-- Concrete choices in the grading paragraph of the introduction.
The values of `coroot` outside the positive roots are unused. -/
structure Data where
  roots : Finset F.P
  positive : ∀ a, a ∈ roots ↔ F.PositiveRoot a
  coroot : F.P → F.Y
  reflection : ∀ a ∈ roots, F.Coroot a (coroot a)
  w₀ : F.P ≃ₗ[ℤ] F.P
  longest : F.Longest w₀
  cascade : Finset F.P
  recursion : Cascade coroot roots cascade

namespace Data
variable {F} (d : F.Data)

/-- Self-dual characters. -/
def Γ : Submodule ℤ F.P :=
  LinearMap.ker (LinearMap.id + d.w₀.toLinearMap)

theorem mem_Γ (a : F.P) : a ∈ d.Γ ↔ a = -d.w₀ a := by
  change a + d.w₀ a = 0 ↔ _
  exact eq_neg_iff_add_eq_zero.symm

def Dominant (a : F.P) : Prop := ∀ b ∈ d.roots, 0 ≤ Lattice.pair a (d.coroot b)

/-- The additive semigroup algebra in Theorem B includes the zero weight. -/
def Λ : AddSubmonoid F.P where
  carrier := {a | a ∈ d.Γ ∧ d.Dominant a}
  zero_mem' := ⟨d.Γ.zero_mem, fun _ _ => by rw [zero_pair]⟩
  add_mem' hx hy := ⟨d.Γ.add_mem hx.1 hy.1, fun b hb => by
    rw [add_pair]; exact add_nonneg (hx.2 b hb) (hy.2 b hb)⟩

theorem mem_Λ (a : F.P) : a ∈ d.Λ ↔ a = -d.w₀ a ∧ d.Dominant a := by
  rw [← d.mem_Γ]
  rfl

def r : ℕ := Module.finrank ℤ d.Γ
def N : ℕ := d.roots.card
def D : ℕ := d.N + d.r

def η : F.Y := ∑ b ∈ d.cascade, d.coroot b
def twiceRho : F.Y := ∑ b ∈ d.roots, d.coroot b

/-- Cohomological degree. -/
def degree (a : F.P) : ℤ := Lattice.pair a d.η

/-- Height for the good filtration. -/
def height (a : F.P) : ℤ := Lattice.pair a d.twiceRho

@[simp] theorem degree_zero : d.degree 0 = 0 := zero_pair _
@[simp] theorem height_zero : d.height 0 = 0 := zero_pair _

theorem degree_add (a b : F.P) : d.degree (a+b) = d.degree a + d.degree b := add_pair _ _ _
theorem height_add (a b : F.P) : d.height (a+b) = d.height a + d.height b := add_pair _ _ _

/-- The actual weight, torus and unipotent sets used in the height argument. -/
def weights [Infinite K] : Symbol.Weights K (G.Point K) F.P where
  torus := F.T.τ.range
  upper := F.U
  lower := F.Uminus
  χ := F.T.χ
  ht := d.height
  separate := F.T.separate

end Data
end AffineGroup.Flag
end
end CharTwo
