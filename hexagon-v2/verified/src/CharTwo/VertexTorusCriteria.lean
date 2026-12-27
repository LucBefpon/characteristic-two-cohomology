import CharTwo.VertexTorusMatrix

/-!
# Torus criteria used to construct a root datum

These criteria concern the actual Borel subgroups of the group of
points and the adjoint action on derivations. They require no choice
of opposite Borel, root set, or root parameters.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open Symbol
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)

def Detects : Prop :=
  ∀ X : Set (G.Point K), G.Connected X → 1 ∈ X →
    (∀ x ∈ X, ∃ n : ℕ, x^(2^n : ℕ) = 1) →
    (∀ B : Subgroup (G.Point K), G.Borel B → T.τ.range ≤ B → X ⊆ (B : Set (G.Point K))) →
    ∀ x ∈ X, x = 1

def BorelConjugacy : Prop :=
  ∀ B C : Subgroup (G.Point K), G.Borel B → G.Borel C → T.τ.range ≤ B → T.τ.range ≤ C →
    ∃ g : G.Point K, (∀ t, t ∈ T.τ.range ↔ g⁻¹*t*g ∈ T.τ.range) ∧
      ∀ b, b ∈ B ↔ g⁻¹*b*g ∈ C

structure StructureCriteria : Prop where
  self : T.SelfCentralizing
  detects : T.Detects
  conjugacy : T.BorelConjugacy

end CharTwo.AffineGroup.Torus
