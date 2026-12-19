import CharTwo.CartanAlgebra
import CharTwo.CupCanonical
import CharTwo.Untwist
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Theorem B of the manuscript

The two filtrations compared here are on the inverse scalar twists,
whereas the canonical module is for the original cohomological grading.
All characters are taken on the embedded maximal torus of the actual
group. The formulas quantify over every torus weight, including weights
that are not self-dual or dominant.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace AffineGroup.Flag.Data
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (X : G.AlgebraAction B)
  [Infinite K]

/-- A good filtration, with the maps identifying its successive quotients.
Repeated stages permit a finite filtration, including the rank-zero case. -/
structure GoodFiltration where
  stage : ℕ → Submodule K B
  zero : stage 0 = ⊥
  mono : Monotone stage
  exhaustive : ∀ x, ∃ n, x ∈ stage n
  stable : ∀ n (g : G.Point K), ∀ x ∈ stage n, X.act g x ∈ stage n
  factor : ∀ n, stage n = stage (n+1) ∨
    ∃ a : F.P, d.Dominant a ∧ ∃ p : stage (n+1) →ₗ[K] d.nabla a,
      Function.Surjective p ∧
      (∀ x : stage (n+1), p x = 0 ↔ x.val ∈ stage n) ∧
      ∀ (g : G.Point K) (x : stage (n+1)),
        p ⟨X.act g x.val, stable _ g _ x.property⟩ = inducedAct d.weights a g (p x)

/-- The two representation statements for one of the untwisted algebras. -/
structure WeightConclusion : Prop where
  upper : Nonempty (d.UpperIso X)
  height : Nonempty (d.HeightIso X)
  good : Nonempty (d.GoodFiltration X)

/-- Multiplicity of an arbitrary weight in an induced module. -/
def sectionMultiplicity (a μ : F.P) : ℕ :=
  Module.finrank K (d.weights.eig (inducedAct d.weights a) μ)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)
omit [Infinite K] in
/-- The coefficient of a weight μ in degree q of the left hand side. -/
def cupMultiplicity (q : ℕ) (μ : F.P) : ℕ :=
  Module.finrank K (Untwist.sub (G.Hq q) ⊓ d.weight (G.cupUntwist s).rep μ : Submodule K _)

omit [Infinite K] in
/-- Coefficientwise identity of formal series, with finiteness conditions
so an infinite weight space can never pass by having finrank zero. -/
structure CharacterFormula : Prop where
  nonnegative : ∀ i : d.Λ, 0 ≤ d.degree i.val
  finite_sections : ∀ i : d.Λ, Module.Finite K (d.nabla i.val)
  finite_degree : ∀ q : ℕ, Module.Finite K (Untwist.sub (G.Hq q))
  formula : ∀ q : ℕ, ∃ S : Finset d.Λ,
    (∀ i, i ∈ S ↔ d.degree i.val = q) ∧
    ∀ μ : F.P, d.cupMultiplicity s q μ = ∑ i ∈ S, d.sectionMultiplicity i.val μ

omit [Infinite K] in
/-- The height comparison for the cup algebra also preserves the indicated
second grading, with its image specified in both directions. -/
def CohomologicalComparison : Prop :=
  ∃ e : d.HeightIso (G.cupUntwist s), ∀ (q : ℕ) (z : d.GrW (G.cupUntwist s)),
    e.equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.cupUntwist s) (Untwist.sub (G.Hq q)) z

omit [Infinite K] in
/-- Weights and degrees for a single choice of positive roots. -/
structure TheoremBAt : Prop where
  cohomology_dimension : ringKrullDim G.H = d.D
  tate_dimension : ringKrullDim G.T = d.D
  tate_weights : d.WeightConclusion (G.tateUntwist s)
  cohomology_weights : d.WeightConclusion (G.cupUntwist s)
  cohomological : d.CohomologicalComparison s
  character : d.CharacterFormula s
  canonical : G.CanonicalShift d.D

end AffineGroup.Flag.Data

/-- Theorem B, `introduction.tex`, Weights and degrees. The maximal
torus, Borel subgroups, roots, longest element and cascade are arbitrary
choices as specified in the paragraph preceding the theorem. -/
def TheoremB : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.Reductive)
    (F : G.Flag) (d : F.Data), d.TheoremBAt h.smooth

/-- Separate existence check for the choices used to state Theorem B.
A proof of this proposition is a group-structure obligation. -/
def RootDataExistence : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A), G.Reductive →
    Nonempty G.Flag ∧ ∀ F : G.Flag, Nonempty F.Data

end
end CharTwo
