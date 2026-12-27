import PhaseTwo.LineFieldFinite
import PhaseTwo.SquareFieldSeparable

/-! # The minimal field of a single integration line -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

def field : IntermediateField K (AlgebraicClosure K) :=
  SquareField.generated (scalars red x : Set K)

theorem finite : FiniteDimensional K (field red x) :=
  SquareField.finite (scalars red x).finite_toSet

theorem purely_inseparable : IsPurelyInseparable K (field red x) :=
  SquareField.purely_inseparable _

theorem exponent (z : field red x) : z^2 ∈ Set.range (algebraMap K (field red x)) :=
  SquareField.exponent _ z

omit [CharP L 2] in
theorem embedding_unique (u v : field red x →ₐ[K] L) : u = v :=
  SquareField.embedding_unique _ L u v

theorem embedding_iff :
    Nonempty (field red x →ₐ[K] L) ↔
      ∃! ψ, Canonical (red.extendField L) (extendNull red L x) ψ :=
  (SquareField.universal _ L).trans (scalars_iff red x L).symm

theorem over_minimal :
    ∃! ψ, Canonical (red.extendField (field red x)) (extendNull red (field red x) x) ψ :=
  (embedding_iff red x _).mp ⟨AlgHom.id K _⟩

theorem minimal (E : IntermediateField K (AlgebraicClosure K)) :
    field red x ≤ E ↔ ∃! ψ, Canonical (red.extendField E) (extendNull red E x) ψ :=
  (SquareField.minimal _ E).trans (scalars_iff red x E).symm

theorem ground_roots :
    (∃! φ, Canonical red x φ) ↔ SquareField.HasRoots (scalars red x : Set K) K := by
  rw [← scalars_iff,overfield_coefficients,exists_iff]
  simp only [Algebra.algebraMap_self_apply]

theorem trivial_iff : field red x = ⊥ ↔ ∃! φ, Canonical red x φ :=
  (SquareField.trivial_iff _).trans (ground_roots red x).symm

theorem separable [Algebra.IsSeparable K L] :
    (∃! ψ, Canonical (red.extendField L) (extendNull red L x) ψ) ↔
      ∃! φ, Canonical red x φ :=
  (scalars_iff red x L).trans ((SquareField.separable _ L).trans (ground_roots red x).symm)

end
end PhaseTwo.LineField
