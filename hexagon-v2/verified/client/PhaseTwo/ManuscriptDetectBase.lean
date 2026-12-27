import PhaseTwo.ManuscriptPicardNormal
import CharTwo.VertexTorusDetects
import CharTwo.VertexTorusStructure

/-!
# Radical and detection tests for the unipotent Picard formula
-/
namespace PhaseTwo.ManuscriptDetect
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {r : ℕ}

/-- Triviality of the connected normal unipotent radical over the geometric field. -/
def Radical (p : ℕ) (G : AffineGroup K A) : Prop :=
  ∀ U : Subgroup (G.Point K), U.Normal → G.Closed (U : Set (G.Point K)) →
    G.Connected (U : Set (G.Point K)) → (∀ x ∈ U, ∃ n : ℕ, x ^ (p ^ n : ℕ) = 1) → U = ⊥

def Detects (p : ℕ) (T : G.Torus r) : Prop :=
  ∀ X : Set (G.Point K), G.Connected X → 1 ∈ X →
    (∀ x ∈ X, ∃ n : ℕ, x^(p^n : ℕ) = 1) →
    (∀ B : Subgroup (G.Point K), G.Borel B → T.τ.range ≤ B → X ⊆ (B : Set (G.Point K))) →
    ∀ x ∈ X, x = 1

end PhaseTwo.ManuscriptDetect
