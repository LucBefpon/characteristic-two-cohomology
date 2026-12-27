import PhaseTwo.GaloisFiltrationAppend

/-! # A finite decomposition of each layer of a graded, filtered representation -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

structure Decomposition (V : H.Representation M) (P Q : Submodule K M) where
  pair : HeightKernel.Pair V P Q
  I : Type
  finite : Finite I
  space : I → Submodule K (HeightKernel.Piece P Q)
  indep : iSupIndep space
  full : (⨆ i, space i) = ⊤
  nonzero : ∀ i, space i ≠ ⊥
  stable : ∀ i, pair.layer.CoeffStable (space i)

abbrev Layers (V : H.Representation M) (R : ℕ → ℤ → Submodule K M) :=
  ∀ q m, Decomposition V (R q (m-1)) (R q m)

/-- The grades need only be a direct sum in the target submodule. -/
structure Basis (T : Submodule K M) (D : ℕ → Submodule K M)
    (R : ℕ → ℤ → Submodule K M) where
  sum : GroundFiltration.SumData T D
  finite : ∀ q, Module.Finite K (D q)
  mono : ∀ q, Monotone (R q)
  le : ∀ q m, R q m ≤ D q
  negative : ∀ q, R q (-1) = ⊥
  exhaustive : ∀ q x, x ∈ D q → ∃ m, x ∈ R q m

end PhaseTwo.GaloisLayer
