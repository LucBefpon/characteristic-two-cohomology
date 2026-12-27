import PhaseTwo.HeightSymbols
import PhaseTwo.FrobeniusActionLayers

/-! # Comparison of symbols of a subspace with the geometric induced piece -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
open FrobeniusAction

variable [CharP K 2]

theorem convert_symbols {U : Increasing K R} {V : Increasing K (Untwist K R)}
    (h : ∀ m, V.space m = Untwist.sub (U.space m))
    (P : Submodule K R) (z : Untwist K U.Gr) :
    grEquiv h z ∈ symbols V (Untwist.sub P) ↔ z ∈ Untwist.sub (symbols U P) := by
  have hv := untwist_eq h
  subst V
  rfl

variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} [IsAlgClosed K] {F : G.Flag} (red : G.Reductive) (d : F.Data)
  (X : G.AlgebraAction R) (hf : Representation.FactorsFrobenius X.rep)

theorem geometric_symbols (P : Submodule K R)
    (z : Untwist K (half (height red X)).Gr) :
    d.inducedPiece (X.untwist red.smooth hf) (Untwist.sub P) (heightEquiv red d X hf z) ↔
      z ∈ Untwist.sub (symbols (half (height red X)) P) := by
  rw [← convert_symbols (height_layers red d X hf)]
  constructor
  · intro h m
    obtain ⟨x,hx,hp,he⟩ := h m
    exact ⟨⟨x,hx⟩,hp,he⟩
  intro h m
  obtain ⟨x,hx,he⟩ := h m
  exact ⟨x.val,x.property,hx,he⟩

end
end PhaseTwo.CohomologyHeight
