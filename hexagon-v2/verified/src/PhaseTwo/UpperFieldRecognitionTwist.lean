import PhaseTwo.UpperFieldRecognition

/-! # Maximality of every matching torus chart of the relative twist -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)

include hs red in
theorem Matches.maximal : SplitMaximal L σ := by
  refine of_geometric_chart ((frobTransport red L).flag F).maximal ?_
  intro t
  obtain ⟨z,rfl⟩ := tuple_squared t
  exact hs.chart red z

include red in
theorem SplitMaximal.twist {σ₀ : (splitTorus K r).Hom G} (h : SplitMaximal L σ₀) :
    SplitMaximal L (twistChart σ₀) :=
  (h.matches red).maximal red

end PhaseTwo.UpperField
