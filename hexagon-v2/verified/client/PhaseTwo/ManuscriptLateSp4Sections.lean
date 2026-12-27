import PhaseTwo.ManuscriptLateSp4Axes
import CharTwo.ExampleSp4Bigrading

/-! # Example 12.3, multiplication of sections in arbitrary bidegrees -/

namespace PhaseTwo.ManuscriptLate.SpFour
noncomputable section
open CharTwo CharTwo.Sp4
set_option autoImplicit false
set_option maxHeartbeats 1050000

variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

theorem multiply_sections {a b c d : ℕ}
    (x : untwistBidegPiece K a b) (y : untwistBidegPiece K c d) :
    ∃ h : x.val * y.val ∈ untwistBidegPiece K (a+c) (b+d),
      (untwistBidegEquivNabla K (a+c) (b+d) ⟨x.val*y.val,h⟩).val =
      (untwistBidegEquivNabla K a b x).val * (untwistBidegEquivNabla K c d y).val := by
  have hm : x.val * y.val ∈ untwistBidegPiece K (a+c) (b+d) := by
    obtain ⟨u,hu,he⟩ := x.property
    obtain ⟨v,hv,hf⟩ := y.property
    refine ⟨u*v,bidegPiece_mul K hu hv,?_⟩
    change presentationUntwistH K u = x.val at he
    change presentationUntwistH K v = y.val at hf
    change presentationUntwistH K (u*v) = _
    rw [map_mul,he,hf]
  refine ⟨hm,?_⟩
  rw [untwistBidegEquivNabla_apply,untwistBidegEquivNabla_apply,untwistBidegEquivNabla_apply]
  simp only [map_mul]

end
end PhaseTwo.ManuscriptLate.SpFour
