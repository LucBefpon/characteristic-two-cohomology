import PhaseTwo.ManuscriptSpringerCover
import PhaseTwo.ManuscriptBound

/-!
# The codimension-two rank theorem from polynomial root charts
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open PhaseTwo.ManuscriptBound
variable [Algebra.FiniteType K A]

theorem image_dimension [Algebra.FiniteType K B] (f : A →ₐ[K] B) :
    ringKrullDim (A ⧸ RingHom.ker f) ≤ ringKrullDim B :=
  subalgebra_dimension (Ideal.Quotient.liftₐ (RingHom.ker f) f (fun _ ha => ha))
    f.toRingHom.kerLift_injective

namespace Cells
variable [Fintype ι] (c : Cells p G ι)

theorem hyperplanes (i : ι) :
    2 + ringKrullDim (MvPolynomial (Twice i) K) ≤ Fintype.card (ι ⊕ ι) := by
  rw [ABDimension.polynomial_dimension,Nat.card_eq_fintype_card,
    show (2 : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) by simp,← Nat.cast_add]
  apply Nat.cast_le.mpr
  have h : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
    simp
  have hn := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  simp only [Twice,Fintype.card_sum,h]
  omega

variable [Fintype σ] [IsAlgClosed K] [IsDomain A] [Fact p.Prime] [CharP K p]
    [IsDomain (Coord p G)]

theorem rank {x : G.Point K} (d : Parameters c x σ) (hs : G.Smooth)
    (he : Ideal.span (Set.range χ) = traceIdeal G)
    (hl : r + Fintype.card (ι ⊕ ι) ≤ Module.finrank K G.lie)
    (hx : Power p x) (hd : Incidence.Dense p x)
    (hr : ∃ y : G.Point K, Power p y ∧ FullRank χ y.eval) : CharacterRank G := by
  refine ⟨r,χ,he,?_⟩
  have e : Equations p G (Ideal.span (Set.range χ)) := by rw [he]; exact trace_equations _ _
  have hh := codim_two_polynomial (c.exceptional χ) (c.no_divisor d hs he hl hx hd hr)
  obtain ⟨κ,_,I,hi,hj⟩ := c.ideals he
  rw [Depth.RankCondition,←central_dimension,dimension_eq e]
  apply le_trans _ (lower hs e hl)
  have h := union_dimension _ I 2 (Fintype.card (ι ⊕ ι)) hj
  rw [Nat.cast_ofNat] at h
  apply h
  intro i
  rcases hi i with ⟨f,hf⟩ | ⟨j,f,hf⟩
  · rw [hf]
    exact (add_le_add_right (image_dimension f) _).trans hh
  rw [hf]
  exact (add_le_add_right (image_dimension f) _).trans (hyperplanes (K := K) j)

end Cells

end
end PhaseTwo.ManuscriptSpringer
