import PhaseTwo.HeightCohomology

/-! # Graded, multiplicative and rational comparison of both height constructions -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}
variable (red : G.Reductive)

def splitRees : (H red).rees ≃ₐ[K] (T red).rees :=
  reesEquiv (forward red) (backward red)

def splitGr : (H red).Gr ≃ₐ[K] (T red).Gr :=
  Increasing.grEquiv (forward red) (backward red)

theorem splitGr_term (m : ℤ) (x : (H red).space m) :
    splitGr red ((H red).term m x) =
      (T red).term m ⟨splitting red x.val,forward red m _ x.property⟩ :=
  Increasing.grEquiv_term (forward red) (backward red) m x

theorem splitGr_grade (m : ℤ) (z : (H red).Gr) :
    splitGr red z ∈ (T red).grade m ↔ z ∈ (H red).grade m :=
  Increasing.grEquiv_grade (forward red) (backward red) m z

theorem splitGr_coaction :
    RationalIso (extActions red).rees (tateActions red).rees (splitRees red) ∧
    RationalIso (extActions red).gr (tateActions red).gr (splitGr red) ∧
    RationalIso (extActions red).reesTwist (tateActions red).reesTwist (splitRees red) ∧
    RationalIso (extActions red).grTwist (tateActions red).grTwist (splitGr red) :=
  actions_iso red.smooth (extActions red) (tateActions red) (forward red) (backward red)
    (splitting_spec red).equivariant

def barRees : (BarH red).rees ≃ₐ[K] (H red).rees :=
  reesEquiv (bar_forward red) (bar_backward red)

def barGr : (BarH red).Gr ≃ₐ[K] (H red).Gr :=
  Increasing.grEquiv (bar_forward red) (bar_backward red)

theorem barGr_term (m : ℤ) (x : (BarH red).space m) :
    barGr red ((BarH red).term m x) =
      (H red).term m ⟨G.barExt x.val,bar_forward red m _ x.property⟩ :=
  Increasing.grEquiv_term (bar_forward red) (bar_backward red) m x

theorem barGr_grade (m : ℤ) (z : (BarH red).Gr) :
    barGr red z ∈ (H red).grade m ↔ z ∈ (BarH red).grade m :=
  Increasing.grEquiv_grade (bar_forward red) (bar_backward red) m z

theorem barGr_coaction :
    RationalIso (barActions red).rees (extActions red).rees (barRees red) ∧
    RationalIso (barActions red).gr (extActions red).gr (barGr red) ∧
    RationalIso (barActions red).reesTwist (extActions red).reesTwist (barRees red) ∧
    RationalIso (barActions red).grTwist (extActions red).grTwist (barGr red) :=
  actions_iso red.smooth (barActions red) (extActions red) (bar_forward red) (bar_backward red)
    ⟨G.bar_to_ext,G.ext_to_bar⟩

end
end PhaseTwo.CohomologyHeight
