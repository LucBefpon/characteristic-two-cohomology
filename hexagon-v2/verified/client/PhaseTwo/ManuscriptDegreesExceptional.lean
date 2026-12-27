import PhaseTwo.ManuscriptDegreesClassical
import CharTwo.DegreeTableE8
import CharTwo.DegreeTableE6
import CharTwo.DegreeTableG2
import CharTwo.DegreeTableF4

/-! # The exceptional first odd degree and exclusions -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.DegreeTable
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : ℕ} {R : CartanSystem n} {ht : HasType d R}
    (red : G.Reductive) (sc : SimplyConnected ht)

theorem type_E6 (red : G.Reductive) {t : HasType d typeE6} (s : SimplyConnected t) : OnlyEven G := by
  apply even_of_fixed red s
  intro i _
  rw [typeE6_fundDegree,Int.even_iff]
  fin_cases i <;> decide

theorem type_E7 (red : G.Reductive) {t : HasType d typeE7} (s : SimplyConnected t) :
    FirstOdd G 3 := by
  refine first_of_min red s ⟨1,rfl⟩ (typeE7_opp 6) ?_ ?_
  · rw [typeE7_fundDegree]
    decide
  intro i _ h
  have he := Int.not_even_iff_odd.mpr h
  rw [Int.even_iff,typeE7_fundDegree] at he
  rw [typeE7_fundDegree]
  fin_cases i <;> first | decide | exact False.elim (he (by decide))

theorem type_E8 (red : G.Reductive) {t : HasType d typeE8} (s : SimplyConnected t) : OnlyEven G := by
  apply even_of_fixed red s
  intro i _
  rw [typeE8_fundDegree,Int.even_iff]
  fin_cases i <;> decide

theorem type_F4 (red : G.Reductive) {t : HasType d typeF4} (s : SimplyConnected t) : OnlyEven G := by
  apply even_of_fixed red s
  intro i _
  rw [typeF4_fundDegree,Int.even_iff]
  fin_cases i <;> decide

theorem type_G2 (red : G.Reductive) {t : HasType d typeG2} (s : SimplyConnected t) : OnlyEven G := by
  apply even_of_fixed red s
  intro i _
  rw [typeG2_fundDegree,Int.even_iff]
  fin_cases i <;> decide

end
end PhaseTwo.ManuscriptDegrees
