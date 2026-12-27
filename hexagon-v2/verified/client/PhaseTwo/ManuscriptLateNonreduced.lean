import PhaseTwo.ManuscriptLateOrthogonalTables
import PhaseTwo.ManuscriptLateClassicalG2

/-! # Theorem 12.6, all nonsymplectic simple Cartan systems

The vector representation excludes B and D directly. This gives
the simply connected base cases for the exceptional chart argument.
The result allows every central lattice and central torus.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.DegreeTable CharTwo.Extension.Rigidity
open Perpendicular
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : ℕ}

theorem no_B (hn : 3 ≤ n) : ¬ ReducedType K (typeB n) := by
  rintro ⟨A,_,_,_,G,F,d,hs,hc,⟨ht⟩,hr⟩
  obtain ⟨c,he⟩ := Orthogonal.chainB hn ht (ManuscriptNormal.coordinates hs hc d)
  obtain ⟨rank,hd⟩ := root_structure K G hs.reductive F d
  let := hs.reductive.domain
  exact c.B hs.reductive (rank.rootGroups hd)
    (Orthogonal.detected hs.reductive ht (Metric.oddRowsB hn)) he hr

theorem no_D (hn : 3 ≤ n) : ¬ ReducedType K (typeD n hn) := by
  rintro ⟨A,_,_,_,G,F,d,hs,hc,⟨ht⟩,hr⟩
  obtain ⟨c,he⟩ := Orthogonal.chainD hn ht (ManuscriptNormal.coordinates hs hc d)
  obtain ⟨rank,hd⟩ := root_structure K G hs.reductive F d
  let := hs.reductive.domain
  exact c.D hs.reductive (rank.rootGroups hd)
    (Orthogonal.detected hs.reductive ht (Metric.oddRowsD hn)) he hr

theorem nonreduced_other (red : G.Reductive) (ht : Metric.Other d) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧ ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  refine ⟨(Metric.other_nonreduced red ht).1,fun hr => ?_⟩
  cases ht with
  | A hn h => exact (Classical.nonreduced_A red hn h).2 hr
  | B hn h => exact no_B hn (to_cover red h hr)
  | D hn h => exact no_D hn (to_cover red h hr)
  | E6 h => exact (nonreduced_E6 red h).2 hr
  | E7 h => exact no_D (by decide) (E7_to_D6 red h hr)
  | E8 h => exact no_D (by decide) (E8_to_D6 red h hr)
  | F4 h => exact no_B (by decide) (F4_to_B3 red h hr)
  | G2 h => exact (Classical.nonreduced_G2 red h).2 hr

end
end PhaseTwo.ManuscriptLate
