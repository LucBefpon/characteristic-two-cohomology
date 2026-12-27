import PhaseTwo.ManuscriptEarlyKoszulTwos
import PhaseTwo.ManuscriptEarlyKoszulLinearCup
import CharTwo.DegreeTableA
import CharTwo.DegreeTableB
import CharTwo.DegreeTableD
import CharTwo.DegreeTableG2

/-! # Corollary 11.2 in the five simply connected types -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] 
  [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ} {J : Finset F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Orbit PhaseTwo.ManuscriptLate.Generators
open CharTwo.Extension.OrbitGeometry CharTwo.Extension2C.PoincareOrbits
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines

variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {B : Type} [CommRing B] [Algebra K B] {Y : G.AlgebraAction B}
  {H : ℤ → B → Prop} {L : Regular.Grading (algebraMap K B) H}
open AddMonoidAlgebra
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension2C.PoincareAlgebra
open CharTwo.Vertex.Free CharTwo.Extension

variable [CharP K 2]
open CharTwo.DegreeTable
variable {T : CartanSystem n} {ht : HasType d T}

theorem Twos.koszul (h : Twos T) (red : G.Reductive) (sc : SimplyConnected ht) :
    HalvedKoszul G := halved_of_coordinates red (symmetric red sc) (h.degree red sc)

theorem sl3 (red : G.Reductive) (ht : HasType d (typeA 2)) (sc : SimplyConnected ht) :
    HalvedKoszul G := by
  refine Twos.koszul (T := typeA 2) ?_ red sc
  intro i
  simp only [typeA_fundDegree,typeA_opp]
  fin_cases i <;> decide

theorem sl4 (red : G.Reductive) (ht : HasType d (typeA 3)) (sc : SimplyConnected ht) :
    HalvedKoszul G := by
  refine Twos.koszul (T := typeA 3) ?_ red sc
  intro i
  simp only [typeA_fundDegree,typeA_opp]
  fin_cases i <;> decide

theorem spin7 (red : G.Reductive) (ht : HasType d (typeB 3)) (sc : SimplyConnected ht) :
    HalvedKoszul G := by
  refine Twos.koszul (T := typeB 3) ?_ red sc
  intro i
  rw [typeB_opp,ite_eq_left rfl,typeB_fundDegree]
  fin_cases i <;> decide

theorem spin8 (red : G.Reductive) (ht : HasType d (typeD 4 (by decide))) (sc : SimplyConnected ht) :
    HalvedKoszul G := by
  refine Twos.koszul (T := typeD 4 (by decide)) ?_ red sc
  intro i
  rw [(typeD_opp 4 (by decide)).2.1 ⟨2,rfl⟩,ite_eq_left rfl,typeD_fundDegree]
  fin_cases i <;> decide

theorem g2 (red : G.Reductive) (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    HalvedKoszul G := by
  refine Twos.koszul (T := typeG2) ?_ red sc
  intro i
  rw [typeG2_opp,ite_eq_left rfl,typeG2_fundDegree]
  fin_cases i <;> decide

end
end PhaseTwo.Manuscript.Koszul
