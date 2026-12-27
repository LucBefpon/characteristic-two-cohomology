import PhaseTwo.ManuscriptLateDiagramTemplate
import CharTwo.DegreeTableE6
import CharTwo.DegreeTableE7
import CharTwo.DegreeTableE8
import CharTwo.DegreeTableF4
import CharTwo.DegreeTableG2

/-! # Theorem 12.6, the five exceptional Cartan tables

The addresses below use the same ordering of the vertices as the
verified tables for the exceptional systems.
-/
namespace PhaseTwo.ManuscriptLate.Diagram
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.DegreeTable
open CharTwo.Extension.FaceData PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {s : Slope d} {p x y : Node d} {m n : ℕ}

def tableG2 : Table typeG2 ![3] ![1] where
  code := ![(0,1),(0,0)]
  valid := by decide
  separate := by decide
  origin := by decide
  all := by decide
  rows := by decide

def tableF4 : Table typeF4 ![1,2] ![1,2] where
  code := ![(0,1),(0,0),(1,1),(1,2)]
  valid := by decide
  separate := by decide
  origin := by decide
  all := by decide
  rows := by decide

def tableE6 : Table typeE6 ![1,1,1] ![1,2,2] where
  code := ![(1,2),(0,1),(1,1),(0,0),(2,1),(2,2)]
  valid := by decide
  separate := by decide
  origin := by decide
  all := by decide
  rows := by decide

def tableE7 : Table typeE7 ![1,1,1] ![1,2,3] where
  code := ![(1,2),(0,1),(1,1),(0,0),(2,1),(2,2),(2,3)]
  valid := by decide
  separate := by decide
  origin := by decide
  all := by decide
  rows := by decide

def tableE8 : Table typeE8 ![1,1,1] ![1,2,4] where
  code := ![(1,2),(0,1),(1,1),(0,0),(2,1),(2,2),(2,3),(2,4)]
  valid := by decide
  separate := by decide
  origin := by decide
  all := by decide
  rows := by decide

end
end PhaseTwo.ManuscriptLate.Diagram
