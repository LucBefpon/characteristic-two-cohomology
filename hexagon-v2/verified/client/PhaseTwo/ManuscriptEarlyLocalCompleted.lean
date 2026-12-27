import PhaseTwo.ManuscriptEarlyLocalModelAt
import PhaseTwo.ManuscriptEarlyLocalCertified
import PhaseTwo.ManuscriptEarlyLocalLocalized

/-! # The two completed local rings in Proposition 4.3 with the evaluation square -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Slice
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep Germ Stabilization CharTwo.Local.Pairs MvPolynomial

variable {W J : Type} [AddCommGroup W] [Module K W] [Fintype J]
  [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {y : G.lie}
  {hy : G.rsq y = 0} {P : Law K W J}

open PhaseTwo.OrbitFieldGradedLocal
variable (m : Models hy P)

def coneMap : Arrow (mark hy) (Multiplicity.origin (base P) (rank y)) := m.cone

/-- The ideals defining the completions are precisely the kernels of the marks.
`Formal.localIso` identifies these completions with those after localization. -/
def completedCone :
    completion (K := K) (B := G.Cone) (mark hy) ≃ₐ[K] MvPowerSeries (Fin (rank y)) (completion (base P)) :=
  Formal.chart (coneMap m)

def completedCohom := Formal.chart (K := K) (A := G.H) (S := P.D.H) (barMap m)

/-- Applying `Formal.Square.completed` gives the evaluation formula on all power series. -/
def completed_evaluation :
    Formal.Square (K := K) (A := G.H) (B := G.Cone) (x := markH hy) (y := mark hy)
      (f := G.evalH) (w := base P)
      (S := P.D.H) (R := P.D.Cone) (e := P.D.eval) (z := baseH P)
      rfl (base_eval P) (rank y) where
  u := barMap m
  v := m.cone
  eval := barMap_eval m

end Slice

end
end PhaseTwo.Manuscript.Local
