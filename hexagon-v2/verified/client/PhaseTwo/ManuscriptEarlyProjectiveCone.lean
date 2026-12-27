import PhaseTwo.ManuscriptEarlyProjectiveLie
import PhaseTwo.ManuscriptEarlyProjectiveQuotient
import PhaseTwo.ManuscriptLatePGL4Cone

/-! # The G₂ and PGL₄ reduced restricted nullcones in Example 11.5 -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

open CharTwo.G2SL4 PhaseTwo.ManuscriptLate PhaseTwo.ManuscriptLate.PGLFour
variable (K) [CharP K 2]

open CharTwo.DegreeTable CharTwo.G2SL4.RestrictedLie

def matrixCone : (group K).Cone ≃ₐ[K] PGLFour.Cone K :=
  (groupPolyConeEquiv (group K)).symm.trans
    (equivPullCone (lieIso K) (basis K) (group K).lieBasis)

variable {K} [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Coordinate ring version of the isomorphism of reduced nullcones. -/
def example11_5 (red : G.Reductive) (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    (group K).Cone ≃ₐ[K] G.Cone :=
  (matrixCone K).trans (g2ConeEquiv red ht sc)

end
end PhaseTwo.Manuscript.Projective
