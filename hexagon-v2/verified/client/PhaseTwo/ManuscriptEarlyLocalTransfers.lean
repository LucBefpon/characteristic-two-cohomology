import PhaseTwo.ManuscriptEarlyLocalArrows
import PhaseTwo.ManuscriptEarlyLocalHomology
import PhaseTwo.ManuscriptEarlyLocalSchemeJet

/-! # Three pointed maps from the same scaled pullback -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Scaled
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {D : Differential K A} {E : Differential K B} (s : Scaled D E)
    {x : A →ₐ[K] K} {y : B →ₐ[K] K} {hx : ∀ a, x (D.d a) = 0} {hy : ∀ b, y (E.d b) = 0}

def zeroArrow (h : y.comp s.f = x) (hf : JetAt s.f y) (hu : y s.u ≠ 0) :
    Arrow (zeroAt D x hx) (zeroAt E y hy) :=
  ⟨s.onZero,by subst x; exact s.onZero_point _ _,s.zero_jet _ _ hf hu⟩

def coneArrow (h : y.comp s.f = x) (hf : JetAt s.f y) (hu : y s.u ≠ 0) :
    Arrow (coneAt D x hx) (coneAt E y hy) :=
  ⟨s.onCone,by subst x; exact s.onCone_point _ _,s.cone_jet _ _ hf hu⟩

def cohomArrow (h : y.comp s.f = x) (hf : JetAt s.f y) (hu : y s.u ≠ 0) :
    Arrow (D.descend x hx) (E.descend y hy) :=
  ⟨s.onH,by subst x; exact s.onH_point _ _,s.homology_jet _ _ hf hu⟩

end Scaled

end
end PhaseTwo.Manuscript.Local
