import RatComparison
import RatRestrict

/-!
# Theorem A: from a universal derived functor of rational invariants to FirstExt

The canonical specialization below takes no resolution, no universal
property and no comparison as a hypothesis.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup Bar.Resolution
open scoped DirectSum
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

section Finite
variable (G : AffineGroup K A) [Module.Finite K A]

/-- Apply the constructed universal delta-functor to the trivial module. -/
abbrev H (q : ℕ) := (derived G).V q (unitRep G)

def trivialResolution : RationalTerms G := IRes.trivialTerms (resolve (unitRep G))

def oneClass : H G 0 :=
  degreeZero (unitRep G) ⟨generator (Dual.augmentation G), unit_fixed G _⟩

def cup [CharP K 2] {p q : ℕ} (x : H G p) (y : H G q) : H G (p+q) :=
  TermsFixed.cup (trivialResolution G) (p := p) (q := q) x y

end Finite

namespace First
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  (G : AffineGroup K A) {L : AffineGroup K B}
attribute [local instance] finite_first finite_dist
variable {p q : ℕ}

/-- The actual degreewise comparison of universal derived invariants
with the summands appearing in Theorem A. -/
def comparison (n : ℕ) : H G.firstGroup n ≃ₗ[K] G.FirstExtq n :=
  toFirst G (trivialResolution G.firstGroup) n

theorem comparison_unit : (comparison G 0 (oneClass G.firstGroup)).val = 1 :=
  toFirst_unit G (trivialResolution G.firstGroup)

theorem comparison_cup (x : H G.firstGroup p) (y : H G.firstGroup q) :
    (comparison G (p+q) (cup G.firstGroup x y)).val =
      (comparison G p x).val * (comparison G q y).val :=
  toFirst_cup G (trivialResolution G.firstGroup) (p := p) (q := q) x y

/-- Any other universal extension with its own normalized degree-zero
isomorphism identifies canonically with the very same pieces. -/
def external (T : Delta G.firstGroup) (d : T.AtZero) (h : T.Universal) (n : ℕ) :
    T.V n (unitRep G.firstGroup) ≃ₗ[K] G.FirstExtq n :=
  (d.equivAt (Delta.invZero G.firstGroup) h (derived_universal G.firstGroup)
    n (unitRep G.firstGroup)).trans (comparison G n)

theorem external_unit (T : Delta G.firstGroup) (d : T.AtZero) (h : T.Universal) :
    (external G T d h 0 (d.equiv (unitRep G.firstGroup)
      ⟨generator G.aug, unit_fixed G.firstGroup _⟩)).val = 1 :=
  (congrArg (fun x => (comparison G 0 x).val)
    (d.comparison_fixed (Delta.invZero G.firstGroup) h (unitRep G.firstGroup)
      ⟨generator G.aug, unit_fixed G.firstGroup _⟩)).trans (comparison_unit G)

/-- Sums here are finite-support sums, with no completion. -/
def comparisonSum : (⨁ n, H G.firstGroup n) ≃ₗ[K] G.FirstExt :=
  (DirectSum.congrLinearEquiv (comparison G)).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap G.FirstExtq)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        G.firstExt_independent G.firstExt_exhaustive))

def summand (n : ℕ) : H G.firstGroup n →ₗ[K] (⨁ n, H G.firstGroup n) :=
  DirectSum.lof K ℕ (H G.firstGroup) n

theorem comparisonSum_apply (n : ℕ) (x : H G.firstGroup n) :
    comparisonSum G (summand G n x) = (comparison G n x).val := by
  change DirectSum.coeLinearMap G.FirstExtq
    (DirectSum.lmap (fun n => (comparison G n).toLinearMap)
      (DirectSum.lof K ℕ (H G.firstGroup) n x)) = _
  exact (congrArg (DirectSum.coeLinearMap G.FirstExtq)
    (DirectSum.lmap_lof (fun i => (comparison G i).toLinearMap) n x)).trans
      (DirectSum.coeLinearMap_lof G.FirstExtq n (comparison G n x))

theorem comparisonSum_cup (x : H G.firstGroup p) (y : H G.firstGroup q) :
    comparisonSum G (summand G (p+q) (cup G.firstGroup x y)) =
      comparisonSum G (summand G p x) * comparisonSum G (summand G q y) :=
  (comparisonSum_apply G _ _).trans ((comparison_cup G x y).trans
    (congrArg₂ (· * ·) (comparisonSum_apply G p x) (comparisonSum_apply G q y)).symm)

theorem arbitrary_restriction (φ : L.Hom G)
    (u : Over φ.first (trivialResolution G.firstGroup) (trivialResolution L.firstGroup))
    (n : ℕ) (x : H G.firstGroup n) :
    φ.pullExt (comparison G n x).val = (comparison L n (u.invMap.onH n x)).val :=
  toFirst_restrict φ _ _ u n x

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.First.comparison
#print axioms CharTwo.RatCoh.First.comparison_cup
#print axioms CharTwo.RatCoh.First.comparison_unit
#print axioms CharTwo.RatCoh.First.external
#print axioms CharTwo.RatCoh.First.comparisonSum
#print axioms CharTwo.RatCoh.First.comparisonSum_cup
#print axioms CharTwo.RatCoh.First.arbitrary_restriction
