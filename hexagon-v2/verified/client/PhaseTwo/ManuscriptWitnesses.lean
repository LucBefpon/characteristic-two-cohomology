import PhaseTwo.ManuscriptC
import PhaseTwo.ManuscriptAB

/-!
# Two explicit comparisons for the combined statement

The Levi test can be read on the centralizer of a torus. The isomorphism
of reduced tangent cones is graded and the multiplicity comparison uses
the leading terms of the actual local length polynomials.
-/
namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.Symbol
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension.FaceData
open Orbit _root_.PhaseTwo.Span Multiplicity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1050000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

def LeviTests (G : AffineGroup K A) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
      {L : AffineGroup K B} (ι : L.Hom G),
    (ABComplement.Geometric ι ↔ L.Reductive ∧ IsLevi (ι.scalarExtension (AlgebraicClosure K))) ∧
    (ABComplement.Geometric ι ↔ ∃ (s : ℕ) (T : (G.extendField (AlgebraicClosure K)).Torus s),
      ABReview.IsCentralizer (ι.scalarExtension (AlgebraicClosure K)) (Hull.incl T.τ.range))

theorem leviTests (red : G.Reductive) : LeviTests G :=
  fun _ => ⟨geometric_levi red,geometric_torus red⟩

variable [IsAlgClosed K]

structure LocalComparison (red : G.Reductive) (x : Null G)
    (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K) : Prop where
  graded :
    let m := RingHom.ker c
    let n := RingHom.ker l
    IsReduced (Multiplicity.Tangent n) ∧
    ∃ (u : Multiplicity.Tangent m →ₐ[K] Multiplicity.Tangent n) (h : Cone.Comparison u),
      (∀ a, u a = 0 ↔ a^2 = 0) ∧ Function.Bijective (h.onPiece 1) ∧
      ∀ q, h.iso '' (Ideal.Quotient.mk (nilradical (Multiplicity.Tangent m)) ''
        (piece K m q : Set (Multiplicity.Tangent m))) = (piece K n q : Set (Multiplicity.Tangent n))
  samuel :
    let m := RingHom.ker c
    let n := RingHom.ker l
    letI : m.IsPrime := RingHom.ker_isPrime _
    letI : n.IsPrime := RingHom.ker_isPrime _
    ∃ (d e : ℕ) (p r : ℚ[X]),
      IsLengthPolynomial m p ∧ IsLengthPolynomial n r ∧
      ringKrullDim (Localization.AtPrime m) = ↑d ∧
      ringKrullDim (Localization.AtPrime n) = ↑d ∧
      p.natDegree = d ∧ r.natDegree = d ∧
      0 < e ∧ (d.factorial : ℚ) * p.leadingCoeff = (e : ℚ) ∧
      (d.factorial : ℚ) * r.leadingCoeff = (e : ℚ) ∧
      multiplicity K m = e ∧ multiplicity K n = e

def AllLocal (red : G.Reductive) : Prop :=
  ∀ (x x₀ : Null G) (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K),
    c.comp (groupRestrict red x) = (expPoint red x₀).val.eval →
    l.comp (lieRestrict x) = G.model.atVector x₀.val → LocalComparison red x c l

theorem allLocal (red : G.Reductive) : AllLocal red := by
  intro x x₀ c l hc hl
  obtain ⟨hr,u,h,hk,hb,hg,_⟩ := theoremC_graded hc hl
  exact ⟨⟨hr,u,h,hk,hb,hg⟩,(theoremC_hilbert hc hl).2⟩

end
end PhaseTwo.Manuscript
