import SchemeMarkedGraded
import SchemeMarkedSpectrum
import PhaseTwo.CHilbert

/-!
# Theorem C on the actual local rings of corresponding closed points

Only the group prime is required to be closed. The matching hypothesis uses
the original ambient homeomorphism, with no extra orbit witnesses or marks.
-/
namespace SchemeMarked
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Cone
open IsLocalRing Module Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- The unique homeomorphism on the closures over the ambient matching. -/
theorem closure_homeomorphism (red : G.Reductive) (x : Null G) :
    ∃! H : PrimeSpectrum (GroupCoord red x) ≃ₜ PrimeSpectrum (Coord x.property),
      ∀ P, psiSpec red (PhaseTwo.splitting red)
          (PrimeSpectrum.comap (groupRes red x).toRingHom P) =
        PrimeSpectrum.comap (quotient x.property).toRingHom (H P) := by
  obtain ⟨e, he, _⟩ := unique_restriction red x
  refine ⟨pairSpec e, pairSpec_ambient he, ?_⟩
  intro H hH
  exact Homeomorph.ext fun P => ((ambient_iff_pairSpec he P (H P)).mp (hH P)).symm

/-- A transparent abbreviation for the local cone formula. It expands to the
release comparison on the maximal ideals, together with the explicit maps. -/
abbrev LocalCones (K R S : Type) [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [IsLocalRing R] [IsLocalRing S] : Prop :=
  let m := maximalIdeal R
  let n := maximalIdeal S
  ∃ (u : Tangent m →ₐ[K] Tangent n) (h : Comparison u),
    (∀ a, u a = 0 ↔ a ^ 2 = 0) ∧ Function.Bijective (h.onPiece 1) ∧
    (∀ q, h.iso '' (Ideal.Quotient.mk (nilradical (Tangent m)) ''
      (piece K m q : Set (Tangent m))) = (piece K n q : Set (Tangent n))) ∧
    ∃ e : CotangentSpace R ≃ₗ[K] CotangentSpace S,
      ∀ z, h.onPiece 1 (cotangentPiece K m z) = cotangentPiece K n (e z)

omit [CharP K 2] [IsAlgClosed K] in
theorem localCones_of_comparison {R S : Type} [CommRing R] [CommRing S] [Algebra K R]
    [Algebra K S] {c : R →ₐ[K] K} {l : S →ₐ[K] K}
    {u : Tangent (RingHom.ker c) →ₐ[K] Tangent (RingHom.ker l)}
    (h : Comparison u) (hb : Function.Bijective (h.onPiece 1)) :
    LocalCones K (Stalk c) (Stalk l) :=
  let H := localized_comparison h
  ⟨localized u, H, H.zero, localized_linear h hb, H.homogeneous,
    comparisonLinear h hb, localized_first h hb⟩

/-- Compare the genuine m-adic cones of the local rings. In addition to
the reduced graded isomorphism we retain the degree-one map before reduction,
its action on local cotangent classes and the local Hilbert–Samuel formula. -/
theorem theoremC_closed (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (GroupCoord red x)) (Q : PrimeSpectrum (Coord x.property))
    (hc : IsClosed ({P} : Set (PrimeSpectrum (GroupCoord red x))))
    (hp : psiSpec red (PhaseTwo.splitting red) (PrimeSpectrum.comap (groupRes red x).toRingHom P) =
      PrimeSpectrum.comap (quotient x.property).toRingHom Q) :
    let R := Localization.AtPrime P.asIdeal
    let S := Localization.AtPrime Q.asIdeal
    let m := maximalIdeal R
    let n := maximalIdeal S
    IsClosed ({Q} : Set (PrimeSpectrum (Coord x.property))) ∧
    IsNoetherianRing R ∧ IsNoetherianRing S ∧
    finrank (ResidueField R) (CotangentSpace R) = finrank (ResidueField S) (CotangentSpace S) ∧
    m.spanFinrank = n.spanFinrank ∧
    LocalCones K R S ∧
    (∀ q, localLength Q.asIdeal q ≤ localLength P.asIdeal q ∧ localLength P.asIdeal q ≠ ⊤) ∧
    ∃ (d e : ℕ) (p r : ℚ[X]),
      IsLengthPolynomial P.asIdeal p ∧ IsLengthPolynomial Q.asIdeal r ∧
      ringKrullDim R = ↑d ∧ ringKrullDim S = ↑d ∧
      p.natDegree = d ∧ r.natDegree = d ∧
      0 < e ∧ (d.factorial : ℚ) * p.leadingCoeff = (e : ℚ) ∧
      (d.factorial : ℚ) * r.leadingCoeff = (e : ℚ) := by
  obtain ⟨c, l, x₀, rfl, rfl, h₀, hl⟩ := recover_marks red x P Q hc hp
  let := group_finite red x
  let := lie_finite red x
  let := Algebra.FiniteType.isNoetherianRing K (GroupCoord red x)
  let := Algebra.FiniteType.isNoetherianRing K (Coord x.property)
  obtain ⟨_, u, h, _, hb, _⟩ := PhaseTwo.theoremC_graded h₀ hl
  have hd := (PhaseTwo.Slice.comparison h₀ hl).dimension
  obtain ⟨hlen, d, e, p, r, hp', hr, hd₁, hd₂, hp₁, hr₁, hpos, hp₂, hr₂, _⟩ :=
    PhaseTwo.theoremC_hilbert h₀ hl
  exact ⟨primeOf_closed l, inferInstance, inferInstance,
    (tangent_dimension c).symm.trans (hd.trans (tangent_dimension l)),
    (tangent_generators c).symm.trans (hd.trans (tangent_generators l)),
    localCones_of_comparison h hb,
    hlen, d, e, p, r, hp', hr, hd₁, hd₂, hp₁, hr₁, hpos, hp₂, hr₂⟩

end
end SchemeMarked

#print axioms SchemeMarked.closure_homeomorphism
#print axioms SchemeMarked.theoremC_closed
