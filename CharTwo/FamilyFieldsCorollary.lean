import CharTwo.FamilyFieldsFibers
import CharTwo.DerivedScalar
import CharTwo.SymbolSL
import Mathlib.Data.ZMod.Basic

/-!
# Arbitrary-field Corollary 11.2 (`cor:strong`) and imperfect-field witness

Over EVERY field `K` of characteristic two (without algebraic closure or
perfection) and EVERY finite-type connected reductive `G : AffineGroup K A`,
the rings `G.H`, `G.FirstExt`, `G.T`, `G.tateRees`, `G.relativeComplex.H`,
and EVERY scheme fiber `Family.fiberAt G.tateRees P` (`P : PrimeSpectrum (Polynomial K)`)
satisfy the splitting condition `SplittingDomain` ("very strong `F`-regularity").

We also instantiate Theorem 11.1 and Corollary 11.2 concretely on `SL₂` over the
imperfect characteristic-two field `𝔽₂(t) = FractionRing (Polynomial (ZMod 2))`
to certify non-vacuity over imperfect ground fields.
-/
namespace CharTwo.FamilyFields
noncomputable section
open AffineGroup Family
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

section ArbitraryField
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (G : AffineGroup K A)
attribute [local instance] AffineGroup.finite_first AffineGroup.finite_dist

/-- Over every characteristic-two field `K`, `G.FirstExt` satisfies `SplittingDomain`. -/
theorem firstExt_splittingDomain (red : G.Reductive) : SplittingDomain G.FirstExt := by
  let L := AlgebraicClosure K
  have hL : (G.extendField L).Reductive := red.extendField L
  have hs : SplittingDomain (G.extendField L).FirstExt :=
    SplittingDomain.of_stronglyFRegular (strongRings L (G.extendField L) hL).1.2
  exact hs.descend (G.extendExt L)

/-- Over every characteristic-two field `K`, `G.H` satisfies `SplittingDomain`. -/
theorem cup_splittingDomain (red : G.Reductive) : SplittingDomain G.H :=
  (firstExt_splittingDomain G red).of_equiv G.barExt.toRingEquiv

/-- Over every characteristic-two field `K`, `G.T` satisfies `SplittingDomain`. -/
theorem tate_splittingDomain (red : G.Reductive) : SplittingDomain G.T := by
  let L := AlgebraicClosure K
  have hL : (G.extendField L).Reductive := red.extendField L
  have hs : SplittingDomain (G.extendField L).T :=
    SplittingDomain.of_stronglyFRegular (strongRings L (G.extendField L) hL).2.1.2
  exact hs.descend (G.extendT L)

/-- Over every characteristic-two field `K`, `G.tateRees` satisfies `SplittingDomain`. -/
theorem tateRees_splittingDomain (red : G.Reductive) : SplittingDomain G.tateRees := by
  let L := AlgebraicClosure K
  have hL : (G.extendField L).Reductive := red.extendField L
  have hs : SplittingDomain (G.extendField L).tateRees :=
    SplittingDomain.of_stronglyFRegular (strongRings L (G.extendField L) hL).2.2.1.2
  exact hs.descend (extendTateRees G L)

/-- Over every characteristic-two field `K`, `G.relativeComplex.H` satisfies `SplittingDomain`. -/
theorem relativeHomology_splittingDomain (red : G.Reductive) :
    letI : CommRing G.relativeComplex.H := Reductive.relativeRing G.relativeComplex
    SplittingDomain G.relativeComplex.H := by
  let : CommRing G.relativeComplex.H := Reductive.relativeRing G.relativeComplex
  exact (tateRees_splittingDomain G red).of_equiv red.relativeComparison.toRingEquiv

/-- Over every characteristic-two field `K` and EVERY prime
`P : PrimeSpectrum (Polynomial K)`, the scheme fiber `Family.fiberAt G.tateRees P`
satisfies `SplittingDomain`. -/
theorem fiber_splittingDomain (red : G.Reductive) (P : PrimeSpectrum (Polynomial K)) :
    SplittingDomain (fiberAt G.tateRees P) := by
  by_cases hX : Polynomial.X ∈ P.asIdeal
  · exact (firstExt_splittingDomain G red).of_equiv (fiberAtZeroEquivFirstExt G red hX).toRingEquiv
  · let := residueField_charP P
    exact (tate_splittingDomain (G.extendField P.asIdeal.ResidueField)
      (red.extendField P.asIdeal.ResidueField)).of_equiv (fiberAwayZeroEquiv G hX).toRingEquiv

/-- Bundled arbitrary-field splitting corollary (Corollary 11.2, first sentence). -/
structure ArbitraryFieldSplitting : Prop where
  cup : SplittingDomain G.H
  ext : SplittingDomain G.FirstExt
  tate : SplittingDomain G.T
  family : SplittingDomain G.tateRees
  fibers : ∀ P : PrimeSpectrum (Polynomial K), SplittingDomain (fiberAt G.tateRees P)

theorem arbitraryFieldSplitting (red : G.Reductive) : ArbitraryFieldSplitting G :=
  ⟨cup_splittingDomain G red, firstExt_splittingDomain G red,
    tate_splittingDomain G red, tateRees_splittingDomain G red,
    fiber_splittingDomain G red⟩

end ArbitraryField

section ImperfectWitness

/-- The imperfect characteristic-two function field `𝔽₂(t)`. -/
abbrev ImperfectF2 : Type := FractionRing (Polynomial (ZMod 2))

theorem imperfectF2_charP : CharP ImperfectF2 2 :=
  CharP.of_ringHom_of_ne_zero
    ((algebraMap (Polynomial (ZMod 2)) ImperfectF2).comp Polynomial.C) 2 (by decide)

/-- The indeterminate `t ∈ 𝔽₂(t)` is not a square in `𝔽₂(t)`, witnessing imperfection. -/
theorem imperfectF2_not_square :
    ¬ ∃ y : ImperfectF2, y ^ 2 = algebraMap (Polynomial (ZMod 2)) ImperfectF2 Polynomial.X := by
  rintro ⟨y, hy⟩
  obtain ⟨p, q, hq, hdiv⟩ := IsFractionRing.div_surjective (Polynomial (ZMod 2)) y
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  let ι := algebraMap (Polynomial (ZMod 2)) ImperfectF2
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial (ZMod 2)) ImperfectF2
  have hιq : ι q ≠ 0 := (map_ne_zero_iff ι hι).mpr hq0
  have heq : p ^ 2 = Polynomial.X * q ^ 2 := by
    apply hι
    rw [map_mul, map_pow, map_pow]
    have hsq : ι p ^ 2 / ι q ^ 2 = ι Polynomial.X := by
      rw [← div_pow, hdiv, hy]
    exact (div_eq_iff (pow_ne_zero 2 hιq)).mp hsq
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp, zero_pow (by decide : 2 ≠ 0)] at heq
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq0) heq.symm
  have hdeg := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

/-- Concrete non-vacuity over the imperfect characteristic-two field `𝔽₂(t)`:
`SL₂` over `𝔽₂(t)` is noncommutative, reductive, and satisfies both the arbitrary-field
Theorem 11.1 (total ring and all scheme fibers are normal Gorenstein domains) and
Corollary 11.2 (`SplittingDomain` for `H`, `FirstExt`, `T`, `tateRees`, and all fibers). -/
theorem sl2_imperfectF2_witness :
    letI := imperfectF2_charP
    (∃ x : ImperfectF2, ¬ ∃ y : ImperfectF2, y ^ 2 = x) ∧
    (∃ x y : (SL2.group ImperfectF2).Point ImperfectF2, x * y ≠ y * x) ∧
    NormalGorensteinDomain ImperfectF2 (SL2.group ImperfectF2).tateRees ∧
    (∀ P : PrimeSpectrum (Polynomial ImperfectF2),
      letI := residueField_charP P
      NormalGorensteinDomain P.asIdeal.ResidueField
        (fiberAt (SL2.group ImperfectF2).tateRees P)) ∧
    ArbitraryFieldSplitting (SL2.group ImperfectF2) := by
  let := imperfectF2_charP
  have hred := SL2.reductive ImperfectF2
  exact ⟨⟨algebraMap (Polynomial (ZMod 2)) ImperfectF2 Polynomial.X, imperfectF2_not_square⟩,
    SL2.noncommutative ImperfectF2,
    tateRees_normalGorensteinDomain (SL2.group ImperfectF2) hred,
    fiber_normalGorensteinDomain (SL2.group ImperfectF2) hred,
    arbitraryFieldSplitting (SL2.group ImperfectF2) hred⟩

end ImperfectWitness

end
end CharTwo.FamilyFields
