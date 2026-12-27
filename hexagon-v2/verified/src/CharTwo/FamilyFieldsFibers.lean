import CharTwo.FamilyFieldsTotal
import CharTwo.BarFiberClosed
import CharTwo.DirectA

/-!
# All scheme fibers of the extended Rees family over arbitrary characteristic-two fields

Over every field `K` of characteristic two (without algebraic closure or perfection)
and every prime `P : PrimeSpectrum (Polynomial K)`:
* If `Polynomial.X ∈ P.asIdeal` (the special fiber at `0`), then `κ(P) ≃ₐ[K] K`
  and `Family.fiberAt G.tateRees P` is isomorphic over `K` to `G.FirstExt` and `G.H`.
* If `Polynomial.X ∉ P.asIdeal` (covering every nonzero closed prime `(f(t))` with
  arbitrary residue field `κ(P)` as well as the generic point `(0)` with `κ(0) = K(t)`),
  then `t` is invertible in `κ(P)` and
  `Family.fiberAt G.tateRees P ≃ₐ[κ(P)] (G.extendField κ(P)).T`.

Applying `Direct.theoremAFields` over `κ(P)` proves that every scheme fiber is a
finitely generated normal Gorenstein domain over its residue field `κ(P)`.
-/
namespace CharTwo.FamilyFields
noncomputable section
open AffineGroup Family Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

section ResidueField
variable {K : Type} [Field K]

/-- Every residue field of `Polynomial K` inherits characteristic two from `K`. -/
theorem residueField_charP [CharP K 2] (P : PrimeSpectrum (Polynomial K)) :
    CharP P.asIdeal.ResidueField 2 :=
  CharP.of_ringHom_of_ne_zero (algebraMap K P.asIdeal.ResidueField) 2 (by decide)

/-- A prime ideal of `Polynomial K` containing `X` equals `Ideal.span {X - C 0}`. -/
theorem asIdeal_eq_span_X {P : PrimeSpectrum (Polynomial K)} (hX : Polynomial.X ∈ P.asIdeal) :
    P.asIdeal = Ideal.span {Polynomial.X - Polynomial.C 0} := by
  have hmax : (Ideal.span {Polynomial.X - Polynomial.C (0 : K)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.prime_X_sub_C (0 : K)).irreducible
  have hle : Ideal.span {Polynomial.X - Polynomial.C (0 : K)} ≤ P.asIdeal := by
    rw [Ideal.span_singleton_le_iff_mem, map_zero, sub_zero]
    exact hX
  exact (hmax.eq_of_le P.isPrime.ne_top hle).symm

/-- When `X ∈ P.asIdeal`, the residue field `κ(P)` is `K`-isomorphic to `K`. -/
def residueAtZeroEquiv {P : PrimeSpectrum (Polynomial K)} (hX : Polynomial.X ∈ P.asIdeal) :
    P.asIdeal.ResidueField ≃ₐ[K] K := by
  letI : Algebra (Polynomial K) K := point (0 : K)
  letI : IsScalarTower K (Polynomial K) K :=
    IsScalarTower.of_algebraMap_eq fun c => (Polynomial.aeval_C (0 : K) c).symm
  exact (pointResidue P 0 (asIdeal_eq_span_X hX)).restrictScalars K

/-- When `X ∉ P.asIdeal`, the image of `X` in `κ(P)` is a unit. -/
theorem isUnit_X_residueField {P : PrimeSpectrum (Polynomial K)}
    (hX : Polynomial.X ∉ P.asIdeal) :
    IsUnit (algebraMap (Polynomial K) P.asIdeal.ResidueField Polynomial.X) :=
  isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp hX)

/-- For the generic point `⊥`, `X ∉ (⊥ : Ideal (Polynomial K))`. -/
theorem X_notMem_bot (K : Type) [Field K] :
    Polynomial.X ∉ (⊥ : Ideal (Polynomial K)) := by
  rw [Ideal.mem_bot]
  exact Polynomial.X_ne_zero

end ResidueField

section Fibers
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

/-- Away from `0` (`Polynomial.X ∉ P.asIdeal`), including every nonzero closed prime and
the generic point `(0)`, the scheme fiber is canonically `κ(P)`-isomorphic to
`(G.extendField κ(P)).T`. -/
def fiberAwayZeroEquiv {P : PrimeSpectrum (Polynomial K)}
    (hX : Polynomial.X ∉ P.asIdeal) :
    fiberAt G.tateRees P ≃ₐ[P.asIdeal.ResidueField]
      (G.extendField P.asIdeal.ResidueField).T :=
  (punctured K G.F P.asIdeal.ResidueField (isUnit_X_residueField hX)).symm.trans
    (G.extendT P.asIdeal.ResidueField)

variable [CharP K 2] [Algebra.FiniteType K A]

/-- At the origin (`Polynomial.X ∈ P.asIdeal`), the scheme fiber is `K`-isomorphic
to `G.FirstExt`. -/
def fiberAtZeroEquivFirstExt (red : G.Reductive) {P : PrimeSpectrum (Polynomial K)}
    (hX : Polynomial.X ∈ P.asIdeal) :
    fiberAt G.tateRees P ≃ₐ[K] G.FirstExt := by
  letI : Algebra (Polynomial K) K := point (0 : K)
  letI : IsScalarTower K (Polynomial K) K :=
    IsScalarTower.of_algebraMap_eq fun c => (Polynomial.aeval_C (0 : K) c).symm
  let e1 : fiberAt G.tateRees P ≃ₐ[Polynomial K] K ⊗[Polynomial K] G.tateRees :=
    Algebra.TensorProduct.congr (pointResidue P 0 (asIdeal_eq_span_X hX)) AlgEquiv.refl
  exact (e1.restrictScalars K).trans red.tateAtZero

/-- At the origin (`Polynomial.X ∈ P.asIdeal`), the scheme fiber is `K`-isomorphic
to `G.H`. -/
def fiberAtZeroEquivH (red : G.Reductive) {P : PrimeSpectrum (Polynomial K)}
    (hX : Polynomial.X ∈ P.asIdeal) :
    fiberAt G.tateRees P ≃ₐ[K] G.H :=
  (fiberAtZeroEquivFirstExt G red hX).trans G.barExt.symm

/-- Every scheme fiber `Family.fiberAt G.tateRees P` over EVERY prime
`P : PrimeSpectrum (Polynomial K)` and EVERY characteristic-two field `K` is a
finitely generated normal Gorenstein domain over its residue field `κ(P)`
(Theorem 11.1, all fibers). -/
theorem fiber_normalGorensteinDomain (red : G.Reductive) (P : PrimeSpectrum (Polynomial K)) :
    letI := residueField_charP P
    NormalGorensteinDomain P.asIdeal.ResidueField (fiberAt G.tateRees P) := by
  let := residueField_charP P
  by_cases hX : Polynomial.X ∈ P.asIdeal
  · have hK : RingConclusion K (fiberAt G.tateRees P) :=
      ringConclusion_of_algEquiv (fiberAtZeroEquivFirstExt G red hX)
        ((Direct.theoremAFields K).at_group G red).cohomology_ring.toRingConclusion
    let := hK.finite
    let : IsScalarTower K P.asIdeal.ResidueField (fiberAt G.tateRees P) :=
      IsScalarTower.of_algebraMap_eq fun c => by
        rw [IsScalarTower.algebraMap_apply K (Polynomial K) (fiberAt G.tateRees P),
          IsScalarTower.algebraMap_apply K (Polynomial K) P.asIdeal.ResidueField,
          IsScalarTower.algebraMap_apply (Polynomial K) P.asIdeal.ResidueField
            (fiberAt G.tateRees P)]
    have hfin : Algebra.FiniteType P.asIdeal.ResidueField (fiberAt G.tateRees P) :=
      Algebra.FiniteType.of_restrictScalars_finiteType K P.asIdeal.ResidueField
        (fiberAt G.tateRees P)
    exact (RingConclusion.mk hfin hK.domain hK.normal hK.gorenstein).localized
  · have hL : NormalGorensteinDomain P.asIdeal.ResidueField
        (G.extendField P.asIdeal.ResidueField).T :=
      ((Direct.theoremAFields P.asIdeal.ResidueField).at_group
        (G.extendField P.asIdeal.ResidueField)
        (red.extendField P.asIdeal.ResidueField)).tate_ring
    exact normalGorensteinDomain_of_algEquiv (fiberAwayZeroEquiv G hX) hL

end Fibers

end
end CharTwo.FamilyFields
