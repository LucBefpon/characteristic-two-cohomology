import TargetBridgeSpace
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
Use only an affine spectrum and the localization test on actual germs.
In particular, bijectivity on sections, basic-open sections, integrality
of the affine algebra, and its normality are not part of the chart data.
-/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K Y R : Type} [Field K] [TopologicalSpace Y] [CommRing R] [Algebra K R]

structure Chart (P : LRS K Y) (R : Type) [CommRing R] [Algebra K R] (U : Opens Y) where
  spec : U ≃ₜ PrimeSpectrum R
  coord : R →ₐ[K] P.obj U
  loc : ∀ x : U,
    letI := ((P.germ x.property).comp coord).toRingHom.toAlgebra
    IsLocalization.AtPrime (P.stalk x.val) (spec x).asIdeal

namespace Chart
variable {P : LRS K Y} {U : Opens Y} (c : Chart P R U)

def eval (x : U) : R →ₐ[K] P.stalk x.val := (P.germ x.property).comp c.coord

theorem unit (x : U) (r : R) : IsUnit (c.eval x r) ↔ r ∉ (c.spec x).asIdeal := by
  let := (c.eval x).toRingHom.toAlgebra
  let : IsLocalization.AtPrime (P.stalk x.val) (c.spec x).asIdeal := c.loc x
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ (c.spec x).asIdeal r

theorem present (x : U) (s : P.stalk x.val) :
    ∃ a b : R, b ∉ (c.spec x).asIdeal ∧ s * c.eval x b = c.eval x a := by
  let := (c.eval x).toRingHom.toAlgebra
  let : IsLocalization.AtPrime (P.stalk x.val) (c.spec x).asIdeal := c.loc x
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (c.spec x).asIdeal.primeCompl s
  exact ⟨a, b.val, b.property, e⟩

def atPrime (p : PrimeSpectrum R) :
    Localization.AtPrime p.asIdeal ≃ₐ[K] P.stalk (c.spec.symm p).val := by
  let x := c.spec.symm p
  let := (c.eval x).toRingHom.toAlgebra
  letI : IsScalarTower K R (P.stalk x.val) :=
    IsScalarTower.of_algebraMap_eq fun k => ((c.eval x).commutes k).symm
  letI : IsLocalization.AtPrime (P.stalk x.val) p.asIdeal := by
    have h : IsLocalization.AtPrime (P.stalk x.val) (c.spec x).asIdeal := c.loc x
    rwa [show c.spec x = p from c.spec.apply_symm_apply p] at h
  exact (IsLocalization.algEquiv p.asIdeal.primeCompl _ (P.stalk x.val)).restrictScalars K

variable [∀ y, IsReduced (P.stalk y)]

include c in
theorem reduced : IsReduced R := by
  constructor
  intro r hr
  apply eq_zero_of_localization
  intro I hm
  let p : PrimeSpectrum R := ⟨I, hm.isPrime⟩
  let e := c.atPrime p
  apply e.injective
  rw [map_zero]
  exact ((hr.map (algebraMap R (Localization.AtPrime I))).map e.toRingEquiv.toRingHom).eq_zero

include c in
theorem domain [PreirreducibleSpace Y] (hu : (U : Set Y).Nonempty) : IsDomain R := by
  let : Nonempty U := ⟨⟨hu.choose, hu.choose_spec⟩⟩
  let : IrreducibleSpace U := {
    toNonempty := inferInstance
    toPreirreducibleSpace := U.isOpenEmbedding'.preirreducibleSpace }
  have hp := irreducibleSpace_iff_isPrime_nilradical.mp
    (c.spec.surjective.irreducibleSpace c.spec.continuous)
  let := c.reduced
  rw [nilradical_eq_zero] at hp
  let : Nontrivial R := ⟨1, 0, fun e => hp.one_notMem (Ideal.mem_bot.mpr e)⟩
  let : NoZeroDivisors R := ⟨fun {_ _} h => hp.mem_or_mem h⟩
  exact NoZeroDivisors.to_isDomain R

omit [∀ y, IsReduced (P.stalk y)] in
include c in
theorem normal [IsDomain R] [∀ y, IsIntegrallyClosed (P.stalk y)] : IsIntegrallyClosed R := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro I _ hm
  exact IsIntegrallyClosed.of_equiv (c.atPrime ⟨I, hm.isPrime⟩).symm.toRingEquiv

#print axioms atPrime
#print axioms domain
#print axioms normal

end Chart
end
end TargetBridge
