import CharTwo.FamilyPunctured
import CharTwo.FamilyZeroTensors

/-!
# The Laurent algebra is a localization of relative homology

This records the localization structure itself, as well as the exact
image and the formula on cycles. The map into the Laurent algebra is
determined on all coefficients.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Family Symbol Frontier.Tate
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]


variable {G : AffineGroup K A} [Algebra.FiniteType K A]

namespace Reductive
variable (h : G.Reductive)


def localizationMap : G.relativeComplex.H →+* LaurentPolynomial G.T :=
  (Rees K G.F).val.toRingHom.comp h.relativeComparison.toRingHom

theorem localizationMap_injective : Function.Injective h.localizationMap :=
  Subtype.val_injective.comp h.relativeComparison.injective

theorem localizationMap_range :
    Set.range h.localizationMap = (Rees K G.F : Set (LaurentPolynomial G.T)) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (h.relativeComparison x).property
  · intro hy
    obtain ⟨x,hx⟩ := h.relativeComparison.surjective ⟨y,hy⟩
    exact ⟨x,congrArg Subtype.val hx⟩

theorem localizationMap_cls (z : G.relativeComplex.cycles) (i : ℤ) :
    (h.localizationMap (G.relativeComplex.cls z)).coeff i =
      Symbol.cls G.σ.toRingHom (G.cycleCoefficient z i) :=
  h.relativeComparison_class z i

theorem localizationMap_unique (f : G.relativeComplex.H →+* LaurentPolynomial G.T)
    (hf : ∀ (z : G.relativeComplex.cycles) (i : ℤ), (f (G.relativeComplex.cls z)).coeff i =
      Symbol.cls G.σ.toRingHom (G.cycleCoefficient z i)) : f = h.localizationMap := by
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := G.relativeComplex.onto x
  apply AddMonoidAlgebra.ext
  ext i
  rw [hf,localizationMap_cls]

theorem localizationMap_t :
    h.localizationMap (algebraMap (Polynomial K) G.relativeComplex.H Polynomial.X) =
      (t K G.F).val := by
  change (h.relativeComparison (algebraMap (Polynomial K) G.relativeComplex.H Polynomial.X)).val = _
  rw [AlgEquiv.commutes,parameter_X]

abbrev relativeRing {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] {u : R}
    (D : Periodic R P u) : CommRing D.H := inferInstance

local instance : CommRing G.relativeComplex.H := relativeRing G.relativeComplex

abbrev polynomialRing (R : Type*) [CommRing R] : CommRing (LaurentPolynomial R) := inferInstance

local instance : CommRing (LaurentPolynomial G.T) := polynomialRing G.T

theorem localizationMap_away :
    letI : Algebra G.relativeComplex.H (LaurentPolynomial G.T) := RingHom.toAlgebra'
      (R := G.relativeComplex.H) (S := LaurentPolynomial G.T) h.localizationMap (fun x y => mul_comm (h.localizationMap x) y)
    IsLocalization.Away (algebraMap (Polynomial K) G.relativeComplex.H Polynomial.X)
      (LaurentPolynomial G.T) := by
  let : Algebra G.relativeComplex.H (LaurentPolynomial G.T) := RingHom.toAlgebra'
      (R := G.relativeComplex.H) (S := LaurentPolynomial G.T) h.localizationMap (fun x y => mul_comm (h.localizationMap x) y)
  apply IsLocalization.Away.mk
  · exact h.localizationMap_t.symm ▸ parameter_unit K G.F
  · intro x
    obtain ⟨n,y,he⟩ := clear_denominator K G.F x
    obtain ⟨a,rfl⟩ := h.relativeComparison.surjective y
    refine ⟨n,a,?_⟩
    change x * h.localizationMap _ ^ n = h.localizationMap a
    rw [localizationMap_t]
    exact he
  · intro x y he
    exact ⟨0,congrArg (fun a => (algebraMap (Polynomial K) G.relativeComplex.H
      Polynomial.X)^0 * a) (h.localizationMap_injective he)⟩

theorem finite_tateRees : Algebra.FiniteType K G.tateRees := by
  let := G.coordinate_char
  exact G.inversionTangent.finite_tate K

include h in
theorem relative_saturated (n : ℕ) (a : G.adicRees) :
    (∃ b, G.relativeComplex.d b = t K (adic G.m) ^ n * a) ↔ ∃ b, G.relativeComplex.d b = a := by
  let := G.coordinate_char
  exact h.adicSymbols.saturation n a

end Reductive
end
end CharTwo.AffineGroup
