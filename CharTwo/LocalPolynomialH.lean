import CharTwo.LocalPolynomial

/-!
# Cohomology commutes with adjoining variables of differential zero

The map takes the cohomology class of every coefficient. Surjectivity
and injectivity use finite sums of coefficientwise lifts, respectively
primitives.
-/

namespace CharTwo.Local.Polynomial
noncomputable section
open MvPolynomial

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (I : Type) (D : Differential K B)
local notation "E" => extension I D

def coefficientCycle (p : (extension I D).cycles) (a : I →₀ ℕ) : D.cycles :=
  ⟨p.val.coeff a, (cycle_iff I D p.val).mp p.property a⟩

theorem coefficientCycle_val (p : (E).cycles) (a : I →₀ ℕ) :
    (coefficientCycle I D p a).val = p.val.coeff a := rfl

def cyclesMap : MvPolynomial I D.cycles →ₐ[K] (extension I D).cycles :=
  (mapAlgHom D.cycles.val).codRestrict _ fun p => by
    apply (cycle_iff I D _).mpr
    intro a
    rw [mapAlgHom_apply, coeff_map]
    exact (p.coeff a).property

theorem cyclesMap_val (p : MvPolynomial I D.cycles) :
    (cyclesMap I D p).val = map D.cycles.val.toRingHom p := rfl

theorem cyclesMap_coeff (p : MvPolynomial I D.cycles) (a : I →₀ ℕ) :
    coefficientCycle I D (cyclesMap I D p) a = p.coeff a := by
  apply Subtype.ext
  rw [coefficientCycle_val, cyclesMap_val, coeff_map]
  rfl

theorem cyclesMap_bijective : Function.Bijective (cyclesMap I D) := by
  constructor
  · exact fun _ _ h => map_injective D.cycles.val.toRingHom Subtype.val_injective
      (congrArg Subtype.val h)
  · intro p
    refine ⟨∑ a ∈ p.val.support, monomial a (coefficientCycle I D p a), Subtype.ext ?_⟩
    rw [cyclesMap_val, map_sum]
    exact (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _).trans p.val.as_sum.symm

def cyclesEquiv : MvPolynomial I D.cycles ≃ₐ[K] (extension I D).cycles :=
  AlgEquiv.ofBijective (cyclesMap I D) (cyclesMap_bijective I D)

theorem inverse_coeff (p : (E).cycles) (a : I →₀ ℕ) :
    ((cyclesEquiv I D).symm p).coeff a = coefficientCycle I D p a := by
  obtain ⟨q, rfl⟩ := (cyclesEquiv I D).surjective p
  rw [AlgEquiv.symm_apply_apply]
  exact (cyclesMap_coeff I D q a).symm

def classes : (extension I D).cycles →ₐ[K] MvPolynomial I D.H :=
  (mapAlgHom D.cls).comp (cyclesEquiv I D).symm.toAlgHom

theorem classes_coeff (p : (E).cycles) (a : I →₀ ℕ) :
    (classes I D p).coeff a = D.cls (coefficientCycle I D p a) := by
  rw [classes, AlgHom.comp_apply, mapAlgHom_apply, coeff_map, AlgEquiv.coe_toAlgHom, inverse_coeff]
  rfl

theorem classes_surjective : Function.Surjective (classes I D) :=
  (MvPolynomial.map_surjective D.cls.toRingHom D.cls_surjective).comp
    (cyclesEquiv I D).symm.surjective

theorem classes_zero_iff (p : (E).cycles) :
    classes I D p = 0 ↔ (E).cls p = 0 := by
  rw [Differential.cls_eq_zero_iff]
  constructor
  · intro hp
    have h (a : I →₀ ℕ) : ∃ x, D.d x = p.val.coeff a := by
      have he : D.cls (coefficientCycle I D p a) = 0 := by rw [← classes_coeff, hp]; rfl
      exact D.cls_eq_zero_iff.mp he
    choose y hy using h
    refine ⟨∑ a ∈ p.val.support, monomial a (y a), ?_⟩
    rw [map_sum]
    simp only [extension_monomial, hy]
    exact p.val.as_sum.symm
  · rintro ⟨f, hf⟩
    apply MvPolynomial.ext
    intro a
    rw [classes_coeff]
    apply D.cls_eq_zero_iff.mpr
    exact ⟨f.coeff a, by rw [coefficientCycle_val, ← hf, extension_coeff]⟩

def cohom : (extension I D).H →ₐ[K] MvPolynomial I D.H :=
  Ideal.Quotient.liftₐ (E).boundaries (classes I D) fun p hp =>
    (classes_zero_iff I D p).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hp)

theorem cohom_cls (p : (E).cycles) : cohom I D ((E).cls p) = classes I D p := rfl

theorem cohom_bijective : Function.Bijective (cohom I D) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨p, rfl⟩ := (E).cls_surjective x
    exact (classes_zero_iff I D p).mp hx
  · intro y
    obtain ⟨p, rfl⟩ := classes_surjective I D y
    exact ⟨_, cohom_cls I D p⟩

/-- The coefficients of the cohomology polynomial are cohomology classes. -/
def cohomEquiv : (extension I D).H ≃ₐ[K] MvPolynomial I D.H :=
  AlgEquiv.ofBijective (cohom I D) (cohom_bijective I D)

theorem cohomEquiv_coeff (p : (E).cycles) (a : I →₀ ℕ) :
    (cohomEquiv I D ((E).cls p)).coeff a = D.cls (coefficientCycle I D p a) :=
  classes_coeff I D p a

end
end CharTwo.Local.Polynomial
