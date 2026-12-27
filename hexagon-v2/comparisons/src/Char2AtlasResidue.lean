import Char2AtlasProductMorphism

/-! A test for residue vanishing in the original affine coordinates. -/
namespace Char2Atlas
open TopologicalSpace CharTwo CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K E R Y : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {L : Y → Subalgebra K E} {B : Subalgebra K E}

theorem Base.unit_at {p : PrimeSpectrum R} (h : B = Base.rings K R E p)
    {t : B} {a : R} (ht : (t : E) = algebraMap R E a) :
    IsUnit t ↔ a ∉ p.asIdeal := by
  subst B
  constructor
  · intro hu ha
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨b, c, hb, he⟩ := (Base.mem_iff K p _).mp v.property
    have eq : b = a * c := by
      apply IsFractionRing.injective R E
      rw [map_mul, ← he, ← ht, ← mul_assoc,
        ← Subalgebra.coe_mul, hv, Subalgebra.coe_one, one_mul]
    exact hb (eq.symm ▸ p.asIdeal.mul_mem_right c ha)
  · intro ha
    have hn : algebraMap R E a ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp
      (fun he => ha (he.symm ▸ p.asIdeal.zero_mem))
    have hv := (Base.mem_iff K p (algebraMap R E a)⁻¹).mpr
      ⟨a, 1, ha, (inv_mul_cancel₀ hn).trans (map_one _).symm⟩
    exact IsUnit.of_mul_eq_one ⟨_, hv⟩ (Subtype.ext ((congrArg (· * (algebraMap R E a)⁻¹) ht).trans (mul_inv_cancel₀ hn)))

variable [TopologicalSpace Y] {O : Opens Y}

theorem Identification.residue (o : Identification L (Base.rings K R E) O)
    (x : O) (a : R) :
    ¬ IsUnit (germ L x (baseOn o.regular le_rfl a)) ↔ a ∈ (o.pt x).asIdeal :=
  (not_congr (Base.unit_at (o.rings x) (a := a)
    (t := germ L x (baseOn o.regular le_rfl a)) rfl)).trans not_not

variable {T : Subalgebra K E}

theorem Affine.closed_avoiding [PreirreducibleSpace Y] [Algebra.FiniteType K T]
    (c : Affine L T) (ho : (O : Set Y).Nonempty) {d : T} (hd : d ≠ 0) :
    ∃ p : PrimeSpectrum T, p.asIdeal.IsMaximal ∧ c.pt p ∈ O ∧ d ∉ p.asIdeal := by
  obtain ⟨b, hb, hi⟩ := c.smaller (c.generic_in ho)
  have hn : b * d ∉ (⊥ : PrimeSpectrum T).asIdeal :=
    (⊥ : PrimeSpectrum T).isPrime.mul_notMem hb hd
  obtain ⟨M, hm, _, he⟩ := PhaseTwo.ManuscriptEmbedding.Atlas.some_closed
    (⊥ : PrimeSpectrum T).isPrime hn
  exact ⟨⟨M, hm.isPrime⟩, hm, hi (c.mem_basic.mpr (fun h => he (M.mul_mem_right d h))),
    fun h => he (M.mul_mem_left b h)⟩

end
end Char2Atlas

namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E R Y : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

theorem Base.nonunit_mul {p : PrimeSpectrum R} {z : Base.rings K R E p} {a b : R}
    (hn : ¬ IsUnit z) (he : (z : E) * algebraMap R E b = algebraMap R E a) :
    a ∈ p.asIdeal := by
  let w : Base.rings K R E p := ⟨algebraMap R E b, Base.regular K R E b _ trivial⟩
  by_contra h
  exact hn (isUnit_of_mul_isUnit_left
    ((Base.unit_at (p := p) (t := z * w) (a := a) rfl he).mpr h))

variable [TopologicalSpace Y] {L : Y → Subalgebra K E} {O : Opens Y} {T : Subalgebra K E}

theorem Identification.fraction_residue [IsFractionRing T E] [∀ y, IsLocalRing (L y)]
    (o : Identification L (Base.rings K R E) O) (c : Affine L T)
    (p : PrimeSpectrum T) (hp : c.pt p ∈ O) {r : R} {u v : T} (hv : v ∉ p.asIdeal)
    (he : algebraMap R E r * (v : E) = u) {k : K}
    (hk : u - algebraMap K T k * v ∈ p.asIdeal) :
    r - algebraMap K R k ∈ (o.pt ⟨c.pt p, hp⟩).asIdeal := by
  apply (o.residue _ _).mp
  have eq : algebraMap R E (r - algebraMap K R k) * (v : E) =
      ((u - algebraMap K T k * v : T) : E) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply K R E, sub_mul, he]
    rfl
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
  exact ((c.marked p).satisfies hv eq).choose_spec.mpr hk

end
end Char2Atlas
