import PhaseTwo.AB

/-! # Homogeneous generators of the canonical module of a connected graded algebra -/

namespace PhaseTwo.ABCanonical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {D : ℕ} {p : ℤ} {w : Omega U D p}

/-- The degree-zero equivalence defined by a homogeneous generator takes one to it. -/
theorem equiv_one (h : Generates w) :
    h.equivTo 0 p (zero_add p) ⟨1, U.one⟩ = w := by
  rw [Generates.equivTo_apply, omegaMul_unit]

theorem generator_ne [Nontrivial R] (h : Generates w) : w ≠ 0 := by
  intro he
  have h0 : (⟨1, U.one⟩ : U.space 0) = 0 :=
    (h.equivTo 0 p (zero_add p)).injective
      ((equiv_one h).trans (he.trans (map_zero _).symm))
  exact one_ne_zero (congrArg Subtype.val h0 : (1 : R) = 0)

theorem unique_scalar [Nontrivial R] (h : Generates w)
    (hc : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R))
    (z : Omega U D p) : ∃! c : K, z = c • w := by
  obtain ⟨x, rfl⟩ := (h.equivTo 0 p (zero_add p)).surjective z
  obtain ⟨c, hx⟩ := hc x x.property
  have he : h.equivTo 0 p (zero_add p) x = c • w := by
    have hxe : x = c • (⟨1, U.one⟩ : U.space 0) := Subtype.ext hx
    rw [hxe, map_smul, equiv_one h]
  exact ⟨c, he, fun d hd => smul_left_injective K (generator_ne h) (hd.symm.trans he)⟩

theorem scale (h : Generates w) (c : Kˣ) : Generates ((c : K) • w) := by
  intro i
  exact (LinearEquiv.smulOfUnit (M := Omega U D (i+p)) c).bijective.comp (h i)

theorem generates_iff_ne [Nontrivial R] (h : Generates w)
    (hc : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R))
    (z : Omega U D p) : Generates z ↔ z ≠ 0 := by
  refine ⟨generator_ne, ?_⟩
  intro hz
  obtain ⟨c, rfl, _⟩ := unique_scalar h hc z
  have hn : c ≠ 0 := fun he => hz (by rw [he, zero_smul])
  exact scale h (Units.mk0 c hn)

/-- A generator in degree p forces vanishing below p. -/
theorem vanishes (h : Generates w) (hpos : ∀ i : ℤ, i < 0 → U.space i = ⊥)
    (j : ℤ) (hj : j < p) (z : Omega U D j) : z = 0 := by
  obtain ⟨x, rfl⟩ := (h.equivTo (j-p) j (sub_add_cancel _ _)).surjective z
  have hx : x.val = 0 := (Submodule.mem_bot K).mp
    (show x.val ∈ (⊥ : Submodule K R) from (le_of_eq (hpos _ (by omega))) x.property)
  rw [show x = 0 from Subtype.ext hx, map_zero]

/-- In a connected, nonnegatively graded algebra, all homogeneous generators
are exactly the nonzero elements of the same graded component. -/
theorem generates_iff [Nontrivial R] (h : Generates w)
    (hc : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R))
    (hpos : ∀ i : ℤ, i < 0 → U.space i = ⊥)
    (j : ℤ) (z : Omega U D j) : Generates z ↔ j = p ∧ z ≠ 0 := by
  constructor
  · intro hz
    refine ⟨?_, generator_ne hz⟩
    exact le_antisymm (le_of_not_gt fun hj => generator_ne h (vanishes hz hpos p hj w))
      (le_of_not_gt fun hj => generator_ne hz (vanishes h hpos j hj z))
  · rintro ⟨rfl, hz⟩
    exact (generates_iff_ne h hc z).mpr hz

end
end PhaseTwo.ABCanonical
