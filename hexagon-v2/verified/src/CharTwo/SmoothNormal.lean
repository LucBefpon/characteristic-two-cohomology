import CharTwo.SmoothDomain

/-!
# Integral closedness via Cartier operators

The common denominators of the powers of an integral element form a
nonzero ideal. If a clears all powers, applying a Cartier operator to the
identity for the even powers shows that its image also clears every power.
The ideal is therefore idempotent and hence the unit ideal in a domain.
-/
namespace CharTwo
noncomputable section
open scoped nonZeroDivisors
set_option autoImplicit false

namespace Cartier
variable {A L : Type} [CommRing A] [Field L] [Algebra A L]

/-- All common denominators of the nonnegative powers of z. -/
def denominators (A : Type) [CommRing A] [Algebra A L] (z : L) : Ideal A where
  carrier := {c | ∀ n : ℕ, IsLocalization.IsInteger A (c • z ^ n)}
  zero_mem' n := by rw [zero_smul]; exact IsLocalization.isInteger_zero
  add_mem' {a b} ha hb n := by rw [add_smul]; exact IsLocalization.isInteger_add (ha n) (hb n)
  smul_mem' c a ha n := by
    rw [smul_assoc]
    exact IsLocalization.isInteger_smul (ha n)

variable [IsDomain A] [IsFractionRing A L]

theorem denominators_ne_bot {z : L} (h : IsIntegral A z) : denominators A z ≠ ⊥ := by
  obtain ⟨s, hs⟩ := h.fg_adjoin_singleton
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset A⁰ s
  have mem : (c : A) ∈ denominators A z := by
    intro n
    have hz : z ^ n ∈ Submodule.span A (↑s : Set L) := by
      rw [hs]
      exact (Algebra.adjoin A ({z} : Set L)).pow_mem (Algebra.subset_adjoin (Set.mem_singleton z)) n
    generalize z ^ n = x at hz ⊢
    induction hz using Submodule.span_induction with
    | mem x hx => exact hc x hx
    | zero => rw [smul_zero]; exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy => rw [smul_add]; exact IsLocalization.isInteger_add hx hy
    | smul a x _ hx => rw [smul_comm]; exact IsLocalization.isInteger_smul hx
  intro he
  rw [he] at mem
  exact nonZeroDivisors.ne_zero c.property mem

variable (C : Cartier A)

theorem project_fraction (i : C.Index) (a : A) (z : L)
    (h : IsLocalization.IsInteger A (a • z ^ 2)) :
    IsLocalization.IsInteger A (C.part i a • z) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective A z
  have hne : algebraMap A L y ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp (nonZeroDivisors.ne_zero hy)
  rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hne)] at hb
  have he : y ^ 2 * b = x ^ 2 * a := by
    apply IsFractionRing.injective A L
    rw [map_mul, map_pow, mul_comm, hb, map_mul, map_pow, mul_comm]
  have hp := congrArg (C.part i) he
  rw [C.project, C.project] at hp
  refine ⟨C.part i b, ?_⟩
  rw [Algebra.smul_def, ← mul_div_assoc, eq_div_iff hne, ← map_mul, ← map_mul,
    mul_comm, hp, mul_comm]

theorem denominators_stable (z : L) : C.Stable (denominators A z) := by
  intro i a ha n
  apply C.project_fraction
  rw [← pow_mul]
  exact ha _

include C in
theorem integrallyClosed [IsNoetherianRing A] : IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro z hz
  have h := C.stable_trivial (fun _ he => he.eq_zero_or_one) (C.denominators_stable z)
  have htop := h.resolve_left (denominators_ne_bot hz)
  have h1 : ∀ n : ℕ, IsLocalization.IsInteger A ((1 : A) • z ^ n) :=
    (Ideal.eq_top_iff_one _).mp htop
  have h' := h1 1
  rw [one_smul, pow_one] at h'
  exact h'

end Cartier

namespace AffineGroup
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem Smooth.integrallyClosed (s : G.Smooth) (hc : G.GeometricallyConnected) :
    IsIntegrallyClosed A := by
  let := s.domain hc
  let := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨C⟩ := s.cartier
  exact C.integrallyClosed

theorem Reductive.normal (h : G.Reductive) : IsIntegrallyClosed A :=
  Smooth.integrallyClosed h.smooth h.connected

end AffineGroup
end
end CharTwo
