import CanonicalOrbitCartier
import CanonicalOrbitRelative

/-!
The relative functional for two perfect polynomial pairings.
Testing every polynomial multiple detects the entire pairing, including
the case of a commuting map that is zero on a connected component.
-/

noncomputable section
namespace CanonicalOrbit.ChoiceBridge
open CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptVolume (Perfect)
open MvPolynomial
set_option autoImplicit false

variable {K B R σ : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing B] [CharP B 2] [CommRing R] [CharP R 2] [Fintype σ]
  [Algebra (MvPolynomial σ K) B] [Algebra (MvPolynomial σ K) R]
  [Algebra B R] [IsScalarTower (MvPolynomial σ K) B R]
  {g : B →ₗ[MvPolynomial σ K] MvPolynomial σ K}
  {f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K}

omit [IsScalarTower (MvPolynomial σ K) B R] in
private theorem commute_of_idempotent (hg : Perfect g) (hf : Perfect f)
    (s : R →ₗ[B] B) {a : R} (ha : a^2 = a) (hs : ∀ x, g (s x) = f (a*x)) (x : R) :
    s (operator hf x) = operator hg (s x) := by
  apply separates hg
  intro z
  have hz (z : B) (y : R) : z * s y = s (algebraMap B R z * y) := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hz, hs, ← mul_assoc, operator_spec, operator_spec, mul_pow, ha,
    mul_comm (s x), hz, hs, map_pow]
  congr 2
  ring

/- The absolute operators use the same polynomial Cartier map. -/
omit [IsScalarTower (MvPolynomial σ K) B R] in
theorem relative_commute (hg : Perfect g) (hf : Perfect f) (t : R →ₗ[B] B)
    (ht : ∀ x, g (t x) = f x) (x : R) :
    t (operator hf x) = operator hg (t x) :=
  commute_of_idempotent hg hf t (a := 1) (one_pow 2)
    (fun z => by rw [one_mul, ht]) x

/-- Commutation detects an idempotent in the upper ring. -/
theorem commute_iff_idempotent (hg : Perfect g) (hf : Perfect f) (s : R →ₗ[B] B) :
    (∀ x, s (operator hf x) = operator hg (s x)) ↔
      ∃ a : R, a^2 = a ∧ ∀ x, g (s x) = f (a*x) := by
  constructor
  · intro hc
    obtain ⟨a, ha, -⟩ := hf (g.comp (s.restrictScalars (MvPolynomial σ K)))
    have hs (x : R) : g (s x) = f (a*x) := (ha x).symm
    refine ⟨a, ?_, hs⟩
    have he (x : R) : cartier K σ (f (x*a^2)) = cartier K σ (f (x*a)) := by
      rw [← operator_spec hf, ← hs, hc, operator_eval, hs, mul_comm a x]
    apply separates hf
    intro z
    apply cartier_separates
    intro p
    have h := he (p • z)
    rw [smul_mul_assoc, smul_mul_assoc, map_smul f, map_smul f,
      smul_eq_mul, smul_eq_mul, mul_comm p, mul_comm p] at h
    exact h
  · rintro ⟨a, ha, hs⟩
    exact commute_of_idempotent hg hf s ha hs

omit [CharP B 2] [IsAlgClosed K] [CharP K 2] [CharP R 2] [Fintype σ]
    [Algebra (MvPolynomial σ K) B] [Algebra (MvPolynomial σ K) R]
    [IsScalarTower (MvPolynomial σ K) B R] in
theorem perfect_ne_zero [Nontrivial R] {t : R →ₗ[B] B} (ht : Perfect t) : t ≠ 0 := by
  intro hz
  exact one_ne_zero ((ht 0).unique (y₁ := (1 : R)) (y₂ := 0)
    (fun x => by rw [hz]; rfl) (fun x => by rw [hz]; rfl))

/-- In a domain, the nonzero commutation test and polynomial transitivity
give exactly the same functional. -/
theorem commute_iff_factor [IsDomain R] (hg : Perfect g) (hf : Perfect f) (s : R →ₗ[B] B) :
    (s ≠ 0 ∧ ∀ x, s (operator hf x) = operator hg (s x)) ↔ ∀ x, g (s x) = f x := by
  constructor
  · rintro ⟨hne, hc⟩
    obtain ⟨a, ha, hs⟩ := (commute_iff_idempotent hg hf s).mp hc
    have hz : a * (a - 1) = 0 := by rw [mul_sub, ← sq, ha, mul_one, sub_self]
    rcases mul_eq_zero.mp hz with h | h
    · exfalso
      apply hne
      apply LinearMap.ext
      intro y
      apply separates hg
      intro b
      rw [← smul_eq_mul, ← map_smul, hs, h, zero_mul, map_zero,
        LinearMap.zero_apply, mul_zero, map_zero]
    · intro y
      rw [hs, sub_eq_zero.mp h, one_mul]
  · intro hs
    obtain ⟨t, hp, -, hu⟩ := factor_perfect hg hf
    exact ⟨(hu s hs).symm ▸ perfect_ne_zero hp, relative_commute hg hf s hs⟩

theorem relative_unique [IsDomain R] (hg : Perfect g) (hf : Perfect f) :
    ∃! t : R →ₗ[B] B, t ≠ 0 ∧ ∀ x, t (operator hf x) = operator hg (t x) := by
  obtain ⟨t, hp, ht, hu⟩ := factor_perfect hg hf
  exact ⟨t, ⟨perfect_ne_zero hp, relative_commute hg hf t ht⟩,
    fun s hs => hu s ((commute_iff_factor hg hf s).mp hs)⟩

/-- The two polynomial presentations can have different variables and
different algebra maps. The input multiplier is a unit. -/
theorem change_input {τ : Type} [Fintype τ] [Algebra (MvPolynomial τ K) R]
    {f' : R →ₗ[MvPolynomial τ K] MvPolynomial τ K}
    (hf : Perfect f) (hf' : Perfect f') :
    ∃ u : Rˣ, ∀ x, operator hf' x = operator hf ((u : R)*x) := by
  obtain ⟨a, ha, -⟩ := operator_generator hf _ (operator_linear hf')
  obtain ⟨b, hb, -⟩ := operator_generator hf' _ (operator_linear hf)
  have hab : a*b = 1 := by
    apply operator_faithful hf
    intro x
    rw [mul_assoc, ha, hb, one_mul]
  exact ⟨⟨a,b,hab,(mul_comm b a).trans hab⟩, fun x => (ha x).symm⟩

#print axioms relative_commute
#print axioms commute_iff_idempotent
#print axioms commute_iff_factor
#print axioms relative_unique
#print axioms change_input

end CanonicalOrbit.ChoiceBridge
end
