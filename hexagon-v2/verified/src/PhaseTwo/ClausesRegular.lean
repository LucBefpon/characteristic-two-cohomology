import CharTwo.FamilyFieldsCorollary

/-!
# Strong F-regularity over arbitrary characteristic-two fields

We use the convention of [Hashimoto, (2.3)](https://arxiv.org/pdf/1010.1606v1#page=5).
Tight closure is tested on submodules of all modules. We prove the implication
from positive-exponent splittings directly, without any finiteness hypothesis
on Frobenius or on the module under test.
-/
namespace PhaseTwo.Clauses
open CharTwo CharTwo.AffineGroup CharTwo.FamilyFields CharTwo.Vertex.FRegular
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
universe u

section Closure
variable {R : Type} [CommRing R]

/-- Hashimoto's test on the image of x in the quotient, tensored with the
Frobenius module. The coefficient must avoid each minimal prime. -/
def tightClosure [CharP R 2] {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Set M :=
  {x | ∃ c : R, (∀ p ∈ minimalPrimes R, c ∉ p) ∧
    ∃ e₀ : ℕ, 0 < e₀ ∧ ∀ e ≥ e₀, N.mkQ x ⊗ₜ[R] Push.put e c = 0}

/-- Strong F-regularity in characteristic two by the all-modules criterion.
The universe of test modules can be chosen independently. -/
structure TightRegular (R : Type) [CommRing R] : Prop where
  char : CharP R 2
  closed :
    letI := char
    ∀ (M : Type u) [AddCommGroup M] [Module R M] (N : Submodule R M),
      tightClosure N = (N : Set M)

/-- The two coefficient tests agree in a domain. -/
theorem avoidsMinimalPrimes_iff [IsDomain R] (c : R) :
    (∀ p ∈ minimalPrimes R, c ∉ p) ↔ c ≠ 0 := by
  have hb : (⊥ : Ideal R) ∈ minimalPrimes R :=
    ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ => bot_le⟩
  constructor
  · intro h hc
    exact h ⊥ hb (hc ▸ (Ideal.zero_mem _))
  · intro hc p hp hm
    have hp0 : p ≤ ⊥ := hp.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le
    exact hc ((Ideal.mem_bot).mp (hp0 hm))

/-- A splitting for any fixed nonzero coefficient can be chosen beyond
any previously specified tight-closure threshold. -/
theorem splittingAbove (h : SplittingDomain R) {c : R} (hc : c ≠ 0) (n : ℕ) :
    letI := h.char
    ∃ e ≥ n, ∃ f : Push R e →ₗ[R] R, f (Push.put e c) = 1 := by
  let := h.char
  let := h.domain
  obtain ⟨d, g, hd, hg, hg1⟩ := h.strong.positive_one
  have high (k : ℕ) : ∃ e ≥ k, ∃ f : R →+ R, FLinear e f ∧ f c = 1 := by
    induction k with
    | zero =>
      obtain ⟨e, f, hf, he⟩ := h.strong c hc
      exact ⟨e, Nat.zero_le _, f, hf, he⟩
    | succ k ih =>
      obtain ⟨e, he, f, hf, hfc⟩ := ih
      exact ⟨d + e, by omega, g.comp f, hg.comp hf, (congrArg g hfc).trans hg1⟩
  obtain ⟨e, he, f, hf, hfc⟩ := high n
  exact ⟨e, he, Push.split hf, hfc⟩

/-- A very strongly F-regular domain is strongly F-regular in the
all-modules sense. This implication also works for non-Noetherian domains. -/
theorem tightRegular_of_splittingDomain (h : SplittingDomain R) : TightRegular.{u} R := by
  let := h.domain
  let := h.char
  refine ⟨h.char, ?_⟩
  intro M _ _ N
  ext x
  constructor
  · rintro ⟨c, hc, e₀, _, hv⟩
    obtain ⟨e, he, f, hf⟩ := splittingAbove h ((avoidsMinimalPrimes_iff c).mp hc) e₀
    have hzero := congrArg (f.lTensor (M ⧸ N)) (hv e he)
    rw [LinearMap.lTensor_tmul, hf, map_zero] at hzero
    have hx := congrArg (TensorProduct.rid R (M ⧸ N)) hzero
    rw [TensorProduct.rid_tmul, one_smul, map_zero, Submodule.mkQ_apply] at hx
    exact (Submodule.Quotient.mk_eq_zero N).mp hx
  · intro hx
    refine ⟨1, (avoidsMinimalPrimes_iff _).mpr one_ne_zero, 1, by decide, ?_⟩
    intro e _
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx,
      TensorProduct.zero_tmul]

end Closure

/-- Theorem A and Corollary 7.5 in the all-modules convention for strong
F-regularity. There are no perfectness or F-finiteness parameters. -/
theorem theoremA_tightRegular {K A : Type} [Field K] [CharP K 2] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive) :
    TightRegular.{u} G.FirstExt ∧ TightRegular.{u} G.T :=
  ⟨tightRegular_of_splittingDomain (firstExt_splittingDomain G red),
    tightRegular_of_splittingDomain (tate_splittingDomain G red)⟩

end
end PhaseTwo.Clauses
