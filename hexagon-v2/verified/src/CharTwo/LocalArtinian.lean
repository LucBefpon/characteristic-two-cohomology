import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.RingTheory.Nakayama

/-!
# Finite-length quotients of local rings

A finite module killed by a power of the maximal ideal of a
Noetherian local ring is Artinian. We use this for the principal
ideal height bound in the extended Rees algebra.
-/

namespace CharTwo.Local
noncomputable section
open IsLocalRing

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- The localization of a Noetherian ring is Noetherian. -/
theorem localized_noetherian (I : Ideal R) [I.IsPrime] :
    IsNoetherianRing (Localization.AtPrime I) := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro J
  rw [← IsLocalization.map_under I.primeCompl (Localization.AtPrime I) J]
  exact Ideal.FG.map (IsNoetherian.noetherian _) _

variable [IsLocalRing R] {M : Type} [AddCommGroup M] [Module R M]

omit [IsNoetherianRing R] in
theorem artinian_killed [Module.Finite R M]
    (h : ∀ a ∈ maximalIdeal R, ∀ x : M, a • x = 0) : IsArtinian R M := by
  let m := maximalIdeal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let : IsArtinian R (R ⧸ m) :=
    isArtinian_of_surjective_algebraMap (R := R ⧸ m) Ideal.Quotient.mk_surjective
  have cyclic (x : M) : IsArtinian R (Submodule.span R {x}) := by
    let f := LinearMap.toSpanSingleton R M x
    have hf : m ≤ LinearMap.ker f := fun a ha => h a ha x
    have he := isArtinian_range (m.liftQ f hf)
    rw [Submodule.range_liftQ, LinearMap.range_toSpanSingleton] at he
    exact he
  have fg (s : Finset M) : IsArtinian R (Submodule.span R (s : Set M)) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Submodule.span_empty]
      infer_instance
    | @insert x s hx ih =>
      rw [Finset.coe_insert, Submodule.span_insert]
      let := cyclic x
      exact isArtinian_sup _ _
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  have he := fg s
  rw [hs] at he
  exact isArtinian_of_surjective (↥(⊤ : Submodule R M)) (⊤ : Submodule R M).subtype
    (fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩)

theorem artinian_power (n : ℕ) [Module.Finite R M]
    (h : ∀ a ∈ maximalIdeal R ^ n, ∀ x : M, a • x = 0) : IsArtinian R M := by
  induction n generalizing M with
  | zero =>
    exact artinian_killed fun a _ => h a (by rw [pow_zero, Ideal.one_eq_top]; trivial)
  | succ n ih =>
    let m := maximalIdeal R
    let N := m ^ n • (⊤ : Submodule R M)
    let := isNoetherian_of_isNoetherianRing_of_finite R M
    let := Module.Finite.of_fg (IsNoetherian.noetherian N)
    apply (isArtinian_iff_submodule_quotient N).mpr
    constructor
    · apply artinian_killed
      intro a ha x
      apply Subtype.ext
      change a • x.val = 0
      refine Submodule.smul_induction_on x.property ?_ ?_
      · intro b hb y _
        rw [← mul_smul]
        exact h _ (by rw [pow_succ']; exact Ideal.mul_mem_mul ha hb) y
      · intro u v hu hv
        rw [smul_add, hu, hv, add_zero]
    · apply ih
      intro a ha x
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ha Submodule.mem_top

/-- Local Noetherian quotients supported at the closed point are Artinian. -/
theorem artinian_quotient (J : Ideal R) (h : maximalIdeal R ≤ J.radical) :
    IsArtinian R (R ⧸ J) := by
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  apply artinian_power n
  intro a ha x
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (hn ha),
    zero_mul]

end
end CharTwo.Local
