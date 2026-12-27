import PhaseTwo.ABRegularFields

/-! # Uniform splittings in every sufficiently high Frobenius degree -/

namespace PhaseTwo.ABRegular
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.FamilyFields
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing R]

open CharTwo.Vertex.FRegular

/-- A splitting of a positive iterate of Frobenius at the unit
restricts to a splitting at the first iterate. -/
theorem split_one (h : SplittingDomain R) : ∃ f : R →+ R, FLinear 1 f ∧ f 1 = 1 := by
  let := h.char
  let := h.domain
  obtain ⟨e, f, he, hf, h1⟩ := h.strong.positive_one
  let d := e - 1
  have hd : 1 + d = e := by unfold d; omega
  let F := iterateFrobenius R 2 d
  refine ⟨f.comp F.toAddMonoidHom, ?_, ?_⟩
  · intro x y
    change f (F (x ^ (2 ^ 1 : ℕ) * y)) = x * f (F y)
    rw [map_mul]
    change f ((x ^ (2 ^ 1 : ℕ)) ^ (2 ^ d : ℕ) * F y) = x * f (F y)
    rw [← pow_mul, ← pow_add, hd, hf]
  · change f (F 1) = 1
    rw [map_one, h1]

/-- For each nonzero coefficient all sufficiently high Frobenius exponents work. -/
theorem all_large (h : SplittingDomain R) (c : R) (hc : c ≠ 0) :
    letI := h.char
    ∃ e₀ : ℕ, 0 < e₀ ∧ ∀ e ≥ e₀, ∃ f : Push R e →ₗ[R] R, f (Push.put e c) = 1 := by
  let := h.char
  let := h.domain
  obtain ⟨g, hg, hg1⟩ := split_one h
  obtain ⟨e₀, f, he, hf, hfc⟩ := h.strong.positive c hc
  have step (e : ℕ) (he' : e₀ ≤ e) : ∃ φ : R →+ R, FLinear e φ ∧ φ c = 1 := by
    induction e, he' using Nat.le_induction with
    | base => exact ⟨f, hf, hfc⟩
    | succ e _ ih =>
      obtain ⟨φ, hφ, hφc⟩ := ih
      rw [Nat.add_comm]
      exact ⟨g.comp φ, hg.comp hφ, (congrArg g hφc).trans hg1⟩
  refine ⟨e₀, he, ?_⟩
  intro e hge
  obtain ⟨φ, hφ, hφc⟩ := step e hge
  exact ⟨Push.split hφ, hφc⟩

universe u

/-- Splittings are simultaneous for every module. The same exponent bound
works for arbitrary modules of the chosen universe and all their quotients. -/
structure UniformRegular (R : Type) [CommRing R] : Prop where
  char : CharP R 2
  detects :
    letI := char
    ∀ c : R, c ≠ 0 → ∃ e₀ : ℕ, 0 < e₀ ∧ ∀ e ≥ e₀,
      ∀ (M : Type u) [AddCommGroup M] [Module R M],
        ∃ ρ : M ⊗[R] Push R e →ₗ[R] M, ∀ x, ρ (x ⊗ₜ[R] Push.put e c) = x

theorem uniform (h : SplittingDomain R) : UniformRegular.{u} R := by
  let := h.char
  refine ⟨h.char, ?_⟩
  intro c hc
  obtain ⟨d, hd, H⟩ := all_large h c hc
  refine ⟨d, hd, ?_⟩
  intro e he M _ _
  obtain ⟨φ, hφ⟩ := H e he
  refine ⟨(TensorProduct.rid R M).toLinearMap.comp (φ.lTensor M), fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, hφ, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, one_smul]

/-- Applies without perfectness, F-finiteness or any geometric splitting hypothesis. -/
theorem uniform_theoremA [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive) :
    UniformRegular.{u} G.FirstExt ∧ UniformRegular.{u} G.T :=
  ⟨uniform (firstExt_splittingDomain G red), uniform (tate_splittingDomain G red)⟩

end
end PhaseTwo.ABRegular
