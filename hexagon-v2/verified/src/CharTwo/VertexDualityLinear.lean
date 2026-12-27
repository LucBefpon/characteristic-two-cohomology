import CharTwo.VertexDualityVariables

/-!
# Graded linear substitutions and the degree of the top form
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K σ ι S : Type} [Field K] [CommRing S] [Algebra K S]
    {V : IndexedAlgebra K S ℤ} {d : ℕ} {e : ι → ℕ} {j : ℤ}

def weights (σ : Type) (d : ℕ) (e : ι → ℕ) : ι ⊕ σ → ℕ := Sum.elim e (fun _ => d)

theorem weights_sum [Fintype σ] [Fintype ι] :
    ∑ i, weights σ d e i = total σ d e := by
  rw [Fintype.sum_sum_type,total]
  change ∑ i, e i + ∑ _ : σ, d = _
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm,add_comm]

theorem weights_pos (hd : 0 < d) (he : ∀ i, 0 < e i) (i : ι ⊕ σ) : 0 < weights σ d e i := by
  cases i
  · exact he _
  exact hd

theorem vars_mem (i : ι ⊕ σ) :
    vars K σ ι i ∈ (polynomials K σ d e).space (weights σ d e i) := by
  cases i with
  | inl a => rw [vars_inl]; exact weighted_X _ _ _
  | inr b => rw [vars_inr]; exact weighted_C _ _ (weighted_X _ _ _)

theorem graded_substitution (f : PolyRing K σ ι →ₐ[K] S)
    (hx : ∀ i, f (X i) ∈ V.space (e i)) (hy : ∀ s, f (C (X s)) ∈ V.space d)
    {p : PolyRing K σ ι} (hp : p ∈ (polynomials K σ d e).space j) : f p ∈ V.space j := by
  refine graded_map _ _ V hp f.toRingHom (fun l a ha => ?_) hx
  refine graded_map _ _ V ha (f.toRingHom.comp C) (fun q c hc => ?_) hy
  change f (C (C c)) ∈ V.space q
  by_cases he : c = 0
  · rw [he,map_zero,map_zero,map_zero]; exact Submodule.zero_mem _
  rw [hc he]
  change f (algebraMap K (PolyRing K σ ι) c) ∈ _
  rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ V.one

theorem flatten_graded {p : MvPolynomial (ι ⊕ σ) K} :
    flatten K σ ι p ∈ (polynomials K σ d e).space j ↔
      p ∈ (weighted (ground K) (weights σ d e)).space j := by
  constructor
  · intro hp
    have h := graded_substitution (V := weighted (ground K) (weights σ d e))
      (flatten K σ ι).symm.toAlgHom (fun i => ?_) (fun s => ?_) hp
    · simpa only [AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] using h
    · change (sumAlgEquiv K ι σ).symm (X i) ∈ _
      rw [sumAlgEquiv_symm_X]
      exact weighted_X (ground K) (weights σ d e) (.inl i)
    change (sumAlgEquiv K ι σ).symm (C (X s)) ∈ _
    rw [sumAlgEquiv_symm_C_X]
    exact weighted_X (ground K) (weights σ d e) (.inr s)
  intro hp
  refine graded_map _ _ _ hp (flatten K σ ι).toAlgHom.toRingHom (fun q c hc => ?_) vars_mem
  by_cases he : c = 0
  · rw [he,map_zero,map_zero]; exact Submodule.zero_mem _
  rw [hc he]
  change flatten K σ ι (algebraMap K (MvPolynomial (ι ⊕ σ) K) c) ∈ _
  rw [AlgEquiv.commutes]
  exact (polyInternal K σ d e).scalar c

theorem forms_substitution (f : PolyRing K σ ι →ₐ[K] S) {V : Submodule K S}
    (hx : ∀ i, f (X i) ∈ V) (hy : ∀ s, f (C (X s)) ∈ V)
    {p : PolyRing K σ ι} (hp : p ∈ linearForms K σ ι) : f p ∈ V := by
  induction hp using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨i,rfl⟩ := hx'
    cases i with
    | inl i => rw [vars_inl]; exact hx i
    | inr s => rw [vars_inr]; exact hy s
  | zero => rw [map_zero]; exact V.zero_mem
  | add x y _ _ h k => rw [map_add]; exact V.add_mem h k
  | smul c x _ h => rw [map_smul]; exact V.smul_mem c h

end
end CharTwo.Canonical.Ambient
