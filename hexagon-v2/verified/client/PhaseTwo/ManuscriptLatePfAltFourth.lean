import PhaseTwo.ManuscriptLatePfAltCongruence

/-! # Proposition 12.1, detecting fourth powers without extracting roots

Test against 1 + ε in K[ε]/(ε⁴). This argument
does not require perfection or density of field-valued points.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
open CharTwo.Symbol.Jets
variable [CharP K 2]

theorem fourth_test (K : Type) [Field K] [CharP K 2] :
    ∃ u : Trunc K 4, (u ^ 2) ^ 2 = 1 ∧ u ^ 2 ≠ 1 := by
  let z := cut K 4 (Polynomial.X : Polynomial K)
  have h4 : (z ^ 2) ^ 2 = 0 := by
    unfold z
    rw [← map_pow,← map_pow,← pow_mul,cut_zero_iff]
  have h2 : z ^ 2 ≠ 0 := by
    intro h
    unfold z at h
    rw [← map_pow,cut_zero_iff,Polynomial.X_pow_dvd_iff] at h
    have := h 2 (by decide)
    simp at this
  refine ⟨1+z,?_,?_⟩
  · rw [CharTwo.AffineGroup.add_sq K,CharTwo.AffineGroup.add_sq K,h4,add_zero,one_pow,one_pow]
  rw [CharTwo.AffineGroup.add_sq K,one_pow,ne_eq,add_eq_left]
  exact h2

omit [CharP K 2] in
theorem even_for_unit (u : R) (hu : u ^ 2 = 1) (hne : u ≠ 1) (k : ℕ) (hk : u ^ k = 1) :
    Even k := by
  by_contra ho
  obtain ⟨l,hl⟩ := Nat.not_even_iff_odd.mp ho
  rw [hl,pow_succ,pow_mul,hu,one_pow,one_mul] at hk
  exact hne hk

omit [CharP K 2] in
theorem fourth_for_unit (u : R) (hu : (u ^ 2) ^ 2 = 1) (hne : u ^ 2 ≠ 1)
    (k : ℕ) (hk : u ^ k = 1) : 4 ∣ k := by
  have he := even_for_unit _ hu hne k (by rw [← pow_mul,mul_comm,pow_mul,hk,one_pow])
  obtain ⟨l,hl⟩ := even_iff_two_dvd.mp he
  rw [hl,pow_mul] at hk
  obtain ⟨m,hm⟩ := even_iff_two_dvd.mp (even_for_unit _ hu hne l hk)
  exact ⟨m,by omega⟩

theorem coeff_fourth {p : Polynomial (MvPolynomial α K)} (i : α)
    (h : ∀ (R : Type) [CommRing R] [Algebra K R] [CharP R 2] (u : R), (u ^ 2)^2 = 1 →
      Polynomial.mapAlgHom (rescale K i u) p = Polynomial.mapAlgHom (rescale K i (1 : R)) p)
    {s : α →₀ ℕ} {j : ℕ} (hs : (p.coeff j).coeff s ≠ 0) : 4 ∣ s i := by
  obtain ⟨u,hu,hne⟩ := fourth_test K
  have hn : Nontrivial (Trunc K 4) := ⟨⟨_,_,hne⟩⟩
  let := charP_of_injective_algebraMap (algebraMap K (Trunc K 4)).injective 2
  have he := congrArg (fun q : Polynomial (MvPolynomial α (Trunc K 4)) => (q.coeff j).coeff s)
    (h (Trunc K 4) u hu)
  simp only [Polynomial.coeff_mapAlgHom_apply,coeff_rescale,one_pow,one_mul] at he
  have hk := congrArg (· * algebraMap K (Trunc K 4) (((p.coeff j).coeff s)⁻¹)) he
  rw [mul_assoc,← map_mul,mul_inv_cancel₀ hs,map_one,mul_one] at hk
  exact fourth_for_unit u hu hne _ hk

variable [Algebra K R] [CharP R 2]

omit [CharP K 2] in
theorem rescale_fourth (i : α) (u : R) (hu : (u^2)^2 = 1) (p : MvPolynomial α K) :
    (rescale K i u p ^ 2) ^ 2 = (rescale K i (1:R) p ^ 2) ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes]
  | add x y hx hy => simp only [map_add,CharTwo.add_sq,hx,hy]
  | mul_X x j hx =>
    simp only [map_mul,mul_pow,hx]
    simp only [rescale,MvPolynomial.aeval_X,mul_pow,← map_pow]
    split <;> simp [hu]

theorem map_fourth {x y : S →+* R}
    (hh : ∀ a, (y a ^ 2) ^ 2 = (x a ^ 2) ^ 2) (z : Polynomial S) :
    (Polynomial.map y z ^ 2) ^ 2 = (Polynomial.map x z ^ 2) ^ 2 := by
  induction z using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add,CharTwo.add_sq,hp,hq]
  | monomial j a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_X]
    simp only [mul_pow,← map_pow Polynomial.C,hh]

end
end PhaseTwo.ManuscriptLate.Pf
