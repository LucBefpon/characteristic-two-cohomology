import CharTwo.VertexDualSupport

/-!
# Coefficients in the parameter residue rings

The m-th power quotient retains exactly the monomials with every
exponent below m. The coefficient of the monomial with each exponent
m−1 defines a trace compatible with the transition by the product
of all parameters.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Free Regular MvPolynomial
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m : ℕ} {x : R}
    [Fintype σ] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (P : Presentation K (Degree U) d w r g)

theorem coeff_zero_of_power (hx : x ∈ powerIdeal r Finset.univ m) (b : B) (a : σ →₀ ℕ)
    (ha : ∀ i, a i < m) : (P.coord b x).coeff a = 0 := by
  classical
  obtain ⟨f,he⟩ := generated_sum (r := fun i => r i^m) hx
  rw [he,map_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hn : ¬Finsupp.single i m ≤ a := fun h => (ha i).not_ge (Finsupp.single_le_iff.mp h)
  rw [P.coord_power,X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right hn]

theorem power_of_coeff_zero (hx : ∀ b (a : σ →₀ ℕ), (∀ i, a i < m) →
    (P.coord b x).coeff a = 0) : x ∈ powerIdeal r Finset.univ m := by
  rw [← P.basis.linearCombination_repr x,Finsupp.linearCombination_apply]
  apply Ideal.sum_mem
  rintro ⟨b,a⟩ h
  have he : ∃ i, m ≤ a i := by
    by_contra! hn
    exact Finsupp.mem_support_iff.mp h (hx b a hn)
  obtain ⟨i,hi⟩ := he
  have hw : word r g (b,a) = r i^m * word r g (b,a-Finsupp.single i m) := by
    rw [← word_power,add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
  dsimp only
  rw [P.basis_eq,hw,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
    (generator_mem (fun i => r i^m) (Finset.mem_univ _)))

abbrev corner (σ : Type) [Fintype σ] (m : ℕ) := block (Finset.univ : Finset σ) (m-1)

theorem corner_apply (m : ℕ) (i : σ) : corner σ m i = m-1 := block_mem (Finset.mem_univ _) _

theorem degree_corner (σ : Type) [Fintype σ] (m : ℕ) (h : 0 < m) :
    ((Finsupp.degree (corner σ m) : ℕ) : ℤ) = ((m : ℤ)-1) * Fintype.card σ := by
  rw [degree_eq]
  simp only [corner_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Nat.cast_sub h,Nat.cast_one,mul_comm]

theorem corner_le {a : σ →₀ ℕ} (ha : ∀ i, a i < m) :
    a ≤ corner σ m := by
  intro i
  rw [corner_apply]
  exact Nat.le_sub_one_of_lt (ha i)

theorem prod_eq_monomial (r : σ → R) :
    ∏ i, r i = aeval r (monomial (block Finset.univ 1) (1 : K)) := by
  rw [aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [block_mem (Finset.mem_univ _),pow_one]

/-- The b-coordinate at the upper corner of the exponent box. -/
def trace (b : B) (m : ℕ) : R →ₗ[K] K where
  toFun x := (P.coord b x).coeff (corner σ m)
  map_add' x y := by rw [map_add];rfl
  map_smul' c x := by rw [map_smul,AddMonoidAlgebra.coeff_smul_apply];rfl

theorem trace_apply (b : B) (m : ℕ) (x : R) :
    trace P b m x = (P.coord b x).coeff (corner σ m) := rfl

theorem trace_zero (b : B) (hm : 0 < m) (hx : x ∈ powerIdeal r Finset.univ m) :
    trace P b m x = 0 :=
  coeff_zero_of_power P hx b _ fun i => by rw [corner_apply];omega

variable [Fintype B]

theorem trace_advance (b : B) (hm : 0 < m) (x : R) :
    trace P b (m+1) ((∏ i, r i)*x) = trace P b m x := by
  have hc : corner σ (m+1) = block Finset.univ 1 + corner σ m := by
    ext i
    rw [corner_apply,Finsupp.add_apply,block_mem (Finset.mem_univ _),corner_apply]
    omega
  rw [trace_apply,trace_apply,prod_eq_monomial (K := K),P.coord_mul_eval,hc,
    coeff_monomial_mul,one_mul]

end CharTwo.Vertex.Duality
