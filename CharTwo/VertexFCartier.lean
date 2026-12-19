import CharTwo.VertexFPolynomial

/-!
# The Cartier operator on a polynomial ring

Over a perfect field of characteristic two, monomials with each exponent
zero or one give a basis over the squares. Multiplication followed by
the odd-exponent extractor pairs each basis monomial with its complement.
This gives a formula representing every Frobenius-linear functional.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open MvPolynomial
set_option autoImplicit false

variable {σ K : Type} [Field K] [IsAlgClosed K] [CharP K 2]
    [Fintype σ]

abbrev topIndex (σ : Type) [Fintype σ] : σ →₀ ℕ := block Finset.univ 1

theorem top_apply (i : σ) : topIndex σ i = 1 := block_mem (Finset.mem_univ i) _

theorem top_degree (σ : Type) [Fintype σ] : Finsupp.degree (topIndex σ) = Fintype.card σ := by
  simp only [Finsupp.degree_eq_sum,top_apply,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]

def cartier (K σ : Type) [Field K] [IsAlgClosed K] [CharP K 2] [Fintype σ] :
    Poly σ K →+ Poly σ K := extractor 1 (topIndex σ)

theorem cartier_linear : FLinear 1 (cartier K σ) :=
  extractor_linear (fun i => by rw [top_apply];decide)

theorem cartier_mul (x y : Poly σ K) : cartier K σ (x^2*y) = x * cartier K σ y :=
  cartier_linear _ _

theorem cartier_coeff (x : Poly σ K) (a : σ →₀ ℕ) :
    (cartier K σ x).coeff a = root K 1 (x.coeff (topIndex σ+(2:ℕ)•a)) :=
  coeff_select _ _ _ _

theorem cartier_const (x : Poly σ K) :
    (cartier K σ x).coeff 0 = root K 1 (x.coeff (topIndex σ)) := by
  rw [cartier_coeff,smul_zero,add_zero]

omit [Fintype σ] in
def squarefree (K : Type) [Field K] (T : Finset σ) : Poly σ K := monomial (block T 1) 1

variable [DecidableEq σ]

omit [CharP K 2] in
theorem squarefree_decomp (a : σ →₀ ℕ) (c : K) :
    ∃ (x : Poly σ K) (T : Finset σ), monomial a c = x^2 * squarefree K T := by
  let T := Finset.univ.filter (fun i => a i % 2 = 1)
  let b : σ →₀ ℕ := Finsupp.indicator Finset.univ (fun i _ => a i / 2)
  have he : (2:ℕ)•b + block T 1 = a := by
    apply Finsupp.ext
    intro i
    rw [Finsupp.add_apply,Finsupp.nsmul_apply,smul_eq_mul]
    have hb : b i = a i / 2 := Finsupp.indicator_of_mem (Finset.mem_univ i) _
    rw [hb]
    by_cases hi : i ∈ T
    · rw [block_mem hi]
      have ha : a i % 2 = 1 := (Finset.mem_filter.mp hi).2
      omega
    rw [block_notMem hi]
    have ha : a i % 2 ≠ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  exact ⟨monomial b t,T,by rw [squarefree,monomial_pow,monomial_mul_monomial,mul_one,ht,he]⟩

theorem complement_index (T U : Finset σ) (a : σ →₀ ℕ) :
    block (Finset.univ \ T) 1 + block U 1 = topIndex σ + (2:ℕ)•a ↔ T = U ∧ a = 0 := by
  constructor
  · intro h
    have he (i : σ) : (i ∈ T ↔ i ∈ U) ∧ a i = 0 := by
      have hi := DFunLike.congr_fun h i
      simp only [Finsupp.add_apply,top_apply,Finsupp.nsmul_apply,smul_eq_mul] at hi
      by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;>
        simp [block,Finsupp.indicator_apply,ht,hu] at hi ⊢ <;> omega
    exact ⟨Finset.ext fun i => (he i).1,Finsupp.ext fun i => (he i).2⟩
  rintro ⟨rfl,rfl⟩
  rw [smul_zero,add_zero]
  apply Finsupp.ext
  intro i
  rw [Finsupp.add_apply,top_apply]
  by_cases ht : i ∈ T <;> simp [block,Finsupp.indicator_apply,ht]

theorem complement_pair (T U : Finset σ) :
    cartier K σ (squarefree K (Finset.univ \ T) * squarefree K U) = if T = U then 1 else 0 := by
  apply MvPolynomial.ext
  intro a
  rw [cartier_coeff,squarefree,squarefree,monomial_mul_monomial,one_mul,coeff_monomial]
  simp only [complement_index]
  by_cases h : T = U
  · rw [ite_eq_left h,coeff_one]
    by_cases ha : a = 0
    · rw [ite_eq_left ⟨h,ha⟩,ite_eq_left ha.symm,map_one]
    rw [ite_eq_right (fun he => ha he.2),ite_eq_right (Ne.symm ha),map_zero]
  rw [ite_eq_right (fun he => h he.1),ite_eq_right h,map_zero]
  rfl

theorem cartier_rep {g : Poly σ K →+ Poly σ K} (hg : FLinear 1 g) :
    ∃ a : Poly σ K, ∀ x, cartier K σ (a*x) = g x := by
  let a := ∑ T : Finset σ, g (squarefree K T)^2 * squarefree K (Finset.univ \ T)
  have h (U : Finset σ) : cartier K σ (a * squarefree K U) = g (squarefree K U) := by
    unfold a
    rw [Finset.sum_mul,map_sum]
    simp only [mul_assoc,cartier_mul,complement_pair,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  refine ⟨a,fun x => ?_⟩
  induction x using MvPolynomial.induction_on' with
  | monomial b c =>
    obtain ⟨y,T,he⟩ := squarefree_decomp b c
    rw [he,mul_left_comm a,cartier_mul,h]
    exact (hg _ _).symm
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add]

end CharTwo.Vertex.FRegular
