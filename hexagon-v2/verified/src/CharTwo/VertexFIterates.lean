import CharTwo.VertexFCartier
import CharTwo.VertexFOperator

/-!
# Iterating the polynomial Cartier operator

Every nonzero polynomial can be split by every sufficiently high
iterate of the same operator. This will allow the exponent to be
chosen also to separate a finite set of torus characters.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open MvPolynomial
set_option autoImplicit false

variable {K σ : Type} [Field K] [CharP K 2] [IsAlgClosed K] [Fintype σ]

def topPower (n : ℕ) (a : σ →₀ ℕ) := block Finset.univ (2^n-1) + (2^n:ℕ)•a

theorem topPower_apply (n : ℕ) (a : σ →₀ ℕ) (i : σ) :
    topPower n a i = 2^n-1 + 2^n * a i := by
  rw [topPower,Finsupp.add_apply,block_mem (Finset.mem_univ i),Finsupp.nsmul_apply,smul_eq_mul]

theorem topPower_succ (n : ℕ) (a : σ →₀ ℕ) :
    topPower n (topIndex σ + (2:ℕ)•a) = topPower (n+1) a := by
  apply Finsupp.ext
  intro i
  rw [topPower_apply,topPower_apply,Finsupp.add_apply,top_apply,Finsupp.nsmul_apply,
    smul_eq_mul,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,pow_succ]
  have : 0 < (2:ℕ)^n := by positivity
  omega

theorem iterate_coeff (n : ℕ) (x : Poly σ K) (a : σ →₀ ℕ) :
    ((iterate (cartier K σ) n x).coeff a)^(2^n) = x.coeff (topPower n a) := by
  induction n generalizing a with
  | zero =>
    have he : topPower 0 a = a := by
      apply Finsupp.ext
      intro i
      rw [topPower_apply]
      simp
    rw [iterate_zero,he,pow_zero,pow_one]
  | succ n ih =>
    rw [iterate_succ,cartier_coeff,pow_succ',pow_mul]
    have h (y : K) : (root K 1 y)^2 = y :=
      RingEquiv.apply_symm_apply (RingEquiv.ofBijective (iterateFrobenius K 2 1)
        ⟨iterateFrobenius_inj K 2 1,fun x =>
          IsAlgClosed.exists_pow_nat_eq x (by positivity)⟩) y
    rw [h,ih,topPower_succ]

theorem cartier_at {x : Poly σ K} (hx : x ≠ 0) {n : ℕ} (hn : x.totalDegree < 2^n) :
    ∃ y : Poly σ K, iterate (cartier K σ) n (x*y) = 1 := by
  classical
  obtain ⟨a,ha⟩ := support_nonempty.mpr hx
  have hlt {b : σ →₀ ℕ} (hb : x.coeff b ≠ 0) (i : σ) : b i < 2^n :=
    ((le_degreeOf_of_mem_support i (mem_support_iff.mpr hb)).trans
      (degreeOf_le_totalDegree x i)).trans_lt hn
  let c := block (Finset.univ : Finset σ) (2^n-1)
  let d := c-a
  have hac : a ≤ c := fun i => by
    unfold c
    rw [block_mem (Finset.mem_univ i)]
    exact Nat.le_sub_one_of_lt (hlt (mem_support_iff.mp ha) i)
  have hd (b : σ →₀ ℕ) : topPower n b = d + (a + (2^n:ℕ)•b) := by
    unfold d
    rw [← add_assoc,tsub_add_cancel_of_le hac]
    rfl
  refine ⟨monomial d (x.coeff a)⁻¹,?_⟩
  apply MvPolynomial.ext
  intro b
  apply iterateFrobenius_inj K 2 n
  rw [iterateFrobenius_def,iterate_coeff,coeff_one,hd,mul_comm,coeff_monomial_mul]
  by_cases hb : 0 = b
  · rw [ite_eq_left hb,← hb,smul_zero,add_zero,inv_mul_cancel₀ (mem_support_iff.mp ha),map_one]
  have hz : x.coeff (a + (2^n:ℕ)•b) = 0 := by
    by_contra h
    apply hb
    apply Finsupp.ext
    intro i
    have hh := hlt h i
    simp only [Finsupp.add_apply,Finsupp.nsmul_apply,smul_eq_mul] at hh
    by_contra hi
    have := Nat.le_mul_of_pos_right (2^n) (Nat.pos_of_ne_zero (Ne.symm hi))
    omega
  rw [hz,mul_zero,ite_eq_right hb,map_zero]

theorem cartier_exhaustive (K σ : Type) [Field K] [CharP K 2] [IsAlgClosed K] [Fintype σ] :
    Exhaustive (cartier K σ) := by
  refine ⟨cartier_linear,fun x hx => ?_,?_⟩
  · exact ⟨x.totalDegree,cartier_at hx Nat.lt_two_pow_self⟩
  obtain ⟨y,hy⟩ := cartier_at (one_ne_zero : (1:Poly σ K) ≠ 0)
    (by rw [totalDegree_one];decide : (1:Poly σ K).totalDegree < 2^1)
  exact ⟨_,hy⟩

end CharTwo.Vertex.FRegular
