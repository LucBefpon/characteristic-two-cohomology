import CharTwo.VertexFResidue

/-!
# The shift of the Cartier generator

For a graded normalization in degree d with top Artinian degree N,
the constant term of the scalar trace occurs in degree N. Multiplying
a top class by the product of all parameters and applying the Cartier
identity yields one inequality for N. Applying the identity to a square
times a homogeneous preimage of 1 yields the reverse inequality.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open MvPolynomial Regular Free
set_option autoImplicit false

variable {σ K R : Type} [Field K] [CommRing R] [Algebra K R]
    {d N D : ℕ} {H : ℤ → R → Prop} {r : σ → R} {f : R →+ R}
    (G : Grading (algebraMap K R) H)

/-- The shifted homogeneity of a Cartier operator, allowing zero values. -/
def Shift (H : ℤ → R → Prop) (D : ℕ) (f : R →+ R) : Prop :=
  ∀ q x, H q x → f x ≠ 0 → ∃ j : ℤ, H j (f x) ∧ q = 2*j+D

include G in
theorem Shift.project (hf : Shift H D f) (j : ℤ) (x : R) :
    G.proj j (f x) = f (G.proj (2*j+D) x) := by
  obtain ⟨S,hS⟩ := G.decompose x
  rw [← hS,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [G.on_pure (G.homogeneous q x)]
  by_cases hz : f (G.proj q x) = 0
  · rw [hz,map_zero]
    split <;> simp only [hz,map_zero]
  obtain ⟨k,hk,hq⟩ := hf q _ (G.homogeneous q x) hz
  rw [G.on_pure hk]
  by_cases h : j = k
  · rw [ite_eq_left h,ite_eq_left (by omega)]
  rw [ite_eq_right h,ite_eq_right (by omega),map_zero]

include G in
theorem Shift.unit (hf : Shift H D f) (hu : ∃ x, f x = 1) :
    ∃ x, H D x ∧ f x = 1 := by
  obtain ⟨x,hx⟩ := hu
  have hh := hf.project G 0 x
  have h1 : H 0 1 := by simpa only [map_one] using G.scalar 1
  rw [hx,G.fixed h1,mul_zero,zero_add] at hh
  exact ⟨_,G.homogeneous _ _,hh.symm⟩

variable [Fintype σ] [Algebra (Poly σ K) R]
    (he : ∀ p : Poly σ K, algebraMap (Poly σ K) R p = aeval r p)
    (m : R →ₗ[Poly σ K] Poly σ K)

include G he in
theorem coeff_bound (hr : ∀ i, H d (r i)) (hu : VanishAbove (generated r Finset.univ) H N)
    {q : ℤ} {x : R} (hx : H q x) (a : σ →₀ ℕ)
    (hq : (N : ℤ) + d * ((Finsupp.degree a : ℕ) : ℤ) < q) : (m x).coeff a = 0 := by
  classical
  suffices aux : ∀ k : ℕ, ∀ b : σ →₀ ℕ, Finsupp.degree b < k → ∀ j : ℤ, ∀ z : R, H j z →
      (N : ℤ) + d * ((Finsupp.degree b : ℕ) : ℤ) < j → (m z).coeff b = 0 from
    aux _ _ (Nat.lt_succ_self _) _ _ hx hq
  intro k
  induction k with
  | zero => intro b hb;omega
  | succ k ih =>
    intro b hb j z hz hj
    have hpos : (0:ℤ) ≤ d * ((Finsupp.degree b : ℕ) : ℤ) :=
      mul_nonneg (by omega) (by omega)
    obtain ⟨y,hy⟩ := generated_sum (hu (by omega) hz)
    have hh := congrArg (G.proj j) hy
    rw [G.fixed hz,map_sum] at hh
    rw [hh,map_sum,coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [G.times (hr i),parameter he,coeff_X_mul']
    split
    · next hi =>
        have hle : Finsupp.single i 1 ≤ b := Finsupp.single_le_iff.mpr
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        have hd := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
        rw [map_add,Finsupp.degree_single] at hd
        apply ih _ (by omega) _ _ (G.homogeneous _ _)
        rw [← hd,Nat.cast_add,Nat.cast_one,mul_add,mul_one] at hj
        omega
    rfl

include G he in
theorem product_degree (hr : ∀ i, H d (r i)) :
    H ((d : ℤ) * Fintype.card σ)
      (algebraMap (Poly σ K) R (monomial (topIndex σ) 1)) := by
  have h := G.prod (q := fun _ => (d : ℤ)) Finset.univ hr
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at h
  rw [he,aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simpa only [top_apply,pow_one] using h

variable [CharP K 2] [IsAlgClosed K]

include G he in
theorem shift_lower (hr : ∀ i, H d (r i)) (hf : Shift H D f)
    (hm : ∀ x, cartier K σ (m x) = m (f x))
    (hu : VanishAbove (generated r Finset.univ) H N)
    {t : R} (ht : H N t) (hn : constantCoeff (m t) ≠ 0) :
    (d:ℤ) * Fintype.card σ ≤ D + (N:ℤ) := by
  let p := monomial (topIndex σ) (1:K)
  let z := algebraMap (Poly σ K) R p * t
  have hz : H ((d:ℤ) * Fintype.card σ + N) z := G.multiply (product_degree G he hr) ht
  have h0 : constantCoeff (m (f z)) ≠ 0 := by
    rw [← hm,constantCoeff_eq,cartier_const]
    intro h
    have h' := (root K 1).injective (h.trans (map_zero _).symm)
    unfold z p at h'
    rw [← Algebra.smul_def,map_smul,smul_eq_mul] at h'
    have hh := coeff_monomial_mul 0 (topIndex σ) (1:K) (m t)
    rw [add_zero,one_mul] at hh
    rw [hh,← constantCoeff_eq] at h'
    exact hn h'
  have h1 : f z ≠ 0 := fun h => h0 (by rw [h,map_zero,map_zero])
  obtain ⟨j,hj,heq⟩ := hf _ _ hz h1
  have hle : j ≤ N := le_of_not_gt (fun h =>
    h0 (scalarTrace_zero he m (hu h hj)))
  omega

include G he in
theorem shift_upper (hr : ∀ i, H d (r i)) (hf : Shift H D f) (hl : Exhaustive f)
    (hm : ∀ x, cartier K σ (m x) = m (f x))
    (hu : VanishAbove (generated r Finset.univ) H N)
    {t : R} (ht : H N t) (hn : constantCoeff (m t) ≠ 0) :
    D + (N:ℤ) ≤ (d:ℤ) * Fintype.card σ := by
  obtain ⟨y,hy,heq⟩ := hf.unit G hl.onto
  have hz := G.multiply (G.power ht 2) hy
  have h0 : constantCoeff (cartier K σ (m (t^2*y))) ≠ 0 := by
    rw [hm,hl.linear.square,heq,mul_one]
    exact hn
  rw [constantCoeff_eq,cartier_const] at h0
  by_contra! h
  have hh := coeff_bound G he m hr hu hz (topIndex σ)
  rw [top_degree] at hh
  exact h0 (by rw [hh (by norm_num;omega),map_zero])

end CharTwo.Vertex.FRegular
