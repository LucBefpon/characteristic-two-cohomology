import CharTwo.VertexFLocalization

/-!
# Strong F-regularity of a polynomial chart

For q a power of two, selecting the exponents congruent to a modulo q
and taking q-th roots of coefficients gives a Frobenius-linear map.
Choosing q above the degree of a given polynomial isolates any one of
its nonzero coefficients. The construction works in arbitrarily many
variables.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open MvPolynomial
set_option autoImplicit false

variable {σ K : Type} [Field K] [IsAlgClosed K] [CharP K 2]
    {e q : ℕ} {a : σ →₀ ℕ}

def root (K : Type) [Field K] [IsAlgClosed K] [CharP K 2] (e : ℕ) : K ≃+* K :=
  (RingEquiv.ofBijective (iterateFrobenius K 2 e)
    ⟨iterateFrobenius_inj K 2 e,fun x => IsAlgClosed.exists_pow_nat_eq x (by positivity)⟩).symm

theorem root_pow (e : ℕ) (x : K) : root K e (x^(2^e)) = x := by
  rw [← iterateFrobenius_def,root]
  exact RingEquiv.symm_apply_apply _ _

theorem exponent_injective (hq : 0 < q) (a : σ →₀ ℕ) :
    Function.Injective (fun b : σ →₀ ℕ => a+q•b) := by
  intro b c h
  have he := add_left_cancel h
  apply Finsupp.ext
  intro i
  have hh := DFunLike.congr_fun he i
  simp only [Finsupp.nsmul_apply,smul_eq_mul] at hh
  exact Nat.mul_left_cancel hq hh

theorem exponent_le (ha : ∀ i, a i < q) {b c : σ →₀ ℕ} (h : q•b ≤ a+q•c) : b ≤ c := by
  intro i
  by_contra! hn
  have h1 := Nat.mul_le_mul_left q (show c i + 1 ≤ b i from hn)
  rw [Nat.mul_add,Nat.mul_one] at h1
  have h2 := h i
  simp only [Finsupp.add_apply,Finsupp.nsmul_apply,smul_eq_mul] at h2
  have := ha i
  omega

def select (e : ℕ) (a : σ →₀ ℕ) (x : Poly σ K) : Poly σ K :=
  MvPolynomial.map (root K e).toRingHom
    (AddMonoidAlgebra.ofCoeff (x.coeff.comapDomain (fun b => a+(2^e:ℕ)•b)
      (exponent_injective (by positivity) a).injOn))

theorem coeff_select (e : ℕ) (a : σ →₀ ℕ) (x : Poly σ K) (b : σ →₀ ℕ) :
    (select e a x).coeff b = root K e (x.coeff (a+(2^e:ℕ)•b)) := by
  rw [select,coeff_map]
  rfl

theorem select_add (e : ℕ) (a : σ →₀ ℕ) (x y : Poly σ K) :
    select e a (x+y) = select e a x + select e a y := by
  apply MvPolynomial.ext
  intro b
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_select,coeff_select,coeff_select,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]

def extractor (e : ℕ) (a : σ →₀ ℕ) : Poly σ K →+ Poly σ K :=
  AddMonoidHom.mk' (select e a) (select_add e a)

theorem extractor_monomial (ha : ∀ i, a i < 2^e) (b : σ →₀ ℕ) (t : K) (y : Poly σ K) :
    select e a ((monomial b t)^(2^e)*y) = monomial b t * select e a y := by
  rw [monomial_pow]
  apply MvPolynomial.ext
  intro k
  rw [coeff_select]
  by_cases hk : b ≤ k
  · obtain ⟨z,rfl⟩ := exists_add_of_le hk
    rw [smul_add,add_left_comm,coeff_monomial_mul,coeff_monomial_mul,coeff_select,
      map_mul,root_pow]
  have hn : ¬(2^e:ℕ)•b ≤ a + (2^e:ℕ)•k := fun he => hk (exponent_le ha he)
  rw [coeff_monomial_mul',ite_eq_right hn,map_zero,coeff_monomial_mul',ite_eq_right hk]

theorem extractor_linear (ha : ∀ i, a i < 2^e) :
    FLinear e (extractor e a : Poly σ K →+ Poly σ K) := by
  intro x y
  induction x using MvPolynomial.induction_on' with
  | monomial b t => exact extractor_monomial ha b t y
  | add x z hx hz =>
    have he : (x+z)^(2^e) = x^(2^e)+z^(2^e) := map_add (iterateFrobenius _ 2 e) _ _
    rw [he,add_mul,map_add,hx,hz,add_mul]

theorem extractor_isolates {x : Poly σ K} (he : x.totalDegree < 2^e) (a : σ →₀ ℕ) :
    extractor e a x = C (root K e (x.coeff a)) := by
  classical
  apply MvPolynomial.ext
  intro b
  change (select e a x).coeff b = _
  rw [coeff_select,coeff_C]
  by_cases hb : 0 = b
  · rw [← hb,smul_zero,add_zero,ite_eq_left rfl]
  rw [ite_eq_right hb]
  have hz : x.coeff (a+(2^e:ℕ)•b) = 0 := by
    by_contra hn
    apply hb
    apply Finsupp.ext
    intro i
    have hh := (le_degreeOf_of_mem_support i (mem_support_iff.mpr hn)).trans
      (degreeOf_le_totalDegree x i)
    simp only [Finsupp.add_apply,Finsupp.nsmul_apply,smul_eq_mul] at hh
    by_contra! hi
    have h0 : b i ≠ 0 := Ne.symm hi
    have := Nat.le_mul_of_pos_right (2^e) (Nat.pos_of_ne_zero h0)
    simp only [Finsupp.zero_apply] at hi
    omega
  rw [hz,map_zero]

theorem split_of_unit {R : Type} [CommRing R] {f : R →+ R} {x : R}
    (hf : FLinear e f) (hu : IsUnit (f x)) : SplitAt x := by
  obtain ⟨y,hy⟩ := hu.exists_left_inv
  refine ⟨e,_,hf.scale (y^(2^e)),?_⟩
  change f (x * y^(2^e)) = 1
  rw [mul_comm,hf,hy]

theorem polynomial (K σ : Type) [Field K] [IsAlgClosed K] [CharP K 2] :
    Strong (Poly σ K) := by
  intro x hx
  obtain ⟨a,ha⟩ := support_nonempty.mpr hx
  let e := x.totalDegree
  have he : x.totalDegree < 2^e := Nat.lt_two_pow_self
  have hlt (i : σ) : a i < 2^e :=
    ((le_degreeOf_of_mem_support i ha).trans (degreeOf_le_totalDegree x i)).trans_lt he
  have hf : FLinear e (extractor e a : Poly σ K →+ Poly σ K) := extractor_linear hlt
  apply split_of_unit hf
  rw [extractor_isolates he]
  exact ((isUnit_iff_ne_zero.mpr (mem_support_iff.mp ha)).map (root K e)).map C

end CharTwo.Vertex.FRegular
