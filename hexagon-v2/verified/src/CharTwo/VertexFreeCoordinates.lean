import CharTwo.VertexFree

/-!
# Polynomial coordinates of a weighted presentation

The monomial basis provides explicit coordinate maps. Their homogeneity
and the action of every parameter are proved from the basis definition.
-/

noncomputable section
namespace CharTwo.Vertex.Free.Presentation

open MvPolynomial Regular
set_option autoImplicit false

variable {σ K R B : Type} [Field K] [CommRing R] [Algebra K R] [Fintype σ]
  {H : ℤ → R → Prop} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
  (P : Presentation K H d w r g)

def coord (P : Presentation K H d w r g) (b : B) : R →ₗ[K] Poly σ K where
  toFun x := AddMonoidAlgebra.ofCoeff
    ((P.basis.repr x).comapDomain (Prod.mk b) (Prod.mk_right_injective b).injOn)
  map_add' x y := by
    apply MvPolynomial.ext
    intro a
    change (P.basis.repr (x+y)) (b,a) = P.basis.repr x (b,a) + P.basis.repr y (b,a)
    rw [map_add,Finsupp.add_apply]
  map_smul' c x := by
    apply MvPolynomial.ext
    intro a
    change (P.basis.repr (c • x)) (b,a) = c • P.basis.repr x (b,a)
    rw [map_smul,Finsupp.smul_apply]

theorem coord_coeff (b : B) (x : R) (a : σ →₀ ℕ) :
    (P.coord b x).coeff a = P.basis.repr x (b,a) := rfl

theorem coord_ext {x y : R} (h : ∀ b, P.coord b x = P.coord b y) : x = y := by
  apply P.basis.repr.injective
  ext ⟨b,a⟩
  exact congrArg (fun p : Poly σ K => p.coeff a) (h b)

theorem coord_word [DecidableEq B] (b j : B) (a : σ →₀ ℕ) :
    P.coord b (word r g (j,a)) = if b = j then monomial a 1 else 0 := by
  classical
  apply MvPolynomial.ext
  intro t
  rw [P.coord_coeff,← P.basis_eq,Module.Basis.repr_self_apply]
  simp only [Prod.mk.injEq]
  by_cases he : b = j
  · subst j
    rw [ite_eq_left rfl,coeff_monomial]
    simp
  rw [ite_eq_right he,ite_eq_right (fun h => he h.1.symm)]
  rfl

theorem coord_parameter (b : B) (i : σ) (x : R) :
    P.coord b (r i * x) = X i * P.coord b x := by
  classical
  have hx : x ∈ Submodule.span K (Set.range (word r g)) := by rw [P.spanning];trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j,a⟩,rfl⟩ := hx
    rw [← word_succ,P.coord_word,P.coord_word]
    split
    · rw [X,monomial_mul_monomial,one_mul]
    rw [mul_zero]
  | zero => rw [mul_zero,map_zero,mul_zero]
  | add _ _ _ _ hx hy => rw [mul_add,map_add,map_add,hx,hy,mul_add]
  | smul c x _ hx => rw [mul_smul_comm,map_smul,map_smul,hx,mul_smul_comm]

theorem coord_power (b : B) (i : σ) (n : ℕ) (x : R) :
    P.coord b (r i ^ n * x) = X i ^ n * P.coord b x := by
  induction n with
  | zero => rw [pow_zero,one_mul,pow_zero,one_mul]
  | succ n ih => rw [pow_succ',mul_assoc,P.coord_parameter,ih,pow_succ',mul_assoc]

theorem coord_eval [DecidableEq B] (b j : B) (f : Poly σ K) :
    P.coord b (aeval r f * g j) = if b = j then f else 0 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,← Algebra.smul_def,map_smul,← word_zero r g j,P.coord_word]
    split
    · rw [monomial_zero',smul_eq_C_mul,map_one,mul_one]
    rw [smul_zero]
  | add p q hp hq =>
    rw [map_add,add_mul,map_add,hp,hq]
    split <;> simp
  | mul_X p i hp =>
    rw [map_mul (aeval r),aeval_X,mul_comm (aeval r p),mul_assoc,P.coord_parameter,hp]
    split <;> simp [mul_comm]

theorem coord_grade (G : Grading (algebraMap K R) H) {q : ℤ} {x : R}
    (hx : H q x) (b : B) (a : σ →₀ ℕ) (ha : (P.coord b x).coeff a ≠ 0) :
    (d : ℤ) * Finsupp.degree a + w b = q := by
  have he := P.project_repr G q x (b,a)
  rw [G.fixed hx] at he
  by_cases heq : q = (weight d w ((b,a) : Key σ B) : ℤ)
  · simpa only [weight,Nat.cast_mul,Nat.cast_add] using heq.symm
  rw [ite_eq_right heq] at he
  exact (ha he).elim

variable [Fintype B]

theorem coord_combine (f : B → Poly σ K) (b : B) :
    P.coord b (combine (algebraMap K R) r g f) = f b := by
  classical
  change P.coord b (∑ j, aeval r (f j) * g j) = f b
  rw [map_sum]
  simp only [P.coord_eval,Fintype.sum_ite_eq]

theorem combine_coord (x : R) :
    combine (algebraMap K R) r g (fun b => P.coord b x) = x := by
  apply P.coord_ext
  exact fun b => P.coord_combine _ b

include P in
theorem high_mem (G : Grading (algebraMap K R) H) {q : ℤ} {x : R}
    (hx : H q x) (hq : ∀ b, (w b : ℤ) < q) : x ∈ generated r Finset.univ := by
  rw [← P.combine_coord x]
  apply combine_mem
  intro b a ha
  have hz : a = 0 := Finsupp.ext fun i => ha i (Finset.mem_univ _)
  by_contra hn
  have hd := P.coord_grade G hx b a hn
  rw [hz,map_zero,Nat.cast_zero,mul_zero,zero_add] at hd
  exact (hq b).ne hd

include P in
theorem positive_radical (G : Grading (algebraMap K R) H) {q : ℤ} {x : R}
    (hx : H q x) (hq : 0 < q) : x ∈ (generated r Finset.univ).radical := by
  let n := Finset.univ.sup w
  refine ⟨n+1,P.high_mem G (G.power hx (n+1)) ?_⟩
  intro b
  have hb : w b ≤ n := Finset.le_sup (f := w) (Finset.mem_univ b)
  have hk := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega)
    (show 0 ≤ ((n+1 : ℕ) : ℤ) by omega)
  rw [mul_one] at hk
  omega

end CharTwo.Vertex.Free.Presentation
