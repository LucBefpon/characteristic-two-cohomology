import PhaseTwo.ManuscriptLinearMinimalStretch

/-! # Degree projection and the necessity of the selected scalar relations -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

omit [CharP K 2] in
theorem constant (x : Poly n K) : ∃ c : K, piece 0 x = MvPolynomial.C c := by
  rw [piece,Polynomial.coeff_zero_eq_eval_zero]
  induction x using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c,?_⟩
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes]
    exact Polynomial.eval_C
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,Polynomial.eval_add,ha,hb,map_add]⟩
  | mul_X x i _ =>
    exact ⟨0,by rw [map_mul,stretch_X,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
      zero_mul,mul_zero,map_zero]⟩

omit [CharP K 2] in
theorem project {J : Ideal (Poly n K)} {F : Eqn n → Prop} (j : ℕ) (y : Poly n K)
    (h : ∀ q, F q → ∀ x : Poly n K,
      ∃ c : K, piece j (x * equation K q) - MvPolynomial.C c * y ∈ J)
    {z : Poly n K} (hz : z ∈ generated K F) :
    ∃ c : K, piece j z - MvPolynomial.C c * y ∈ J := by
  have k : ∀ a : Poly n K, ∃ c : K, piece j (a*z) - MvPolynomial.C c * y ∈ J := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q,hq,rfl⟩ := hx
      exact h q hq
    | zero =>
      intro a
      exact ⟨0,by simp [piece]⟩
    | add x y' _ _ hx hy =>
      intro a
      obtain ⟨u,hu⟩ := hx a
      obtain ⟨v,hv⟩ := hy a
      have he : piece j (a * (x+y')) = piece j (a*x) + piece j (a*y') := by
        rw [mul_add,piece,map_add,Polynomial.coeff_add]
        rfl
      exact ⟨u+v,by rw [he,map_add,add_mul,add_sub_add_comm]; exact J.add_mem hu hv⟩
    | smul b x _ hx =>
      intro a
      rw [smul_eq_mul,← mul_assoc]
      exact hx _
  simpa only [one_mul] using k 1

theorem piece_mem {J : Ideal (Poly n K)} {F : Eqn n → Prop} (j : ℕ)
    (h : ∀ q, F q → degree q ≤ j → equation K q ∈ J)
    {z : Poly n K} (hz : z ∈ generated K F) : piece j z ∈ J := by
  have hc (q) (hq : F q) (x : Poly n K) :
      ∃ c : K, piece j (x * equation K q) - MvPolynomial.C c * 0 ∈ J := by
    refine ⟨0,?_⟩
    rw [mul_zero,sub_zero,piece_mul]
    split
    · exact J.mul_mem_left _ (h q hq ‹_›)
    exact J.zero_mem
  obtain ⟨_,he⟩ := project j 0 hc hz
  rwa [mul_zero,sub_zero] at he

def before (K : Type) [Field K] (n s : ℕ) : Ideal (Poly n K) :=
  Ideal.span (glSquareZeroRel K n ∪ {x | ∃ j, 0 < j ∧ j < s ∧ x = glCharCoeff K n j})

omit [CharP K 2] in
theorem before_mem {s : ℕ} (q : Eqn n)
    (hq : structural q ∨ degree q < s) : equation K q ∈ before K n s := by
  apply Ideal.subset_span
  cases q with
  | mat i j => exact .inl ⟨i,j,rfl⟩
  | coeff j hj he =>
    exact .inr ⟨j,hj,hq.resolve_left id,rfl⟩

theorem necessary_scalar {s : ℕ} (hs : Wanted n s) :
    glCharCoeff K n s ∉ generated K (fun q => q ≠ .coeff s hs.bounds.1 hs.bounds.2) := by
  obtain ⟨r,rfl,hr⟩ := hs
  intro hm
  apply gl_n_minimal_scalar_independent (K := K) n r hr
  have hb : Wanted n (2^r) := ⟨r,rfl,hr⟩
  let q : Eqn n := .coeff _ hb.bounds.1 hb.bounds.2
  have he : glCharCoeff K n (2^r) = equation K q := rfl
  rw [he] at hm ⊢
  rw [← piece_self q]
  apply piece_mem (J := before K n (2^r)) _ _ hm
  intro t ht hd
  apply before_mem
  cases t with
  | mat _ _ => exact .inl trivial
  | coeff j hj hj' =>
    have hn : j ≠ 2^r := by
      rintro rfl
      exact ht rfl
    exact .inr (lt_of_le_of_ne hd hn)

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
