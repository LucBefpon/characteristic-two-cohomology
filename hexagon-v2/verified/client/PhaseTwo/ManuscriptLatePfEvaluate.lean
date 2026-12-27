import PhaseTwo.ManuscriptLatePfPolynomial

/-! # Corollary 12.2, testing the relations in arbitrary algebras -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
abbrev Polys (K : Type) [Field K] (n : ℕ) := MvPolynomial (SpVar n) K

def evaluation (K : Type) [Field K] [Algebra K R] (P : Mat n R) (v : Letter n → R) :
    Polys K n →ₐ[K] R := MvPolynomial.aeval (fun
  | SpVar.vec i => v i
  | SpVar.mat i j _ => P i j)

theorem eval_p [Algebra K R] (h : Alternating P) (v : Letter n → R) :
    (spGenP K n).map (evaluation K P v) = P := by
  ext i j
  simp only [spGenP,Matrix.map_apply,Matrix.of_apply,evaluation]
  split_ifs with h₁ h₂
  · rw [MvPolynomial.aeval_X]
  · rw [MvPolynomial.aeval_X]
    exact h.symm _ _
  have : i = j := by omega
  rw [map_zero,this,h.diag]

theorem eval_v [Algebra K R] (P : Mat n R) (v : Letter n → R) :
    (fun i => evaluation K P v (spGenV K n i)) = v := by
  funext i
  rw [evaluation,spGenV,MvPolynomial.aeval_X]

theorem eval_mat (φ : R →+* S) (P : Mat n R) (i j : Letter n) :
    φ ((P * sympJ R n * P) i j) =
      (P.map φ * sympJ S n * P.map φ) i j := by
  simp only [mul_matrix,map_sum,map_add,map_mul,Matrix.map_apply]

theorem eval_vec (φ : R →+* S) (P : Mat n R) (v : Letter n → R) (i : Letter n) :
    φ ((P * sympJ R n).mulVec v i) =
      (P.map φ * sympJ S n).mulVec (fun j => φ (v j)) i := by
  simp only [mul_vector,map_sum,map_add,map_mul,Matrix.map_apply]

theorem matrix_test (φ : Polys K n →+* R) :
    Ideal.span (spMatrixRel K n) ≤ RingHom.ker φ ↔
      ((spGenP K n).map φ * sympJ R n).mulVec (fun i => φ (spGenV K n i)) = 0 ∧
      (spGenP K n).map φ * sympJ R n * (spGenP K n).map φ = 0 := by
  rw [Ideal.span_le]
  constructor
  · intro h
    constructor
    · funext i
      rw [← eval_vec]
      exact h (Or.inl ⟨i,rfl⟩)
    ext i j
    rw [← eval_mat]
    exact h (Or.inr ⟨i,j,rfl⟩)
  rintro ⟨hv,hp⟩ _ (⟨i,rfl⟩|⟨i,j,rfl⟩)
  · rw [SetLike.mem_coe,RingHom.mem_ker,eval_vec,hv,Pi.zero_apply]
  rw [SetLike.mem_coe,RingHom.mem_ker,eval_mat,hp,Matrix.zero_apply]

omit [DecidableEq α] in
theorem scaled (P : Matrix α α R) (h : Alternating P) (x : R) :
    Alternating (x • P) := by
  constructor
  · intro i j
    rw [Matrix.smul_apply,Matrix.smul_apply,h.symm]
  intro i
  simp [h.diag]

variable [CharP R 2]

theorem vector_scale {ι : Type} [LinearOrder ι] [Fintype ι] {P : Matrix ι ι R}
    (h : Alternating P) (x : R) {s : Finset ι} (hs : s.card = 2*r) :
    (vector (x • P)).atSet s = x^r * (vector P).atSet s := by
  induction r generalizing s with
  | zero =>
    rw [card_eq_zero.mp (by omega : s.card = 0),vector_empty,vector_empty,pow_zero,one_mul]
  | succ r ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    rw [← insert_erase hi,(vector_solves (scaled P h x)).expand _ (notMem_erase _ _),
      (vector_solves h).expand _ (notMem_erase _ _),mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [ih (by rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega),Matrix.smul_apply,
      smul_eq_mul,pow_succ]
    ring

theorem scalar_scale (h : Alternating P) (x : R) (r : ℕ) :
    scalar (x • P) r = x^r * scalar P r := by
  rw [scalar,scalar,mul_sum]
  exact sum_congr rfl fun _ ha => vector_scale h x (by rw [pairs_card,mem_subsets.mp ha])

theorem first (h : Alternating P) :
    scalar P 1 = ∑ i, P (e i) (f i) := by
  rw [scalar,subsets,powersetCard_one,sum_map]
  refine sum_congr rfl fun i _ => ?_
  change (vector P).atSet (pairs (insert i ∅)) = _
  rw [pairs_insert,pairs_empty,insert_empty_eq,two h (e_ne_f i i)]

end
end PhaseTwo.ManuscriptLate.Pf
