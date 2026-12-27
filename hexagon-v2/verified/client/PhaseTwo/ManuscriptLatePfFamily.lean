import PhaseTwo.ManuscriptLatePfScalars

/-! # Corollary 12.2, the list of equations and their homogeneous pieces -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable [CharP K 2]

/-- An equation before eliminating the paired coefficient.
Upper triangular entries always exclude the diagonal. -/
inductive Eqn (n : ℕ)
| vec (i : Letter n)
| mat (i j : Letter n) (lt : i < j)
| coeff (s : ℕ) (pos : 1 ≤ s) (le : s ≤ n)

def expr (P : Mat n R) (v : Letter n → R) : Eqn n → R
| .vec i => (P * sympJ R n).mulVec v i
| .mat i j _ => (P * sympJ R n * P) i j
| .coeff j _ _ => scalar P j

def degree : Eqn n → ℕ
| .vec _ | .mat .. => 2
| .coeff j _ _ => j

def equation (K : Type) [Field K] : Eqn n → Polys K n :=
  expr (spGenP K n) (spGenV K n)

def ideal (K : Type) [Field K] (F : Eqn n → Prop) : Ideal (Polys K n) :=
  Ideal.span {x | ∃ q, F q ∧ x = equation K q}

def retain (a : Fin n) : Eqn n → Prop
| .vec _ => True
| .mat i j _ => ¬ (i = e a ∧ j = f a)
| .coeff j _ _ => Wanted n j

def structural : Eqn n → Prop
| .vec _ | .mat .. => True
| .coeff .. => False

omit [CharP K 2] in
theorem member {K : Type} [Field K] {F : Eqn n → Prop} {q : Eqn n} (hq : F q) :
    equation K q ∈ ideal K F := Ideal.subset_span ⟨q,hq,rfl⟩

omit [CharP K 2] in
theorem family_test (φ : Polys K n →+* R) (F : Eqn n → Prop) :
    ideal K F ≤ RingHom.ker φ ↔ ∀ q, F q → φ (equation K q) = 0 := by
  refine ⟨fun h _ hq => h (member hq),fun h => Ideal.span_le.mpr ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact h q hq

theorem expr_map [CharP R 2] [CharP S 2] (φ : R →+* S) (h : Alternating P)
    (v : Letter n → R) (q : Eqn n) :
    φ (expr P v q) = expr (P.map φ) (fun i => φ (v i)) q := by
  cases q with
  | vec i => exact eval_vec φ P v i
  | mat i j _ => exact eval_mat φ P i j
  | coeff j _ _ => exact scalar_map h φ j

theorem eval_eqn [Algebra K R] [CharP R 2] (h : Alternating P)
    (v : Letter n → R) (q : Eqn n) :
    evaluation K P v (equation K q) = expr P v q := by
  have he := expr_map (evaluation K P v).toRingHom (generic K n) (spGenV K n) q
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,eval_p h,eval_v] at he
  exact he

theorem expr_scale [CharP R 2] (h : Alternating P) (v : Letter n → R)
    (x : R) (q : Eqn n) :
    expr (x • P) (fun i => x * v i) q = expr P v q * x ^ degree q := by
  cases q with
  | vec i =>
    simp only [expr,degree,mul_vector,Matrix.smul_apply,smul_eq_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  | mat i j _ =>
    simp only [expr,degree,mul_matrix,Matrix.smul_apply,smul_eq_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  | coeff j _ _ => rw [expr,expr,degree,scalar_scale h,mul_comm]

def stretch (K : Type) [Field K] (n : ℕ) : Polys K n →ₐ[K] Polynomial (Polys K n) :=
  evaluation K ((Polynomial.X : Polynomial (Polys K n)) • (spGenP K n).map Polynomial.C)
    (fun i => Polynomial.X * Polynomial.C (spGenV K n i))

theorem stretch_eqn (q : Eqn n) :
    stretch K n (equation K q) =
      Polynomial.C (equation K q) * Polynomial.X ^ degree q := by
  rw [stretch,eval_eqn (scaled _ ((generic K n).map Polynomial.C) _),
    expr_scale ((generic K n).map Polynomial.C),← expr_map Polynomial.C (generic K n)]
  rfl

def piece (j : ℕ) (x : Polys K n) : Polys K n := (stretch K n x).coeff j

theorem piece_mul (x : Polys K n) (q : Eqn n) (j : ℕ) :
    piece j (x * equation K q) =
      if degree q ≤ j then piece (j-degree q) x * equation K q else 0 := by
  rw [piece,map_mul,stretch_eqn,← mul_assoc,Polynomial.coeff_mul_X_pow',
    mul_comm _ (Polynomial.C _),Polynomial.coeff_C_mul,mul_comm (equation K q)]
  rfl

theorem piece_self (q : Eqn n) :
    piece (degree q) (equation K q) = equation K q := by
  rw [piece,stretch_eqn,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]

end
end PhaseTwo.ManuscriptLate.Pf
