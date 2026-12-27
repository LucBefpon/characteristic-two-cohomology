import PhaseTwo.ManuscriptLinearScalar

/-! # The GLₙ matrix and scalar relations in §12 -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

/-- Equations indexed before scalar selection and trace elimination. -/
inductive Eqn (n : ℕ)
| mat (i j : Fin n)
| coeff (s : ℕ) (pos : 1 ≤ s) (le : s ≤ n)

def degree : Eqn n → ℕ
| .mat .. => 2
| .coeff j _ _ => j

def expr (Y : Sq n R) : Eqn n → R
| .mat i j => (Y^2) i j
| .coeff j _ _ => Y.charpoly.coeff (n-j)

def equation (K : Type) [Field K] : Eqn n → Poly n K :=
  expr (glGenMatrix K n)

def generated (K : Type) [Field K] (F : Eqn n → Prop) : Ideal (Poly n K) :=
  Ideal.span {x | ∃ q, F q ∧ x = equation K q}

def retain (b : Fin n) : Eqn n → Prop
| .mat i j => ¬ (i = b ∧ j = b)
| .coeff j _ _ => Wanted n j

def structural : Eqn n → Prop
| .mat .. => True
| .coeff .. => False

omit [CharP K 2] in
theorem member {F : Eqn n → Prop} {q : Eqn n} (hq : F q) :
    equation K q ∈ generated K F := Ideal.subset_span ⟨q,hq,rfl⟩

omit [CharP K 2] in
theorem family_test (φ : Poly n K →+* R) (F : Eqn n → Prop) :
    generated K F ≤ RingHom.ker φ ↔ ∀ q, F q → φ (equation K q) = 0 := by
  refine ⟨fun h _ hq => h (member hq),fun h => Ideal.span_le.mpr ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact h q hq

theorem expr_map (φ : R →+* S) (Y : Sq n R) (q : Eqn n) :
    φ (expr Y q) = expr (Y.map φ) q := by
  cases q with
  | mat i j => rw [expr,expr,sq,sq,← Matrix.map_mul]; rfl
  | coeff s _ _ => rw [expr,expr,Matrix.charpoly_map,Polynomial.coeff_map]

def evaluation (K : Type) [Field K] [Algebra K R] (Y : Sq n R) : Poly n K →ₐ[K] R :=
  MvPolynomial.aeval fun i => Y i.1 i.2

omit [CharP K 2] in
theorem eval_eqn [Algebra K R] (Y : Sq n R) (q : Eqn n) :
    evaluation K Y (equation K q) = expr Y q := by
  have he : (glGenMatrix K n).map (evaluation K Y).toRingHom = Y :=
    Matrix.ext fun i j => MvPolynomial.aeval_X _ (i,j)
  exact (expr_map (evaluation K Y).toRingHom (glGenMatrix K n) q).trans
    (congrArg (fun z => expr z q) he)

theorem first [CharP R 2] (Y : Sq n R) (h : 1 ≤ n) :
    Y.charpoly.coeff (n-1) = ∑ i, Y i i := by
  rw [← scalar Y h,Pf.first (alternating Y)]
  simp

theorem polar_scale (Y : Sq n R) (x : R) : polar (x • Y) = x • polar Y := by
  ext i j
  rcases letter i with hi|hi <;> rcases letter j with hj|hj <;> rw [hi,hj] <;> simp

theorem expr_scale [CharP R 2] (Y : Sq n R) (x : R) (q : Eqn n) :
    expr (x • Y) q = expr Y q * x ^ degree q := by
  cases q with
  | mat i j =>
    rw [expr,expr,degree,smul_pow,Matrix.smul_apply,smul_eq_mul,mul_comm]
  | coeff j _ hj =>
    rw [expr,expr,degree,← scalar _ hj,← scalar _ hj,polar_scale,Pf.scalar_scale (alternating Y),
      mul_comm]

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
