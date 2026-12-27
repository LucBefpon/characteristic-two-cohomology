import PhaseTwo.ACLine

/-! # Length bounds for the root strings through an extremal section -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


variable {μ : F.P} {f : A}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem shift_norm (ha : a ∈ d.roots) (μ : F.P) (n : ℤ) :
    d.metric (μ+n • a) (μ+n • a) =
      d.metric μ μ + n * (n + Lattice.pair μ (d.coroot a)) * d.metric a a := by
  rw [index_metric_add,d.metric_symm μ (μ+_),index_metric_add,metric_smul,
    metric_smul,d.metric_symm a (μ+_),index_metric_add,metric_smul,d.metric_symm a μ]
  have he := d.metric_pair ha μ
  linear_combination -n * he

def Truncated (p : F.Parameter a) (f : A) (m : ℕ) : Prop :=
  ∀ n : ℕ, m < n → lineCoeff p n f = 0

theorem SectionWeight.truncate (h : SectionWeight d lam μ f) (red : G.Reductive)
    (p : F.Parameter a) (m : ℕ)
    (hn : ∀ n : ℕ, m < n → d.metric lam lam < d.metric (μ+n • a) (μ+n • a)) :
    Truncated p f m := by
  intro n hmn
  by_contra hne
  exact (hn n hmn).not_ge ((h.line p (G.separating_of_smooth red.smooth) n).bound red hne)

theorem Extreme.plus_bound (h : Extreme d lam μ f) (red : G.Reductive) (r : d.Root a)
    (ha : a ∈ d.roots) {m : ℕ} (hm : -(m : ℤ) ≤ Lattice.pair μ (d.coroot a)) :
    Truncated r.plus f m := by
  apply h.toSectionWeight.truncate red
  intro n hn
  rw [← natCast_zsmul (n := n),shift_norm ha,h.norm]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (by omega) (by omega))
    (d.metric_pos ((d.positive _).mp ha).1))

theorem Extreme.minus_bound (h : Extreme d lam μ f) (red : G.Reductive) (r : d.Root a)
    (ha : a ∈ d.roots) {m : ℕ} (hm : Lattice.pair μ (d.coroot a) ≤ (m : ℤ)) :
    Truncated r.minus f m := by
  apply h.toSectionWeight.truncate red
  intro n hn
  rw [← natCast_zsmul (n := n),smul_neg,← neg_smul,shift_norm ha,h.norm]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos_of_neg_of_neg (by omega) (by omega))
    (d.metric_pos ((d.positive _).mp ha).1))

variable {p : F.Parameter a}

omit [Algebra.FiniteType K A] in
theorem action_eval (p : F.Parameter a) (t : K) (g : G.Point K) (f : A) :
    g.eval (G.regularL (p.u t) f) = (linePoly p f g).eval t := by
  rw [← G.regular_apply,regular_left,p.involution,linePoly_eval]
  rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Truncated.coeff {m : ℕ} (h : Truncated p f m) (g : G.Point K) {n : ℕ} (hn : m < n) :
    (linePoly p f g).coeff n = 0 := by
  rw [← lineCoeff_eval,h n hn,map_zero]

omit [Algebra.FiniteType K A]

theorem Truncated.constant (h : Truncated p f 0) (sep : G.separating) (t : K) :
    G.regularL (p.u t) f = f := by
  apply sep
  intro g
  have hp : linePoly p f g = C (g.eval f) := by
    ext n
    cases n with
    | zero => rw [linePoly_zero,coeff_C_zero]
    | succ n => rw [h.coeff g (by omega),coeff_C,ite_eq_right (by omega)]
  rw [action_eval,hp,eval_C]

theorem Truncated.linear (h : Truncated p f 1) (sep : G.separating) (t : K) :
    G.regularL (p.u t) f = f + t • lineCoeff p 1 f := by
  apply sep
  intro g
  have hp : linePoly p f g = C (g.eval f) + C (g.eval (lineCoeff p 1 f)) * X := by
    ext n
    rw [coeff_add,coeff_C,coeff_C_mul_X,lineCoeff_eval]
    by_cases h0 : n = 0
    · subst n; simp [linePoly_zero]
    by_cases h1 : n = 1
    · subst n; simp
    rw [h.coeff g (by omega),ite_eq_right h0,ite_eq_right h1,zero_add]
  rw [action_eval,hp,eval_add,eval_C,eval_mul,eval_C,eval_X,map_add,map_smul,smul_eq_mul,mul_comm]

theorem Truncated.quadratic (h : Truncated p f 2) (sep : G.separating) (t : K) :
    G.regularL (p.u t) f = f + t • lineCoeff p 1 f + t^2 • lineCoeff p 2 f := by
  apply sep
  intro g
  have hp : linePoly p f g = C (g.eval f) + C (g.eval (lineCoeff p 1 f)) * X +
      C (g.eval (lineCoeff p 2 f)) * X^2 := by
    ext n
    rw [coeff_add,coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow,lineCoeff_eval,lineCoeff_eval]
    by_cases h0 : n = 0
    · subst n; simp [linePoly_zero]
    by_cases h1 : n = 1
    · subst n; simp
    by_cases h2 : n = 2
    · subst n; simp
    rw [h.coeff g (by omega),ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,zero_add,zero_add]
  rw [action_eval,hp]
  simp only [eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_smul,smul_eq_mul]
  ring

end
end CharTwo.PhaseTwo.AC
