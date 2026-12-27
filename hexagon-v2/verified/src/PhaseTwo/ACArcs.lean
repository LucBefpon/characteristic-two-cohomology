import AstraSprint.Lines

/-!
# A cotangent criterion for regularity of the canonical exponential

Choose the polynomial integrations of lines. At the first order at which a coefficient
fails to be a regular function on the cone, a separating linear functional is a derivation
at the identity. Thus it suffices to test a family spanning the cotangent space.
-/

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

def path (red : G.Reductive) (x : Null G) : A →ₐ[K] K[X] :=
  (integration_arc red x).choose.family

theorem path_eval (red : G.Reductive) (x : Null G) (a : A) (t : K) :
    (path red x a).eval t = (line red x t).eval a := by
  rw [path, ← Arc.specialize_eval, (integration_arc red x).choose_spec.2]

theorem path_constant (red : G.Reductive) (x : Null G) (a : A) :
    (path red x a).coeff 0 = G.ε a := by
  rw [coeff_zero_eq_eval_zero, path_eval, line_zero, Point.one_eval,
    Algebra.algebraMap_self_apply]

theorem path_linear (red : G.Reductive) (x : Null G) (a : A) :
    (path red x a).coeff 1 = x.val.val.lin a := by
  obtain ⟨q,hq,he⟩ := regular_with_derivative red x a
  have h : path red x a = q := Polynomial.funext fun t => by rw [he, path_eval]
  rw [h, hq]

/-- A single bound on the degree for all square-zero vectors. -/
theorem path_bound (red : G.Reductive) (a : A) :
    ∃ n : ℕ, ∀ x : Null G, (path red x a).natDegree ≤ n := by
  let := red.domain
  obtain ⟨c,hi,hc,_⟩ := reference_line red
  refine ⟨(c.orbit.family a).natDegree, fun x => natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro n hn
  obtain ⟨L,hsq,_⟩ := square_extension (pull red (velocity c)) hi (coneEval x.val x.property)
  obtain ⟨q,hq,hq'⟩ := project_polynomial L (c.orbit.family a) n
  have he : path red x a = q := by
    apply Polynomial.funext
    intro t
    obtain ⟨b,hb⟩ := line_square red t a
    rw [path_eval, hq']
    symm
    apply frobenius_inj K 2
    refine (hsq _ b ?_).trans (hb x)
    apply G.separating_of_smooth red.smooth
    intro g
    rw [pull_apply, hb, line_translate, hc, c.orbit_at, map_pow, ← Point.extend_eval,
      map_mul, map_mul, map_inv, extend_generic, extend_base]
    rfl
  rw [he,hq,coeff_eq_zero_of_natDegree_lt hn,map_zero]

def coneFunctions (G : AffineGroup K A) : Subalgebra K (Null G → K) :=
  (AlgHom.pi (fun x : Null G => coneEval x.val x.property)).range

omit [IsAlgClosed K] in
theorem mem_coneFunctions (f : Null G → K) : f ∈ coneFunctions G ↔
    ∃ b : G.Cone, ∀ x : Null G, coneEval x.val x.property b = f x := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun x => congrFun hb x⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,funext hb⟩

def regularAt (red : G.Reductive) (n : ℕ) : Submodule K A where
  carrier := {a | (fun x : Null G => (path red x a).coeff n) ∈ coneFunctions G}
  zero_mem' := by
    change (fun x : Null G => (path red x 0).coeff n) ∈ coneFunctions G
    simp only [map_zero, coeff_zero]
    exact (coneFunctions G).zero_mem
  add_mem' := by
    intro a b ha hb
    change (fun x : Null G => (path red x (a+b)).coeff n) ∈ coneFunctions G
    simp only [map_add, coeff_add]
    exact (coneFunctions G).add_mem ha hb
  smul_mem' := by
    intro c a ha
    change (fun x : Null G => (path red x (c • a)).coeff n) ∈ coneFunctions G
    simp only [map_smul]
    exact (coneFunctions G).toSubmodule.smul_mem c ha

theorem regular_scalar (red : G.Reductive) (n : ℕ) (u : K) :
    algebraMap K A u ∈ regularAt red n := by
  change (fun x : Null G => (path red x (algebraMap K A u)).coeff n) ∈ coneFunctions G
  simp only [AlgHom.commutes, Polynomial.algebraMap_eq]
  exact (coneFunctions G).algebraMap_mem _

theorem regular_product (red : G.Reductive) {n : ℕ}
    (ih : ∀ i < n, ∀ a : A, a ∈ regularAt red i)
    {a b : A} (ha : G.ε a = 0) (hb : G.ε b = 0) :
    a*b ∈ regularAt red n := by
  let f := fun (p : ℕ × ℕ) (x : Null G) => (path red x a).coeff p.1 * (path red x b).coeff p.2
  have he : (fun x : Null G => (path red x (a*b)).coeff n) =
      ∑ p ∈ Finset.antidiagonal n, f p := by
    funext x
    simp only [map_mul, coeff_mul, Finset.sum_apply, f]
  change (fun x : Null G => (path red x (a*b)).coeff n) ∈ coneFunctions G
  rw [he]
  apply (coneFunctions G).sum_mem
  intro p hp
  have hs := Finset.mem_antidiagonal.mp hp
  by_cases hh : p.1 = 0
  · have hz : f p = 0 := by funext x; simp [f, hh, path_constant, ha]
    rw [hz]
    exact (coneFunctions G).zero_mem
  by_cases ht : p.2 = 0
  · have hz : f p = 0 := by funext x; simp [f, ht, path_constant, hb]
    rw [hz]
    exact (coneFunctions G).zero_mem
  exact (coneFunctions G).mul_mem (ih p.1 (by omega) a) (ih p.2 (by omega) b)

/-- The linear obstruction at the first missing order is a tangent vector. -/
theorem coefficient_obstruction (red : G.Reductive) {n : ℕ}
    (ih : ∀ i < n, ∀ a : A, a ∈ regularAt red i)
    {a : A} (ha : a ∉ regularAt red n) :
    ∃ v : G.lie, v ≠ 0 ∧ ∀ b ∈ regularAt red n, v.val.lin b = 0 := by
  obtain ⟨f,hf,hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have kill : ∀ b ∈ regularAt red n, f b = 0 := by
    intro b hb
    have hmem : f b ∈ Submodule.map f (regularAt red n) := ⟨b,hb,rfl⟩
    rwa [hg,Submodule.mem_bot] at hmem
  have h : (f : G.Dual) ∈ G.lie := by
    intro b c
    have hp := kill _ (regular_product red ih
      (a := b - algebraMap K A (G.ε b)) (b := c - algebraMap K A (G.ε c))
      (by simp) (by simp))
    rw [sub_mul, mul_sub, mul_sub, mul_comm b (algebraMap K A (G.ε c)),
      ← map_mul, map_sub, map_sub, map_sub, kill _ (regular_scalar red n _),
      ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hp
    change f (b*c) = G.ε b * f c + G.ε c * f b
    rw [sub_zero, sub_eq_zero, sub_eq_iff_eq_add] at hp
    exact hp
  refine ⟨⟨f,h⟩,fun he => hf ?_,kill⟩
  exact congrArg (fun u : G.lie => u.val.lin a) he

def RegularCoefficients (red : G.Reductive) (a : A) : Prop :=
  ∀ n, a ∈ regularAt red n

theorem regularCoefficients_of_cotangent (red : G.Reductive)
    (h : ∀ v : G.lie, (∀ a : A, RegularCoefficients red a → v.val.lin a = 0) → v = 0)
    (a : A) : RegularCoefficients red a := by
  intro n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_contra ha
    obtain ⟨v,hv,he⟩ := coefficient_obstruction red ih ha
    exact hv (h v fun b hb => he b (hb n))

theorem regular_of_coefficients (red : G.Reductive) {a : A} (h : RegularCoefficients red a) :
    ∃ b : G.Cone, ∀ x : Null G, coneEval x.val x.property b = (expPoint red x).val.eval a := by
  obtain ⟨n,hn⟩ := path_bound red a
  choose b hb using fun i => (mem_coneFunctions _).mp (h i)
  refine ⟨∑ i ∈ Finset.range (n+1), b i, fun x => ?_⟩
  have hone : scale x 1 = x := Subtype.ext (one_smul K x.val)
  have he := path_eval red x a 1
  rw [line,hone] at he
  rw [← he, eval_eq_sum_range' (Nat.lt_succ_of_le (hn x)), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hb, one_pow, mul_one]

end
end CharTwo.PhaseTwo.AC
