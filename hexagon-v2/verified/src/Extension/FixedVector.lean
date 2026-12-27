import Extension.Rigidity
import CharTwo.SymbolTangentGenerate
import CharTwo.LocalRootVelocity
import CharTwo.LocalCoroot
import CharTwo.SymbolCascadeSwitch
import CharTwo.FlagComparison

/-!
# The `J_n`-fixed vector `S_*` (`prop:fixed-vector`, `eq:fixed-vector`, `eq:fixed-curve`)
and orbit conjugation `y_* ∈ G · n`, `J_{y_*} ≤ J_X`

This module constructs the canonical `n`-compatible root frame `rStar` / `EStar` on
`R = negatedRoots d`, defines the classification-free `J_n`-fixed vector
`S_* = dη + ∑_{γ ∈ R_*} E_* (γ)` (`eq:fixed-vector`), and proves completely classification-free
and with zero Chevalley-basis axioms:
1. Canonical `n`-compatible frame `rStar`/`EStar` agreeing identically with `p.member` on `d.cascade`,
   with `localAd p.n (EStar γ) = EStar (-γ)` and
   `localAd (rStar α).n (EStar γ) = EStar (s_α γ)` for all `α ∈ R⁺, γ ∈ R`.
2. Divided-power and structure-constant formulas on `α`-strings of length `m ∈ {0, 1, 2, 3}`,
   giving `localAd (Root.q (rStar α) t) S_* = S_*` for all `α ∈ R⁺, t : K`.
3. Invariance of `S_*` under `q_γ(t) q_{w₀ γ}(t)` for all `w₀`-exchanged roots `γ ∈ d.roots \ R⁺`.
4. `J_n ≤ J_{S_*}` via `SubgroupDirections.translate` on `S_H * S_B`.
5. `localAd (p.upperProduct 1) S_* = X + X_4` (`eq:fixed-curve`) and `G.rsq S_* = 0`.
6. Explicit `z`-conjugation carrying `X + X_4 ↦ X` and `x(1) ↦ y_* = x̃(1)` (`correctedArc`),
   yielding `g * p.n * g⁻¹ = y_*`, `localAd g S_* = X`, and `J_{y_*} ≤ J_X`.
-/

namespace CharTwo.Extension.FixedVector
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.RootWeights
open CharTwo.Extension.Rigidity Polynomial
open scoped Pointwise

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ### Part 1: Basic Lie algebra & root-system arithmetic -/

section LieBasics

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

theorem lie_add_self (x : G.lie) : x + x = 0 := by
  have h : x + x = (1 + 1 : K) • x := by rw [add_smul, one_smul]
  rw [h, CharTwo.add_self_eq_zero, zero_smul]

theorem dual_add_self (x : G.Dual) : x + x = 0 := by
  apply Dual.ext
  intro a
  rw [Dual.lin_add, LinearMap.add_apply]
  exact CharTwo.add_self_eq_zero _

theorem lie_neg_eq (x : G.lie) : -x = x :=
  (eq_neg_of_add_eq_zero_left (lie_add_self x)).symm

theorem lie_sub_eq_add (x y : G.lie) : x - y = x + y := by
  rw [sub_eq_add_neg, lie_neg_eq]

variable [Algebra.FiniteType K A]

theorem ad_comm (x y : G.lie) : G.model.ad x y = G.model.ad y x := by
  apply Subtype.ext
  rw [G.model_ad, G.model_ad, add_comm]

theorem ad_self (x : G.lie) : G.model.ad x x = 0 := by
  apply Subtype.ext
  rw [G.model_ad]
  exact dual_add_self _

theorem ad_jacobi (x y z : G.lie) :
    G.model.ad (G.model.ad x y) z + G.model.ad (G.model.ad y z) x +
      G.model.ad (G.model.ad z x) y = 0 := by
  apply Subtype.ext
  change ((G.model.ad (G.model.ad x y) z).val + (G.model.ad (G.model.ad y z) x).val) +
    (G.model.ad (G.model.ad z x) y).val = 0
  rw [G.model_ad, G.model_ad, G.model_ad, G.model_ad, G.model_ad, G.model_ad]
  set a := x.val; set b := y.val; set c := z.val
  have h1 : (a * b + b * a) * c + c * (a * b + b * a) =
      a * b * c + b * a * c + c * a * b + c * b * a := by
    simp only [add_mul, mul_add, mul_assoc, add_assoc]
  have h2 : (b * c + c * b) * a + a * (b * c + c * b) =
      b * c * a + c * b * a + a * b * c + a * c * b := by
    simp only [add_mul, mul_add, mul_assoc, add_assoc]
  have h3 : (c * a + a * c) * b + b * (c * a + a * c) =
      c * a * b + a * c * b + b * c * a + b * a * c := by
    simp only [add_mul, mul_add, mul_assoc, add_assoc]
  rw [h1, h2, h3]
  have step : (a * b * c + b * a * c + c * a * b + c * b * a) +
      (b * c * a + c * b * a + a * b * c + a * c * b) +
      (c * a * b + a * c * b + b * c * a + b * a * c) =
      (a * b * c + a * b * c) + (b * a * c + b * a * c) +
      (c * a * b + c * a * b) + (c * b * a + c * b * a) +
      (b * c * a + b * c * a) + (a * c * b + a * c * b) := by
    abel
  rw [step]
  simp only [dual_add_self, add_zero]

theorem localAd_ad (g : G.Point K) (x y : G.lie) :
    localAd g (G.model.ad x y) = G.model.ad (localAd g x) (localAd g y) := by
  apply Subtype.ext
  rw [localAd_dual, G.model_ad, G.model_ad, localAd_dual, localAd_dual]
  have hinv : G.pointDual g⁻¹ * G.pointDual g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  calc G.pointDual g * (x.val * y.val + y.val * x.val) * G.pointDual g⁻¹
      = G.pointDual g * x.val * y.val * G.pointDual g⁻¹ +
        G.pointDual g * y.val * x.val * G.pointDual g⁻¹ := by
          rw [mul_add, add_mul]; simp only [mul_assoc]
    _ = (G.pointDual g * x.val * G.pointDual g⁻¹) * (G.pointDual g * y.val * G.pointDual g⁻¹) +
        (G.pointDual g * y.val * G.pointDual g⁻¹) * (G.pointDual g * x.val * G.pointDual g⁻¹) := by
          simp only [mul_assoc]
          rw [← mul_assoc (G.pointDual g⁻¹) (G.pointDual g), hinv, one_mul,
            ← mul_assoc (G.pointDual g⁻¹) (G.pointDual g), hinv, one_mul]

theorem ad_weight {r : ℕ} {T : G.Torus r} {a b : Lattice r} {x y : G.lie}
    (hx : T.Weight a x) (hy : T.Weight b y) :
    T.Weight (a + b) (G.model.ad x y) := by
  intro t
  rw [localAd_ad, hx t, hy t, map_smul, ad_comm, map_smul, ad_comm, smul_smul, mul_comm,
    character_add, Units.val_mul]

omit [Algebra.FiniteType K A] in
theorem localAd_parameter_vector [Infinite K] {F : G.Flag} {a b : F.P}
    {g : G.Point K} {q₁ : F.Parameter a} {q₂ : F.Parameter b}
    (hconj : ∀ t : K, g * q₁.u t * g⁻¹ = q₂.u t) :
    localAd g q₁.vector = q₂.vector := by
  apply Subtype.ext
  apply Dual.ext
  intro f
  rw [localAd, Hom.tangent_apply, Parameter.vector_apply, Parameter.vector_apply]
  have hpoly : q₁.path.eval ((conjugate g⁻¹).pull f) = q₂.path.eval f := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval, ← Point.specializeAt_eval, q₁.path_at, q₂.path_at,
      localAd_pull, hconj t]
  rw [hpoly]

omit [Algebra.FiniteType K A] in
theorem localAd_parameter_vector_inv [Infinite K] {F : G.Flag} {a b : F.P}
    {g : G.Point K} (hg2 : g * g = 1) {q₁ : F.Parameter a} {q₂ : F.Parameter b}
    (hconj : ∀ t : K, g * q₁.u t * g = q₂.u t) :
    localAd g q₁.vector = q₂.vector := by
  apply localAd_parameter_vector
  intro t
  have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg2
  rw [hgi]
  exact hconj t

theorem ad_rsq_sum {ι : Type} (s : Finset ι) (v : ι → G.lie)
    (hrsq : ∀ i ∈ s, G.rsq (v i) = 0)
    (had : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.model.ad (v i) (v j) = 0) :
    G.rsq (∑ i ∈ s, v i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply Subtype.ext
    change (0 : G.Dual) * 0 = 0
    exact mul_zero 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Rigidity.lie_rsq_add_ad,
      hrsq a (Finset.mem_insert_self a s),
      ih (fun i hi => hrsq i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => had i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij),
      zero_add, zero_add, map_sum]
    exact Finset.sum_eq_zero fun j hj =>
      had a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj))

end LieBasics

section RootArithmetic

variable {K A : Type} [Field K] [CharP K 2] [Infinite K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem metric_add_left (x y z : F.P) : d.metric (x + y) z = d.metric x z + d.metric y z := by
  simp only [Data.metric, map_add, add_pair, Finset.sum_add_distrib]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem metric_add_right (x y z : F.P) : d.metric x (y + z) = d.metric x y + d.metric x z := by
  rw [d.metric_symm, metric_add_left, d.metric_symm, d.metric_symm z]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem metric_sub_right (x y z : F.P) : d.metric x (y - z) = d.metric x y - d.metric x z := by
  rw [d.metric_symm, d.metric_sub, d.metric_symm, d.metric_symm z]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem metric_neg_right (x y : F.P) : d.metric x (-y) = -d.metric x y := by
  rw [d.metric_symm, d.metric_neg, d.metric_symm]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem metric_smul_right (n : ℤ) (x y : F.P) : d.metric x (n • y) = n * d.metric x y := by
  rw [d.metric_symm, d.metric_smul, d.metric_symm]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem metric_zero_left (y : F.P) : d.metric 0 y = 0 := by
  have h := metric_add_left (d := d) 0 0 y
  rw [add_zero] at h; omega

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem metric_zero_right (x : F.P) : d.metric x 0 = 0 := by
  rw [d.metric_symm]; exact metric_zero_left x

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem metric_sum_left {ι : Type} (s : Finset ι) (f : ι → F.P) (y : F.P) :
    d.metric (∑ i ∈ s, f i) y = ∑ i ∈ s, d.metric (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [metric_zero_left]
  | @insert a s ha ih => rw [Finset.sum_insert ha, metric_add_left, ih, Finset.sum_insert ha]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem metric_sum_right {ι : Type} (s : Finset ι) (x : F.P) (f : ι → F.P) :
    d.metric x (∑ i ∈ s, f i) = ∑ i ∈ s, d.metric x (f i) := by
  rw [d.metric_symm, metric_sum_left]
  exact Finset.sum_congr rfl fun i _ => d.metric_symm _ _

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem reflection_involutive {a : F.P} (ha : a ∈ d.roots) (x : F.P) :
    d.rootReflection a (d.rootReflection a x) = x := by
  rw [d.reflection_apply, d.reflection_apply, sub_pair, smul_pair, (d.reflection a ha).1]
  have h : Lattice.pair x (d.coroot a) - Lattice.pair x (d.coroot a) * 2 =
      -Lattice.pair x (d.coroot a) := by ring
  rw [h, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Signed root reflection `s_γ(x) = x - ⟨x, γ^∨⟩ • γ` for any `γ ∈ Φ`. -/
def signedReflection (d : F.Data) (γ x : F.P) : F.P :=
  x - Lattice.pair x (signedCoroot d γ) • γ

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem signedReflection_eq_pos {γ : F.P} (hγ : γ ∈ d.roots) (x : F.P) :
    signedReflection d γ x = d.rootReflection γ x := by
  classical
  rw [signedReflection, d.reflection_apply, signedCoroot, ite_eq_left hγ]

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem signedReflection_eq_neg (hs : d.RootSupport) {γ : F.P} (hγ : -γ ∈ d.roots) (x : F.P) :
    signedReflection d γ x = d.rootReflection (-γ) x := by
  classical
  have hnot : γ ∉ d.roots := fun hpos => hs.signed.asymmetric hpos hγ
  rw [signedReflection, d.reflection_apply, signedCoroot, ite_eq_right hnot]
  have h1 : Lattice.pair x (-d.coroot (-γ)) = -Lattice.pair x (d.coroot (-γ)) := by
    simp only [Lattice.pair, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [h1, neg_smul, smul_neg]

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem signedCoroot_neg (hs : d.RootSupport) {γ : F.P} (hγ : γ ∈ d.signedRoots) :
    signedCoroot d (-γ) = -signedCoroot d γ := by
  classical
  rcases (d.mem_signedRoots γ).mp hγ with hpos | hneg
  · have hnot : -γ ∉ d.roots := fun h => hs.signed.asymmetric hpos h
    rw [signedCoroot, ite_eq_right hnot, neg_neg, signedCoroot, ite_eq_left hpos]
  · have hnot : γ ∉ d.roots := fun h => hs.signed.asymmetric h hneg
    rw [signedCoroot, ite_eq_left hneg, signedCoroot, ite_eq_right hnot, neg_neg]

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem signedCoroot_eq_pos {γ : F.P} (hγ : γ ∈ d.roots) :
    signedCoroot d γ = d.coroot γ := by
  classical
  rw [signedCoroot, ite_eq_left hγ]

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem signedCoroot_eq_neg (hs : d.RootSupport) {γ : F.P} (hγ : -γ ∈ d.roots) :
    signedCoroot d γ = -d.coroot (-γ) := by
  classical
  rw [signedCoroot, ite_eq_right (fun h => hs.signed.asymmetric h hγ)]

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem pair_neg_right (a b : F.P) : Lattice.pair a (-b) = -Lattice.pair a b := by
  simp only [Lattice.pair, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem neg_mem_signedRoots {γ : F.P} (hγ : γ ∈ d.signedRoots) : -γ ∈ d.signedRoots := by
  rcases (d.mem_signedRoots γ).mp hγ with h | h
  · exact (d.mem_signedRoots (-γ)).mpr (Or.inr (by rwa [neg_neg]))
  · exact (d.mem_signedRoots (-γ)).mpr (Or.inl h)

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem neg_mem_negatedRoots {γ : F.P} (hγ : γ ∈ negatedRoots d) : -γ ∈ negatedRoots d := by
  obtain ⟨hs, hw⟩ := (mem_negatedRoots d).mp hγ
  exact (mem_negatedRoots d).mpr ⟨neg_mem_signedRoots hs, by rw [map_neg, hw]⟩

omit [Algebra.FiniteType K A] in
theorem rootReflection_mem_signedRoots (p : d.RootGroups) (hs : p.RootSpaces)
    {a γ : F.P} (ha : a ∈ d.roots) (hγ : γ ∈ d.signedRoots) :
    d.rootReflection a γ ∈ d.signedRoots := by
  have hne : d.rootReflection a γ ≠ 0 := by
    intro h0
    have hγ0 : γ = 0 := by
      have := congrArg (d.rootReflection a) h0
      rwa [reflection_involutive ha, map_zero] at this
    exact d.signedRoot_ne ⟨γ, hγ⟩ hγ0
  obtain ⟨v, hv_ne, hv_wt⟩ : ∃ v : G.lie, v ≠ 0 ∧ F.T.Weight γ v := by
    rcases (d.mem_signedRoots γ).mp hγ with hpos | hneg
    · exact ⟨(p.root γ hpos).plus.vector, hs.plus_nonzero hpos, Parameter.vector_weight _⟩
    · refine ⟨(p.root (-γ) hneg).minus.vector, hs.minus_nonzero hneg, ?_⟩
      simpa only [neg_neg] using (p.root (-γ) hneg).minus.vector_weight
  let r := p.root a ha
  have hw := r.implements.adjoint hv_wt
  have hvn : localAd r.n v ≠ 0 := (localAdEquiv r.n).map_ne_zero_iff.mpr hv_ne
  exact (d.mem_signedRoots _).mpr (hs.support _ hne _ hvn hw)

omit [Algebra.FiniteType K A] in
theorem signedReflection_mem_signedRoots (p : d.RootGroups) (hs : p.RootSpaces)
    {α γ : F.P} (hα : α ∈ d.signedRoots) (hγ : γ ∈ d.signedRoots) :
    signedReflection d α γ ∈ d.signedRoots := by
  rcases (d.mem_signedRoots α).mp hα with hpos | hneg
  · rw [signedReflection_eq_pos hpos]
    exact rootReflection_mem_signedRoots p hs hpos hγ
  · rw [signedReflection_eq_neg hs.support hneg]
    exact rootReflection_mem_signedRoots p hs hneg hγ

omit [Algebra.FiniteType K A] in
theorem rootReflection_mem_negatedRoots (p : d.RootGroups) (hs : p.RootSpaces)
    {a γ : F.P} (ha : a ∈ d.roots) (haw : d.w₀ a = -a) (hγ : γ ∈ negatedRoots d) :
    d.rootReflection a γ ∈ negatedRoots d := by
  obtain ⟨hγs, hγw⟩ := (mem_negatedRoots d).mp hγ
  refine (mem_negatedRoots d).mpr ⟨rootReflection_mem_signedRoots p hs ha hγs, ?_⟩
  rw [d.reflection_apply, map_sub, map_smul, hγw, haw, smul_neg, sub_neg_eq_add, neg_sub,
    sub_eq_add_neg, add_comm]

omit [Algebra.FiniteType K A] in
theorem signedReflection_mem_negatedRoots (p : d.RootGroups) (hs : p.RootSpaces)
    {α γ : F.P} (hα : α ∈ negatedRoots d) (hγ : γ ∈ negatedRoots d) :
    signedReflection d α γ ∈ negatedRoots d := by
  obtain ⟨hαs, hαw⟩ := (mem_negatedRoots d).mp hα
  rcases (d.mem_signedRoots α).mp hαs with hpos | hneg
  · rw [signedReflection_eq_pos hpos]
    exact rootReflection_mem_negatedRoots p hs hpos hαw hγ
  · rw [signedReflection_eq_neg hs.support hneg]
    exact rootReflection_mem_negatedRoots p hs hneg (by rw [map_neg, hαw, neg_neg]) hγ

omit [Algebra.FiniteType K A] in
theorem w0_mem_signedRoots (p : d.RootGroups) (hs : p.RootSpaces)
    (himp : F.Implements p.n d.w₀.toLinearMap) {γ : F.P} (hγ : γ ∈ d.signedRoots) :
    d.w₀ γ ∈ d.signedRoots := by
  have hne : d.w₀ γ ≠ 0 := by
    intro h0
    exact d.signedRoot_ne ⟨γ, hγ⟩ (d.w₀.injective (h0.trans (map_zero d.w₀).symm))
  obtain ⟨v, hv_ne, hv_wt⟩ : ∃ v : G.lie, v ≠ 0 ∧ F.T.Weight γ v := by
    rcases (d.mem_signedRoots γ).mp hγ with hpos | hneg
    · exact ⟨(p.root γ hpos).plus.vector, hs.plus_nonzero hpos, Parameter.vector_weight _⟩
    · refine ⟨(p.root (-γ) hneg).minus.vector, hs.minus_nonzero hneg, ?_⟩
      simpa only [neg_neg] using (p.root (-γ) hneg).minus.vector_weight
  exact (d.mem_signedRoots _).mpr (hs.support _ hne _
    ((localAdEquiv p.n).map_ne_zero_iff.mpr hv_ne) (himp.adjoint hv_wt))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem w0_metric_invariant (p : d.RootGroups) (himp : F.Implements p.n d.w₀.toLinearMap)
    (x y : F.P) : d.metric (d.w₀ x) (d.w₀ y) = d.metric x y := by
  have heq : d.w₀.toLinearMap = d.cascadeAction := himp.unique p.implements
  have hact : ∀ l : List d.cascade,
      ∀ a b : F.P, d.metric ((l.map fun i => d.rootReflection i.val).prod a)
        ((l.map fun i => d.rootReflection i.val).prod b) = d.metric a b := by
    intro l
    induction l with
    | nil => intro a b; rfl
    | cons i l ih =>
      intro a b
      simp only [List.map_cons, List.prod_cons]
      change d.metric (d.rootReflection i.val ((l.map fun i => d.rootReflection i.val).prod a))
        (d.rootReflection i.val ((l.map fun i => d.rootReflection i.val).prod b)) = d.metric a b
      rw [d.metric_invariant (d.recursion.subset i.property), ih]
  change d.metric (d.w₀.toLinearMap x) (d.w₀.toLinearMap y) = d.metric x y
  rw [heq]
  exact hact d.order x y

omit [Algebra.FiniteType K A] in
theorem signedCoroot_w0_pair (p : d.RootGroups) (hs : p.RootSpaces)
    (himp : F.Implements p.n d.w₀.toLinearMap)
    {γ : F.P} (hγ : γ ∈ d.signedRoots) (x : F.P) :
    Lattice.pair (d.w₀ x) (signedCoroot d (d.w₀ γ)) = Lattice.pair x (signedCoroot d γ) := by
  have hwγ : d.w₀ γ ∈ d.signedRoots := w0_mem_signedRoots p hs himp hγ
  have h1 := signedCoroot_metric_pair d hwγ (d.w₀ x)
  have h2 := signedCoroot_metric_pair d hγ x
  rw [w0_metric_invariant p himp, w0_metric_invariant p himp] at h1
  have hpos : 0 < d.metric γ γ := signedCoroot_metric_pos d hγ
  nlinarith

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem no_double_signed (hs : d.RootSupport) (hnod : d.NoDouble)
    {x : F.P} (hx : x ∈ d.signedRoots) : (2 : ℤ) • x ∉ d.signedRoots := by
  intro h2x
  have hht2 : d.height ((2 : ℤ) • x) = 2 * d.height x := by rw [height, smul_pair, height]
  rcases (d.mem_signedRoots x).mp hx with hxp | hxn
  · have hpos := hs.positive x hxp
    rcases (d.mem_signedRoots _).mp h2x with h2p | h2n
    · exact hnod.multiple hxp 2 le_rfl h2p
    · have hneg := hs.positive _ h2n
      rw [height, neg_pair] at hneg
      change -d.height ((2 : ℤ) • x) > 0 at hneg
      omega
  · have hpos := hs.positive (-x) hxn
    rw [height, neg_pair] at hpos
    change -d.height x > 0 at hpos
    rcases (d.mem_signedRoots _).mp h2x with h2p | h2n
    · have := hs.positive _ h2p; omega
    · rw [show -((2 : ℤ) • x) = (2 : ℤ) • (-x) by rw [smul_neg]] at h2n
      exact hnod.multiple hxn 2 le_rfl h2n

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Classification-free Cauchy-Schwarz bound: for `α, γ ∈ Φ` with `γ ≠ α` and `γ ≠ -α`,
`0 ≤ ⟨γ, α^∨⟩ * ⟨α, γ^∨⟩ ≤ 3`. -/
theorem pair_prod_le_three (hs : d.RootSupport) (hnod : d.NoDouble)
    {α γ : F.P} (hα : α ∈ d.signedRoots) (hγ : γ ∈ d.signedRoots)
    (hne : γ ≠ α) (hneg : γ ≠ -α) :
    0 ≤ Lattice.pair γ (signedCoroot d α) * Lattice.pair α (signedCoroot d γ) ∧
    Lattice.pair γ (signedCoroot d α) * Lattice.pair α (signedCoroot d γ) ≤ 3 := by
  set m := Lattice.pair γ (signedCoroot d α)
  set n := Lattice.pair α (signedCoroot d γ)
  have hαpos : 0 < d.metric α α := signedCoroot_metric_pos d hα
  have hγpos : 0 < d.metric γ γ := signedCoroot_metric_pos d hγ
  have h1 : m * d.metric α α = 2 * d.metric γ α := signedCoroot_metric_pair d hα γ
  have h2 : n * d.metric γ γ = 2 * d.metric α γ := signedCoroot_metric_pair d hγ α
  rw [d.metric_symm α γ] at h2
  have hprod : m * n * (d.metric α α * d.metric γ γ) = 4 * (d.metric γ α) ^ 2 := by
    calc m * n * (d.metric α α * d.metric γ γ)
        = (m * d.metric α α) * (n * d.metric γ γ) := by ring
      _ = (2 * d.metric γ α) * (2 * d.metric γ α) := by rw [h1, h2]
      _ = 4 * (d.metric γ α) ^ 2 := by ring
  have hnn : 0 ≤ m * n := by
    have hpos_prod : 0 < d.metric α α * d.metric γ γ := mul_pos hαpos hγpos
    nlinarith [sq_nonneg (d.metric γ α)]
  refine ⟨hnn, ?_⟩
  by_contra hgt
  push Not at hgt
  have hvec : d.metric ((2 : ℤ) • γ - m • α) ((2 : ℤ) • γ - m • α) =
      (4 - m * n) * d.metric γ γ := by
    rw [d.metric_sub, metric_sub_right, metric_sub_right, d.metric_smul, metric_smul_right,
      d.metric_smul, metric_smul_right, d.metric_smul, metric_smul_right, d.metric_smul,
      metric_smul_right, d.metric_symm α γ]
    have hmul : m * m * d.metric α α = m * n * d.metric γ γ := by
      calc m * m * d.metric α α = m * (m * d.metric α α) := by ring
        _ = m * (2 * d.metric γ α) := by rw [h1]
        _ = m * (n * d.metric γ γ) := by rw [h2]
        _ = m * n * d.metric γ γ := by ring
    calc 2 * (2 * d.metric γ γ) - 2 * (m * d.metric γ α) -
          (m * (2 * d.metric γ α) - m * (m * d.metric α α))
        = 4 * d.metric γ γ - 2 * (m * (2 * d.metric γ α)) + m * m * d.metric α α := by ring
      _ = 4 * d.metric γ γ - 2 * (m * (n * d.metric γ γ)) + m * n * d.metric γ γ := by
          rw [← h2, hmul]
      _ = (4 - m * n) * d.metric γ γ := by ring
  have hnonneg : 0 ≤ d.metric ((2 : ℤ) • γ - m • α) ((2 : ℤ) • γ - m • α) := d.metric_nonneg _
  have hmn4 : m * n = 4 := by nlinarith
  have hzero_met : d.metric ((2 : ℤ) • γ - m • α) ((2 : ℤ) • γ - m • α) = 0 := by
    rw [hvec, hmn4]; ring
  have hzero : (2 : ℤ) • γ - m • α = 0 := by
    by_contra hz
    have := d.metric_pos hz
    omega
  have hlin : (2 : ℤ) • γ = m • α := sub_eq_zero.mp hzero
  have h2eq : ∀ (x y : F.P), (2 : ℤ) • x = (2 : ℤ) • y → x = y := fun x y hxy => by
    funext i
    have hi := congrFun hxy i
    change 2 * x i = 2 * y i at hi
    omega
  have hcases : m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2 ∨ m = 4 ∨ m = -4 := by
    have hle : |m| ≤ 4 := by
      have hn0 : n ≠ 0 := by intro h0; rw [h0, mul_zero] at hmn4; omega
      have : |m| * |n| = 4 := by rw [← abs_mul, hmn4]; decide
      have : 1 ≤ |n| := Int.one_le_abs hn0
      nlinarith
    have hm_lo : -4 ≤ m := (abs_le.mp hle).1
    have hm_hi : m ≤ 4 := (abs_le.mp hle).2
    have h1 : m = -4 ∨ m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
      omega
    rcases h1 with h | h | h | h | h | h | h | h | h <;> rw [h] at hmn4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl h)
    · omega
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  rcases hcases with hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq
  · rw [hm_eq, one_smul] at hlin
    exact no_double_signed hs hnod hγ (hlin ▸ hα)
  · rw [hm_eq, neg_one_smul] at hlin
    exact no_double_signed hs hnod hγ (hlin ▸ neg_mem_signedRoots hα)
  · rw [hm_eq] at hlin
    exact hne (h2eq γ α hlin)
  · rw [hm_eq] at hlin
    exact hneg (h2eq γ (-α) (by simpa [smul_neg, neg_smul] using hlin))
  · rw [hm_eq] at hlin
    have hγ2 : γ = (2 : ℤ) • α := h2eq γ ((2 : ℤ) • α) (by rw [hlin, smul_smul]; norm_num)
    exact no_double_signed hs hnod hα (hγ2 ▸ hγ)
  · rw [hm_eq] at hlin
    have hγ2 : -γ = (2 : ℤ) • α := h2eq (-γ) ((2 : ℤ) • α)
      (by rw [smul_neg, hlin, smul_smul]; simp [neg_smul])
    exact no_double_signed hs hnod hα (hγ2 ▸ neg_mem_signedRoots hγ)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem pair_abs_le_three (hs : d.RootSupport) (hnod : d.NoDouble)
    {α γ : F.P} (hα : α ∈ d.signedRoots) (hγ : γ ∈ d.signedRoots)
    (hne : γ ≠ α) (hneg : γ ≠ -α) :
    |Lattice.pair γ (signedCoroot d α)| ≤ 3 := by
  have h := pair_prod_le_three hs hnod hα hγ hne hneg
  set m := Lattice.pair γ (signedCoroot d α)
  set n := Lattice.pair α (signedCoroot d γ)
  by_cases hm : m = 0
  · rw [hm]; decide
  · have hn : n ≠ 0 := by
      have h1 : m * d.metric α α = 2 * d.metric γ α := signedCoroot_metric_pair d hα γ
      have h2 : n * d.metric γ γ = 2 * d.metric α γ := signedCoroot_metric_pair d hγ α
      rw [d.metric_symm α γ] at h2
      have hαpos := signedCoroot_metric_pos d hα
      intro h0
      rw [h0, zero_mul] at h2
      have hga0 : d.metric γ α = 0 := by omega
      rw [hga0, mul_zero] at h1
      exact hm ((mul_eq_zero.mp h1).resolve_right hαpos.ne')
    have habs : |m| * |n| ≤ 3 := by rw [← abs_mul, abs_of_nonneg h.1]; exact h.2
    have : 1 ≤ |n| := Int.one_le_abs hn
    nlinarith

omit [Algebra.FiniteType K A] in
theorem sub_mem_signedRoots_of_pair_pos (p : d.RootGroups) (hs : p.RootSpaces) (hnod : d.NoDouble)
    {α γ : F.P} (hα : α ∈ d.signedRoots) (hγ : γ ∈ d.signedRoots)
    (hne : γ ≠ α) (hneg : γ ≠ -α)
    (hpos : 0 < Lattice.pair γ (signedCoroot d α)) :
    γ - α ∈ d.signedRoots := by
  set m := Lattice.pair γ (signedCoroot d α)
  set n := Lattice.pair α (signedCoroot d γ)
  have hm_pos : 0 < m := hpos
  have h1 : m * d.metric α α = 2 * d.metric γ α := signedCoroot_metric_pair d hα γ
  have h2 : n * d.metric γ γ = 2 * d.metric α γ := signedCoroot_metric_pair d hγ α
  rw [d.metric_symm α γ] at h2
  have hαpos := signedCoroot_metric_pos d hα
  have hγpos := signedCoroot_metric_pos d hγ
  have hnpos : 0 < n := by nlinarith
  have hbd : m * n ≤ 3 := (pair_prod_le_three hs.support hnod hα hγ hne hneg).2
  have hcases : m = 1 ∨ n = 1 := by
    by_contra h
    push Not at h
    have hm2 : 2 ≤ m := by omega
    have hn2 : 2 ≤ n := by omega
    nlinarith
  rcases hcases with hm1 | hn1
  · have hsr := signedReflection_mem_signedRoots p hs hα hγ
    rw [signedReflection, show Lattice.pair γ (signedCoroot d α) = 1 from hm1, one_smul] at hsr
    exact hsr
  · have hsr := signedReflection_mem_signedRoots p hs hγ hα
    rw [signedReflection, show Lattice.pair α (signedCoroot d γ) = 1 from hn1, one_smul] at hsr
    have hneg_sr := neg_mem_signedRoots hsr
    rwa [neg_sub] at hneg_sr

omit [Algebra.FiniteType K A] in
theorem add_mem_signedRoots_of_pair_neg (p : d.RootGroups) (hs : p.RootSpaces) (hnod : d.NoDouble)
    {α γ : F.P} (hα : α ∈ d.signedRoots) (hγ : γ ∈ d.signedRoots)
    (hne : γ ≠ α) (hneg : γ ≠ -α)
    (hnegp : Lattice.pair γ (signedCoroot d α) < 0) :
    γ + α ∈ d.signedRoots := by
  have hpos : 0 < Lattice.pair γ (signedCoroot d (-α)) := by
    rw [signedCoroot_neg hs.support hα, pair_neg_right]; omega
  have hsub := sub_mem_signedRoots_of_pair_pos p hs hnod (neg_mem_signedRoots hα) hγ
    hneg (by rwa [neg_neg]) hpos
  rwa [sub_neg_eq_add] at hsub

omit [Algebra.FiniteType K A] in
/-- Exact structure of an `α`-string starting at `γ₀` (`γ₀ - α ∉ Φ`, `γ₀ ≠ ±α`):
`m := -⟨γ₀, α^∨⟩ ∈ {0, 1, 2, 3}`, every `γ₀ + j • α` (`0 ≤ j ≤ m`) lies in `Φ`, and every
`γ₀ + j • α` (`j > m`) or `γ₀ - j • α` (`j ≥ 1`) lies outside `Φ ∪ {0}`. -/
theorem alpha_string_structure (p : d.RootGroups) (hs : p.RootSpaces) (hnod : d.NoDouble)
    {α γ₀ : F.P} (hα : α ∈ d.signedRoots) (hγ₀ : γ₀ ∈ d.signedRoots)
    (hne : γ₀ ≠ α) (hneg : γ₀ ≠ -α) (hbot : γ₀ - α ∉ d.signedRoots) :
    let m : ℤ := -Lattice.pair γ₀ (signedCoroot d α)
    (0 ≤ m ∧ m ≤ 3) ∧
    (∀ j : ℕ, (j : ℤ) ≤ m → γ₀ + (j : ℤ) • α ∈ d.signedRoots) ∧
    (∀ j : ℕ, m < (j : ℤ) → γ₀ + (j : ℤ) • α ∉ d.signedRoots ∧ γ₀ + (j : ℤ) • α ≠ 0) ∧
    (∀ j : ℕ, 0 < j → γ₀ - (j : ℤ) • α ∉ d.signedRoots ∧ γ₀ - (j : ℤ) • α ≠ 0) := by
  intro m
  have hm_nonneg : 0 ≤ m := by
    by_contra hlt
    push Not at hlt
    exact hbot (sub_mem_signedRoots_of_pair_pos p hs hnod hα hγ₀ hne hneg (by omega))
  have hm_le : m ≤ 3 := by
    have habs := pair_abs_le_three hs.support hnod hα hγ₀ hne hneg
    have := (abs_le.mp habs).1
    omega
  have hnot_mult : ∀ k : ℤ, γ₀ + k • α ≠ 0 := by
    intro k hk
    have hγk : γ₀ = (-k) • α := by
      have := eq_neg_of_add_eq_zero_left hk
      rwa [← neg_smul] at this
    have hp := congrArg (fun x => Lattice.pair x (signedCoroot d α)) hγk
    rw [smul_pair, signedCoroot_pair_self d hα] at hp
    have hcases : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [neg_zero, zero_smul] at hγk; exact d.signedRoot_ne ⟨γ₀, hγ₀⟩ hγk
    · rw [neg_one_smul] at hγk; exact hneg hγk
    · rw [neg_neg, one_smul] at hγk; exact hne hγk
    · rw [show (-2 : ℤ) • α = -((2 : ℤ) • α) by rw [neg_smul]] at hγk
      exact no_double_signed hs.support hnod hα (by rw [← neg_neg ((2 : ℤ) • α), ← hγk]; exact neg_mem_signedRoots hγ₀)
    · rw [neg_neg] at hγk
      exact no_double_signed hs.support hnod hα (hγk ▸ hγ₀)
  have hnot_pm : ∀ k : ℤ, γ₀ + k • α ≠ α ∧ γ₀ + k • α ≠ -α := by
    intro k
    constructor
    · intro h
      apply hnot_mult (k - 1)
      rw [sub_smul, one_smul, add_sub_assoc', h, sub_self]
    · intro h
      apply hnot_mult (k + 1)
      rw [add_smul, one_smul, ← add_assoc, h, neg_add_cancel]
  have hin : ∀ j : ℕ, (j : ℤ) ≤ m → γ₀ + (j : ℤ) • α ∈ d.signedRoots := by
    intro j hj
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with hm0 | hm1 | hm2 | hm3
    · have hj0 : j = 0 := by omega
      subst hj0; simpa using hγ₀
    · have hjc : j = 0 ∨ j = 1 := by omega
      rcases hjc with rfl | rfl
      · simpa using hγ₀
      · simpa using add_mem_signedRoots_of_pair_neg p hs hnod hα hγ₀ hne hneg (by omega)
    · have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hjc with rfl | rfl | rfl
      · simpa using hγ₀
      · simpa using add_mem_signedRoots_of_pair_neg p hs hnod hα hγ₀ hne hneg (by omega)
      · have hsr := signedReflection_mem_signedRoots p hs hα hγ₀
        rw [signedReflection, show Lattice.pair γ₀ (signedCoroot d α) = -2 by omega,
          neg_smul, sub_neg_eq_add] at hsr
        exact hsr
    · have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hjc with rfl | rfl | rfl | rfl
      · simpa using hγ₀
      · simpa using add_mem_signedRoots_of_pair_neg p hs hnod hα hγ₀ hne hneg (by omega)
      · have h1 : γ₀ + α ∈ d.signedRoots :=
          add_mem_signedRoots_of_pair_neg p hs hnod hα hγ₀ hne hneg (by omega)
        have hsr := signedReflection_mem_signedRoots p hs hα h1
        have hp1 : Lattice.pair (γ₀ + α) (signedCoroot d α) = -1 := by
          rw [add_pair, signedCoroot_pair_self d hα]; omega
        rw [signedReflection, hp1, neg_one_smul, sub_neg_eq_add, add_assoc] at hsr
        rwa [show α + α = (2 : ℤ) • α by rw [two_smul]] at hsr
      · have hsr := signedReflection_mem_signedRoots p hs hα hγ₀
        rw [signedReflection, show Lattice.pair γ₀ (signedCoroot d α) = -3 by omega,
          neg_smul, sub_neg_eq_add] at hsr
        exact hsr
  have hout_above : ∀ j : ℕ, m < (j : ℤ) → γ₀ + (j : ℤ) • α ∉ d.signedRoots ∧ γ₀ + (j : ℤ) • α ≠ 0 := by
    intro j hj
    refine ⟨?_, hnot_mult (j : ℤ)⟩
    intro hmem
    have hpair : Lattice.pair (γ₀ + (j : ℤ) • α) (signedCoroot d α) = 2 * (j : ℤ) - m := by
      rw [add_pair, smul_pair, signedCoroot_pair_self d hα]; omega
    have habs := pair_abs_le_three hs.support hnod hα hmem (hnot_pm j).1 (hnot_pm j).2
    rw [hpair] at habs
    have hle3 : 2 * (j : ℤ) - m ≤ 3 := (abs_le.mp habs).2
    have hjm1 : (j : ℤ) = m + 1 := by omega
    have hsr := signedReflection_mem_signedRoots p hs hα hmem
    rw [signedReflection, hpair] at hsr
    have heq : γ₀ + (j : ℤ) • α - (2 * (j : ℤ) - m) • α = γ₀ - α := by
      have hcoeff : (j : ℤ) - (2 * (j : ℤ) - m) = -1 := by omega
      rw [add_sub_assoc, ← sub_smul, hcoeff, neg_one_smul, ← sub_eq_add_neg]
    rw [heq] at hsr
    exact hbot hsr
  have hout_below : ∀ j : ℕ, 0 < j → γ₀ - (j : ℤ) • α ∉ d.signedRoots ∧ γ₀ - (j : ℤ) • α ≠ 0 := by
    intro j hj
    have heq : γ₀ - (j : ℤ) • α = γ₀ + (-(j : ℤ)) • α := by rw [neg_smul, sub_eq_add_neg]
    refine ⟨?_, by rw [heq]; exact hnot_mult (-(j : ℤ))⟩
    intro hmem
    by_cases hj1 : j = 1
    · subst hj1; rw [Nat.cast_one, one_smul] at hmem; exact hbot hmem
    · have hpair : Lattice.pair (γ₀ - (j : ℤ) • α) (signedCoroot d α) = -m - 2 * (j : ℤ) := by
        rw [sub_pair, smul_pair, signedCoroot_pair_self d hα]; omega
      have habs := pair_abs_le_three hs.support hnod hα hmem
        (by rw [heq]; exact (hnot_pm _).1) (by rw [heq]; exact (hnot_pm _).2)
      rw [hpair] at habs
      have hge := (abs_le.mp habs).1
      omega
  exact ⟨⟨hm_nonneg, hm_le⟩, hin, hout_above, hout_below⟩

end RootArithmetic

/-! ### Part 2: Canonical `n`-compatible frame `rStar`, `pStar`, `EStar` on `R = negatedRoots d` -/

section CanonicalFrame

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The positive roots negated by `w₀`: `R⁺ = Φ⁺ ∩ R`. -/
def posNegatedRoots (d : F.Data) : Finset F.P :=
  d.roots.filter (fun α => d.w₀ α = -α)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem mem_posNegatedRoots {α : F.P} :
    α ∈ posNegatedRoots d ↔ α ∈ d.roots ∧ d.w₀ α = -α :=
  Finset.mem_filter

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem posNegatedRoots_subset_negatedRoots {α : F.P} (hα : α ∈ posNegatedRoots d) :
    α ∈ negatedRoots d := by
  obtain ⟨hpos, hw⟩ := mem_posNegatedRoots.mp hα
  exact (mem_negatedRoots d).mpr ⟨(d.mem_signedRoots α).mpr (Or.inl hpos), hw⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem cascade_mem_posNegatedRoots (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {β : F.P} (hβ : β ∈ d.cascade) : β ∈ posNegatedRoots d := by
  refine mem_posNegatedRoots.mpr ⟨d.recursion.subset hβ, ?_⟩
  have hΓ := hex.root_gamma hw β hβ
  rw [d.mem_Γ] at hΓ
  have h1 := congrArg Neg.neg hΓ
  rw [neg_neg] at h1
  exact h1.symm

omit [Algebra.FiniteType K A] in
/-- Every cascade rank-one datum `p.member i` is already `p.n`-compatible! -/
theorem member_n_compatible (p : d.RootGroups) (hstr : p.Strong) (i : d.cascade) :
    Root.NCompatible p.n (p.member i) := by
  intro t
  have hnd : d.order.Nodup := d.ordered_nodup d.ordered
  have hmem : i ∈ d.order := d.order_mem i
  have hperm : d.order.Perm (i :: d.order.erase i) := List.perm_cons_erase hmem
  have hpw : d.order.Pairwise (fun a b => Commute (p.member a).n (p.member b).n) :=
    List.Pairwise.imp (fun {a b} hab => hstr.nn a b hab) hnd
  have hn_split : p.n = (p.member i).n * ((d.order.erase i).map fun j => (p.member j).n).prod := by
    unfold RootGroups.n RootGroups.nList
    have hprod := (hperm.map fun j => (p.member j).n).prod_eq' (List.pairwise_map.mpr hpw)
    rw [hprod, List.map_cons, List.prod_cons]
  set q := ((d.order.erase i).map fun j => (p.member j).n).prod
  have hq_comm_plus : Commute q ((p.member i).plus.u t) := by
    have h1 : Commute ((p.member i).plus.u t) q := by
      apply OrderedProduct.commute
      intro j hj
      have hji : j ≠ i := (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1 |> fun hni h =>
        hni (h ▸ hj)
      exact (hstr.np j i hji t).symm
    exact h1.symm
  have hq_sq : q * q = 1 := by
    have hnd' : (d.order.erase i).Nodup := (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).2
    have hinv : q⁻¹ = q :=
      OrderedProduct.inverse hnd' (fun a b hab => hstr.nn a b hab) (fun a => (p.member a).inv)
    nth_rw 1 [← hinv]
    exact inv_mul_cancel q
  have hq_comm_n : Commute q (p.member i).n := by
    have h1 : Commute (p.member i).n q := by
      apply OrderedProduct.commute
      intro j hj
      have hji : j ≠ i := (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1 |> fun hni h =>
        hni (h ▸ hj)
      exact hstr.nn i j hji.symm
    exact h1.symm
  rw [hn_split]
  calc ((p.member i).n * q) * (p.member i).plus.u t * ((p.member i).n * q)
      = (p.member i).n * (q * (p.member i).plus.u t) * ((p.member i).n * q) := by simp only [mul_assoc]
    _ = (p.member i).n * ((p.member i).plus.u t * q) * ((p.member i).n * q) := by rw [hq_comm_plus.eq]
    _ = (p.member i).n * (p.member i).plus.u t * (q * (p.member i).n) * q := by simp only [mul_assoc]
    _ = (p.member i).n * (p.member i).plus.u t * ((p.member i).n * q) * q := by rw [hq_comm_n.eq]
    _ = (p.member i).n * (p.member i).plus.u t * (p.member i).n * (q * q) := by simp only [mul_assoc]
    _ = (p.member i).n * (p.member i).plus.u t * (p.member i).n := by rw [hq_sq, mul_one]
    _ = (p.member i).minus.u t := Root.n_conj_plus (p.member i) (d.recursion.subset i.property) t

/-- Bundle of canonical `p.n`-compatible rank-one data on `R⁺ = posNegatedRoots d`, agreeing
identically with `p.member` on `d.cascade`. -/
structure NCompatFrame (p : d.RootGroups) where
  root : ∀ α ∈ posNegatedRoots d, d.Root α
  compat : ∀ α (hα : α ∈ posNegatedRoots d), Root.NCompatible p.n (root α hα)
  cascade_eq : ∀ i : d.cascade, ∀ hi : i.val ∈ posNegatedRoots d, root i.val hi = p.member i

/-- Existence of a canonical `p.n`-compatible frame on `R⁺` agreeing with `p.member` on `d.cascade`. -/
def buildNCompatFrame (p : d.RootGroups) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (himp : F.Implements p.n d.w₀.toLinearMap) :
    NCompatFrame p := by
  classical
  have hstr : p.Strong := hs.support.strong p
  have hn2 : p.n * p.n = 1 := by
    nth_rw 1 [← hstr.n_inv]
    exact inv_mul_cancel _
  refine
    { root := fun α hα =>
        if hc : α ∈ d.cascade then p.member ⟨α, hc⟩
        else (Root.exists_n_compatible hs.support hnod hrank hn2 himp
          (mem_posNegatedRoots.mp hα).1 (mem_posNegatedRoots.mp hα).2
          (p.root α (mem_posNegatedRoots.mp hα).1)).choose
      compat := fun α hα => by
        split_ifs with hc
        · exact member_n_compatible p hstr ⟨α, hc⟩
        · exact (Root.exists_n_compatible hs.support hnod hrank hn2 himp
            (mem_posNegatedRoots.mp hα).1 (mem_posNegatedRoots.mp hα).2
            (p.root α (mem_posNegatedRoots.mp hα).1)).choose_spec
      cascade_eq := fun i hi => by
        exact dite_eq_left i.property }

namespace NCompatFrame

variable {p : d.RootGroups} (fr : NCompatFrame p)

/-- Replace `p.root` on `R⁺` by `fr.root` (leaving `d.cascade` and `d.roots \ R⁺` untouched). -/
def toRootGroups (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank) : d.RootGroups where
  root a ha :=
    if h : a ∈ posNegatedRoots d then fr.root a h else p.root a ha
  upper := by
    refine p.upper.trans (Submonoid.closure_le.mpr ?_)
    rintro u ⟨a, ha, x, rfl⟩
    apply Submonoid.subset_closure
    by_cases h : a ∈ posNegatedRoots d
    · obtain ⟨c, hc⟩ := Parameter.unique_up_to_scale hs.support hnod hrank
        ((d.mem_signedRoots a).mpr (Or.inl ha)) (p.root a ha).plus (fr.root a h).plus
        ((fr.root a h).plus_vector hs.support hnod ha)
      exact ⟨a, ha, c * x, by rw [dite_eq_left h, ← hc x]⟩
    · exact ⟨a, ha, x, by rw [dite_eq_right h]⟩
  lower := by
    refine p.lower.trans (Submonoid.closure_le.mpr ?_)
    rintro u ⟨a, ha, x, rfl⟩
    apply Submonoid.subset_closure
    by_cases h : a ∈ posNegatedRoots d
    · obtain ⟨c, hc⟩ := Parameter.unique_up_to_scale hs.support hnod hrank
        ((d.mem_signedRoots (-a)).mpr (Or.inr (by rwa [neg_neg]))) (p.root a ha).minus (fr.root a h).minus
        ((fr.root a h).minus_vector hs.support hnod ha)
      exact ⟨a, ha, c * x, by rw [dite_eq_left h, ← hc x]⟩
    · exact ⟨a, ha, x, by rw [dite_eq_right h]⟩

theorem toRootGroups_member (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (i : d.cascade) :
    (fr.toRootGroups hs hnod hrank).member i = p.member i := by
  change (if h : i.val ∈ posNegatedRoots d then fr.root i.val h else p.root i.val _) = _
  rw [dite_eq_left (cascade_mem_posNegatedRoots hex hw i.property)]
  exact fr.cascade_eq i _

theorem toRootGroups_n (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) :
    (fr.toRootGroups hs hnod hrank).n = p.n := by
  simp only [RootGroups.n, RootGroups.nList, fr.toRootGroups_member hs hnod hrank hex hw]

theorem toRootGroups_lowerProduct (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (t : K) :
    (fr.toRootGroups hs hnod hrank).lowerProduct t = p.lowerProduct t := by
  simp only [RootGroups.lowerProduct, fr.toRootGroups_member hs hnod hrank hex hw]

theorem toRootGroups_upperProduct (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (t : K) :
    (fr.toRootGroups hs hnod hrank).upperProduct t = p.upperProduct t := by
  simp only [RootGroups.upperProduct, fr.toRootGroups_member hs hnod hrank hex hw]

theorem toRootGroups_rootSpaces (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank) :
    (fr.toRootGroups hs hnod hrank).RootSpaces where
  support := hs.support
  plus a ha _ hv :=
    hrank.spans ((d.positive a).mp ha).1 ((fr.toRootGroups hs hnod hrank).root a ha).plus.vector_weight
      (((fr.toRootGroups hs hnod hrank).root a ha).plus_vector hs.support hnod ha) hv
  minus a ha _ hv :=
    hrank.spans (neg_ne_zero.mpr ((d.positive a).mp ha).1)
      ((fr.toRootGroups hs hnod hrank).root a ha).minus.vector_weight
      (((fr.toRootGroups hs hnod hrank).root a ha).minus_vector hs.support hnod ha) hv

/-- Canonical `n`-compatible root parameter for any signed root `γ ∈ R = negatedRoots d`. -/
def param (γ : F.P) (hγ : γ ∈ negatedRoots d) : F.Parameter γ := by
  classical
  exact if hpos : γ ∈ posNegatedRoots d then (fr.root γ hpos).plus
  else
    have hneg : -γ ∈ posNegatedRoots d := by
      obtain ⟨hγs, hγw⟩ := (mem_negatedRoots d).mp hγ
      have hnp : -γ ∈ d.roots := ((d.mem_signedRoots γ).mp hγs).resolve_left fun hp =>
        hpos (mem_posNegatedRoots.mpr ⟨hp, hγw⟩)
      exact mem_posNegatedRoots.mpr ⟨hnp, by rw [map_neg, hγw, neg_neg]⟩
    { u := (fr.root (-γ) hneg).minus.u
      zero := (fr.root (-γ) hneg).minus.zero
      add := (fr.root (-γ) hneg).minus.add
      regular := (fr.root (-γ) hneg).minus.regular
      scales := fun t x => by
        simpa only [neg_neg] using (fr.root (-γ) hneg).minus.scales t x }

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem param_pos {γ : F.P} (hγ : γ ∈ negatedRoots d) (hpos : γ ∈ posNegatedRoots d) :
    fr.param γ hγ = (fr.root γ hpos).plus := by
  classical
  unfold param
  exact dite_eq_left hpos

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem param_neg_u (hs : d.RootSupport) {γ : F.P} (hγ : γ ∈ negatedRoots d)
    (hneg : -γ ∈ posNegatedRoots d) (t : K) :
    (fr.param γ hγ).u t = (fr.root (-γ) hneg).minus.u t := by
  classical
  have hnot : γ ∉ posNegatedRoots d := fun hp =>
    hs.signed.asymmetric (mem_posNegatedRoots.mp hp).1 (mem_posNegatedRoots.mp hneg).1
  unfold param
  rw [dite_eq_right hnot]

/-- Canonical `n`-compatible root vector `E_* (γ)` for every `γ ∈ R = negatedRoots d`. -/
def E (γ : F.P) : G.lie := by
  classical
  exact if hγ : γ ∈ negatedRoots d then (fr.param γ hγ).vector else 0

omit [Algebra.FiniteType K A] in
theorem E_pos {γ : F.P} (hpos : γ ∈ posNegatedRoots d) :
    fr.E γ = (fr.root γ hpos).plus.vector := by
  classical
  have hγ := posNegatedRoots_subset_negatedRoots hpos
  unfold E
  rw [dite_eq_left hγ, fr.param_pos hγ hpos]

omit [Algebra.FiniteType K A] in
theorem E_neg (hs : d.RootSupport) {γ : F.P} (hneg : -γ ∈ posNegatedRoots d) :
    fr.E γ = (fr.root (-γ) hneg).minus.vector := by
  classical
  have hγ : γ ∈ negatedRoots d := by
    have := neg_mem_negatedRoots (posNegatedRoots_subset_negatedRoots hneg)
    rwa [neg_neg] at this
  unfold E
  rw [dite_eq_left hγ]
  apply Subtype.ext; apply Dual.ext; intro f
  rw [Parameter.vector_apply, Parameter.vector_apply]
  have hpoly : (fr.param γ hγ).path.eval f = (fr.root (-γ) hneg).minus.path.eval f := by
    apply Polynomial.funext; intro t
    rw [← Point.specializeAt_eval, ← Point.specializeAt_eval, Parameter.path_at, Parameter.path_at,
      fr.param_neg_u hs hγ hneg t]
  rw [hpoly]

omit [Algebra.FiniteType K A] in
theorem E_weight {γ : F.P} (hγ : γ ∈ negatedRoots d) : F.T.Weight γ (fr.E γ) := by
  classical
  unfold E
  rw [dite_eq_left hγ]
  exact Parameter.vector_weight _

omit [Algebra.FiniteType K A] in
theorem E_ne_zero (hs : d.RootSupport) (hnod : d.NoDouble) {γ : F.P} (hγ : γ ∈ negatedRoots d) :
    fr.E γ ≠ 0 := by
  obtain ⟨hγs, hγw⟩ := (mem_negatedRoots d).mp hγ
  rcases (d.mem_signedRoots γ).mp hγs with hpos | hneg
  · have hp : γ ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hpos, hγw⟩
    rw [fr.E_pos hp]
    exact (fr.root γ hp).plus_vector hs hnod hpos
  · have hn : -γ ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hneg, by rw [map_neg, hγw, neg_neg]⟩
    rw [fr.E_neg hs hn]
    exact (fr.root (-γ) hn).minus_vector hs hnod hneg

theorem E_spans (hs : d.RootSupport) (hnod : d.NoDouble) (hrank : d.RootRank)
    {γ : F.P} (hγ : γ ∈ negatedRoots d) {v : G.lie} (hv : F.T.Weight γ v) :
    ∃ c : K, v = c • fr.E γ :=
  hrank.spans (d.signedRoot_ne ⟨γ, ((mem_negatedRoots d).mp hγ).1⟩)
    (fr.E_weight hγ) (fr.E_ne_zero hs hnod hγ) hv

omit [Algebra.FiniteType K A] in
theorem root_congr {a b : F.P} (h : a = b) (ha : a ∈ posNegatedRoots d)
    (hb : b ∈ posNegatedRoots d) :
    (∀ t, (fr.root a ha).plus.u t = (fr.root b hb).plus.u t) ∧
    (∀ t, (fr.root a ha).minus.u t = (fr.root b hb).minus.u t) ∧
    (fr.root a ha).n = (fr.root b hb).n ∧
    (fr.root a ha).plus.vector = (fr.root b hb).plus.vector ∧
    (fr.root a ha).minus.vector = (fr.root b hb).minus.vector := by
  subst h
  exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

omit [Algebra.FiniteType K A] in
theorem E_neg_pos (hs : d.RootSupport) {α : F.P} (hpos : α ∈ posNegatedRoots d) :
    fr.E (-α) = (fr.root α hpos).minus.vector := by
  have hnn : -(-α) ∈ posNegatedRoots d := by rwa [neg_neg]
  rw [fr.E_neg hs hnn]
  exact (fr.root_congr (neg_neg α) hnn hpos).2.2.2.2

omit [Algebra.FiniteType K A] in
theorem n_conj_param (hstr : p.Strong) (hs : d.RootSupport)
    {γ : F.P} (hγ : γ ∈ negatedRoots d) (t : K) :
    p.n * (fr.param γ hγ).u t * p.n = (fr.param (-γ) (neg_mem_negatedRoots hγ)).u t := by
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  obtain ⟨hγs, hγw⟩ := (mem_negatedRoots d).mp hγ
  rcases (d.mem_signedRoots γ).mp hγs with hpos | hneg
  · have hp : γ ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hpos, hγw⟩
    have hnn : -(-γ) ∈ posNegatedRoots d := by rwa [neg_neg]
    rw [fr.param_pos hγ hp, fr.param_neg_u hs (neg_mem_negatedRoots hγ) hnn,
      (fr.root_congr (neg_neg γ) hnn hp).2.1 t]
    exact fr.compat γ hp t
  · have hn : -γ ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hneg, by rw [map_neg, hγw, neg_neg]⟩
    rw [fr.param_neg_u hs hγ hn, fr.param_pos (neg_mem_negatedRoots hγ) hn]
    exact (fr.compat (-γ) hn).conj_minus hn2 t

omit [Algebra.FiniteType K A] in
theorem localAd_n_E (hstr : p.Strong) (hs : d.RootSupport)
    {γ : F.P} (hγ : γ ∈ negatedRoots d) :
    localAd p.n (fr.E γ) = fr.E (-γ) := by
  classical
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  have hng := neg_mem_negatedRoots hγ
  unfold E
  rw [dite_eq_left hγ, dite_eq_left hng]
  exact localAd_parameter_vector_inv hn2 (fr.n_conj_param hstr hs hγ)

/-- Opposite-orientation `Root.n_compatible_conj_eq`: when `s_α(β) < 0` (`-s_α(β) ∈ d.roots`),
conjugating `r_β` by `r_α.n` still sends `r_β.plus ↔ r_{-s_α β}.minus` identically! -/
theorem rootN_conj_param_neg (hsupp : d.RootSupport) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hstr : p.Strong) {α β : F.P}
    (hα : α ∈ posNegatedRoots d) (hβ : β ∈ posNegatedRoots d)
    (hneg : -(d.rootReflection α β) ∈ posNegatedRoots d) :
    (∀ t, (fr.root α hα).n * (fr.root β hβ).plus.u t * (fr.root α hα).n =
      (fr.root (-(d.rootReflection α β)) hneg).minus.u t) ∧
    (∀ t, (fr.root α hα).n * (fr.root β hβ).minus.u t * (fr.root α hα).n =
      (fr.root (-(d.rootReflection α β)) hneg).plus.u t) := by
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  set rα := fr.root α hα
  set rβ := fr.root β hβ
  set γ := -(d.rootReflection α β)
  set rγ := fr.root γ hneg
  have hαr : α ∈ d.roots := (mem_posNegatedRoots.mp hα).1
  have hβr : β ∈ d.roots := (mem_posNegatedRoots.mp hβ).1
  have hγr : γ ∈ d.roots := (mem_posNegatedRoots.mp hneg).1
  have hγs : γ ∈ d.signedRoots := (d.mem_signedRoots γ).mpr (Or.inl hγr)
  have hγns : -γ ∈ d.signedRoots := (d.mem_signedRoots (-γ)).mpr (Or.inr (by rwa [neg_neg]))
  have hα_comm : p.n * rα.n = rα.n * p.n := by
    have h := (fr.compat α hα).n_comm hn2 hαr
    calc p.n * rα.n = (p.n * rα.n * p.n) * p.n := by rw [mul_assoc, hn2, mul_one]
      _ = rα.n * p.n := by rw [h]
  let p_plus : F.Parameter γ :=
    Parameter.conjBy rβ.minus rα.n (d.rootReflection α) rα.implements (Root.n_sq rα)
      (by rw [map_neg])
  let p_minus : F.Parameter (-γ) :=
    Parameter.conjBy rβ.plus rα.n (d.rootReflection α) rα.implements (Root.n_sq rα)
      (by simp [γ])
  obtain ⟨c, hc⟩ := Parameter.unique_up_to_scale hsupp hnod hrank hγs p_plus rγ.plus
    (rγ.plus_vector hsupp hnod hγr)
  obtain ⟨c', hc'⟩ := Parameter.unique_up_to_scale hsupp hnod hrank hγns p_minus rγ.minus
    (rγ.minus_vector hsupp hnod hγr)
  have hcoroot_conj : ∀ z : Kˣ,
      rα.n * F.T.τ (cocharacter (d.coroot β) z⁻¹) * rα.n =
        F.T.τ (cocharacter (d.coroot γ) z) := by
    intro z
    obtain ⟨u, hu, hch⟩ := rα.implements (cocharacter (d.coroot β) z⁻¹)
    rw [rα.inv] at hu
    rw [hu]
    congr 1
    have hmet_eq : d.metric γ γ = d.metric β β := by
      change d.metric (-(d.rootReflection α β)) (-(d.rootReflection α β)) = d.metric β β
      rw [d.metric_neg, metric_neg_right, neg_neg, d.metric_invariant hαr]
    have hβ_pos_met : 0 < d.metric β β := d.metric_pos ((d.positive β).mp hβr).1
    have hpair : ∀ a : F.P, character a u = character a (cocharacter (d.coroot γ) z) := by
      intro a
      rw [← hch a, character_pair, character_pair, inv_zpow, ← zpow_neg]
      congr 1
      have h1 := d.metric_pair hβr (d.rootReflection α a)
      have h2 := d.metric_pair hγr a
      have h3 : d.metric (d.rootReflection α a) β = -d.metric a γ := by
        have hi := d.metric_invariant hαr (d.rootReflection α a) β
        rw [reflection_involutive hαr] at hi
        change d.metric (d.rootReflection α a) β = -d.metric a (-(d.rootReflection α β))
        rw [metric_neg_right, neg_neg]
        exact hi.symm
      rw [h3] at h1
      rw [hmet_eq] at h2
      nlinarith
    funext j
    simpa only [character_unit] using hpair (unitVector j)
  -- Conjugated Gauss identity for `rβ` by `rβ.n`:
  -- `rβ.plus.u z = rβ.minus.u z⁻¹ * rβ.n * h_β(z⁻¹) * rβ.minus.u z⁻¹`
  have hgauss_flip : ∀ z : Kˣ,
      rβ.plus.u (z : K) =
        rβ.minus.u (↑(z⁻¹) : K) * rβ.n * F.T.τ (cocharacter (d.coroot β) z⁻¹) *
          rβ.minus.u (↑(z⁻¹) : K) := by
    intro z
    have hg := congrArg (fun g => rβ.n * g * rβ.n) (rβ.gauss z)
    rw [Root.n_conj_minus rβ hβr (z : K)] at hg
    have hbn2 := Root.n_sq rβ
    have hconj_h : rβ.n * F.T.τ (cocharacter (d.coroot β) z) * rβ.n =
        F.T.τ (cocharacter (d.coroot β) z⁻¹) := by
      have hc1 := rβ.conjugate_n (cocharacter (d.coroot β) z)
      rw [character_pair, (d.reflection β hβr).1] at hc1
      have hsq : cocharacter (d.coroot β) ((z ^ (2 : ℤ))⁻¹) =
          cocharacter (d.coroot β) z⁻¹ * cocharacter (d.coroot β) z⁻¹ := by
        funext i; simp only [cocharacter, Pi.mul_apply, zpow_two, mul_inv, mul_zpow]
      have h1 : F.T.τ (cocharacter (d.coroot β) z) * rβ.n =
          rβ.n * F.T.τ (cocharacter (d.coroot β) z⁻¹) := by
        have h' := congrArg (· * F.T.τ (cocharacter (d.coroot β) z)) hc1
        rw [inv_mul_cancel_right, hsq, map_mul, mul_assoc, mul_assoc, ← map_mul] at h'
        have hmul1 : cocharacter (d.coroot β) z⁻¹ * cocharacter (d.coroot β) z = 1 := by
          funext i; simp only [cocharacter, Pi.mul_apply, ← mul_zpow, inv_mul_cancel, one_zpow]; rfl
        rw [hmul1, map_one, mul_one] at h'
        exact h'
      calc rβ.n * F.T.τ (cocharacter (d.coroot β) z) * rβ.n
          = rβ.n * (F.T.τ (cocharacter (d.coroot β) z) * rβ.n) := by rw [mul_assoc]
        _ = rβ.n * (rβ.n * F.T.τ (cocharacter (d.coroot β) z⁻¹)) := by rw [h1]
        _ = F.T.τ (cocharacter (d.coroot β) z⁻¹) := by rw [← mul_assoc, hbn2, one_mul]
    rw [hg]
    have h3 : rβ.n * rβ.n * rβ.n = rβ.n := by rw [hbn2, one_mul]
    calc rβ.n * (rβ.plus.u ↑z⁻¹ * rβ.n * F.T.τ (cocharacter (d.coroot β) z) *
            rβ.plus.u ↑z⁻¹) * rβ.n
        = (rβ.n * rβ.plus.u ↑z⁻¹ * rβ.n) * rβ.n *
            (rβ.n * F.T.τ (cocharacter (d.coroot β) z) * rβ.n) *
            (rβ.n * rβ.plus.u ↑z⁻¹ * rβ.n) := by
          have h1 : (rβ.n * rβ.plus.u ↑z⁻¹ * rβ.n) * rβ.n *
              (rβ.n * F.T.τ (cocharacter (d.coroot β) z) * rβ.n) *
              (rβ.n * rβ.plus.u ↑z⁻¹ * rβ.n) =
              rβ.n * rβ.plus.u ↑z⁻¹ * (rβ.n * rβ.n * rβ.n) *
              F.T.τ (cocharacter (d.coroot β) z) * (rβ.n * rβ.n) *
              rβ.plus.u ↑z⁻¹ * rβ.n := by simp only [mul_assoc]
          rw [h1, h3, hbn2, mul_one]
          simp only [mul_assoc]
      _ = rβ.minus.u ↑z⁻¹ * rβ.n * F.T.τ (cocharacter (d.coroot β) z⁻¹) * rβ.minus.u ↑z⁻¹ := by
          rw [Root.n_conj_plus rβ hβr, hconj_h]
  let r_conj : d.Root γ :=
    { plus := p_plus
      minus := p_minus
      positive := fun t => by rw [hc t]; exact rγ.positive _
      negative := fun t => by rw [hc' t]; exact rγ.negative _
      n := rα.n * rβ.n * rα.n
      gauss := fun z => by
        change rα.n * rβ.plus.u z * rα.n =
          (rα.n * rβ.minus.u ↑z⁻¹ * rα.n) * (rα.n * rβ.n * rα.n) *
            F.T.τ (cocharacter (d.coroot γ) z) * (rα.n * rβ.minus.u ↑z⁻¹ * rα.n)
        rw [← hcoroot_conj z, hgauss_flip z]
        have hsq := Root.n_sq rα
        calc rα.n * (rβ.minus.u ↑z⁻¹ * rβ.n * F.T.τ (cocharacter (d.coroot β) z⁻¹) *
                rβ.minus.u ↑z⁻¹) * rα.n
            = (rα.n * rβ.minus.u ↑z⁻¹ * rα.n) * (rα.n * rβ.n * rα.n) *
                (rα.n * F.T.τ (cocharacter (d.coroot β) z⁻¹) * rα.n) *
                (rα.n * rβ.minus.u ↑z⁻¹ * rα.n) := by
              simp only [mul_assoc]
              have h1 : rα.n * (rα.n * (rβ.n * (rα.n * (rα.n *
                  (F.T.τ (cocharacter (d.coroot β) z⁻¹) * (rα.n * (rα.n *
                  (rβ.minus.u ↑z⁻¹ * rα.n)))))))) =
                  rβ.n * (F.T.τ (cocharacter (d.coroot β) z⁻¹) * (rβ.minus.u ↑z⁻¹ * rα.n)) := by
                rw [← mul_assoc rα.n rα.n, hsq, one_mul,
                  ← mul_assoc rα.n rα.n, hsq, one_mul,
                  ← mul_assoc rα.n rα.n, hsq, one_mul]
              rw [h1] }
  have hcomp_conj : Root.NCompatible p.n r_conj := by
    intro t
    change p.n * (rα.n * rβ.minus.u t * rα.n) * p.n = rα.n * rβ.plus.u t * rα.n
    calc p.n * (rα.n * rβ.minus.u t * rα.n) * p.n
        = (p.n * rα.n) * rβ.minus.u t * (rα.n * p.n) := by simp only [mul_assoc]
      _ = (rα.n * p.n) * rβ.minus.u t * (p.n * rα.n) := by rw [hα_comm]
      _ = rα.n * (p.n * rβ.minus.u t * p.n) * rα.n := by simp only [mul_assoc]
      _ = rα.n * rβ.plus.u t * rα.n := by rw [(fr.compat β hβ).conj_minus hn2 t]
  have huniq := Root.n_compatible_unique hsupp hnod hrank hγr (fr.compat γ hneg) hcomp_conj
  exact ⟨huniq.2.1, huniq.1⟩

/-- For ALL `α ∈ R⁺` and ALL `γ ∈ R`, conjugation by `(fr.root α hα).n` carries `fr.param γ`
to `fr.param (s_α γ)` identically! -/
theorem rootN_conj_param (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α γ : F.P} (hα : α ∈ posNegatedRoots d) (hγ : γ ∈ negatedRoots d) (t : K) :
    (fr.root α hα).n * (fr.param γ hγ).u t * (fr.root α hα).n =
      (fr.param (d.rootReflection α γ)
        (rootReflection_mem_negatedRoots p hs (mem_posNegatedRoots.mp hα).1
          (mem_posNegatedRoots.mp hα).2 hγ)).u t := by
  have hstr : p.Strong := hs.support.strong p
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  have hαr : α ∈ d.roots := (mem_posNegatedRoots.mp hα).1
  have hαw : d.w₀ α = -α := (mem_posNegatedRoots.mp hα).2
  set γ' := d.rootReflection α γ
  have hγ' : γ' ∈ negatedRoots d := rootReflection_mem_negatedRoots p hs hαr hαw hγ
  obtain ⟨hγs, hγw⟩ := (mem_negatedRoots d).mp hγ
  obtain ⟨hγ's, hγ'w⟩ := (mem_negatedRoots d).mp hγ'
  rcases (d.mem_signedRoots γ).mp hγs with hγp | hγn
  · have hγpos : γ ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hγp, hγw⟩
    rw [fr.param_pos hγ hγpos]
    rcases (d.mem_signedRoots γ').mp hγ's with hγ'p | hγ'n
    · have hγ'pos : γ' ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hγ'p, hγ'w⟩
      rw [fr.param_pos hγ' hγ'pos]
      exact (Root.n_compatible_conj_eq hs.support hnod hrank hn2 hαr hγp hγ'p
        (fr.compat α hα) (fr.compat γ hγpos) (fr.compat γ' hγ'pos)).1 t
    · have hγ'neg : -γ' ∈ posNegatedRoots d :=
        mem_posNegatedRoots.mpr ⟨hγ'n, by rw [map_neg, hγ'w, neg_neg]⟩
      rw [fr.param_neg_u hs.support hγ' hγ'neg]
      exact (fr.rootN_conj_param_neg hs.support hnod hrank hstr hα hγpos hγ'neg).1 t
  · have hγneg : -γ ∈ posNegatedRoots d :=
      mem_posNegatedRoots.mpr ⟨hγn, by rw [map_neg, hγw, neg_neg]⟩
    rw [fr.param_neg_u hs.support hγ hγneg]
    rcases (d.mem_signedRoots γ').mp hγ's with hγ'p | hγ'n
    · have hγ'pos : γ' ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hγ'p, hγ'w⟩
      rw [fr.param_pos hγ' hγ'pos]
      have hneg_ref : -(d.rootReflection α (-γ)) ∈ posNegatedRoots d := by
        rwa [map_neg, neg_neg]
      have heq_ref : -(d.rootReflection α (-γ)) = γ' := by rw [map_neg, neg_neg]
      rw [(fr.root_congr heq_ref hneg_ref hγ'pos).1 t |>.symm]
      exact (fr.rootN_conj_param_neg hs.support hnod hrank hstr hα hγneg hneg_ref).2 t
    · have hγ'neg : -γ' ∈ posNegatedRoots d :=
        mem_posNegatedRoots.mpr ⟨hγ'n, by rw [map_neg, hγ'w, neg_neg]⟩
      rw [fr.param_neg_u hs.support hγ' hγ'neg]
      have href_neg : d.rootReflection α (-γ) = -γ' := map_neg _ γ
      have hmem_ref : d.rootReflection α (-γ) ∈ posNegatedRoots d := href_neg ▸ hγ'neg
      have hr := Root.n_compatible_conj_eq hs.support hnod hrank hn2 hαr hγn
        (mem_posNegatedRoots.mp hmem_ref).1 (fr.compat α hα) (fr.compat (-γ) hγneg)
        (fr.compat (d.rootReflection α (-γ)) hmem_ref)
      rw [hr.2.1 t]
      exact (fr.root_congr href_neg hmem_ref hγ'neg).2.1 t

/-- Canonical sign-free action of `(fr.root α hα).n` on `fr.E γ` for ALL `α ∈ R⁺, γ ∈ R`! -/
theorem localAd_rootN_E (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α γ : F.P} (hα : α ∈ posNegatedRoots d) (hγ : γ ∈ negatedRoots d) :
    localAd (fr.root α hα).n (fr.E γ) = fr.E (d.rootReflection α γ) := by
  classical
  have hγ' := rootReflection_mem_negatedRoots p hs (mem_posNegatedRoots.mp hα).1
    (mem_posNegatedRoots.mp hα).2 hγ
  unfold E
  rw [dite_eq_left hγ, dite_eq_left hγ']
  exact localAd_parameter_vector_inv (Root.n_sq (fr.root α hα))
    (fr.rootN_conj_param hs hnod hrank hα hγ)

/-- Commutation of `(fr.root α).n` and `(fr.root β).n` when `α ⊥ β` (`s_α(β) = β`). -/
theorem rootN_comm_of_orth (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α β : F.P} (hα : α ∈ posNegatedRoots d) (hβ : β ∈ posNegatedRoots d)
    (horth : Lattice.pair β (d.coroot α) = 0) :
    Commute (fr.root α hα).n (fr.root β hβ).n := by
  have hstr : p.Strong := hs.support.strong p
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  have href : d.rootReflection α β = β := by rw [d.reflection_apply, horth, zero_smul, sub_zero]
  have hmem_ref : d.rootReflection α β ∈ posNegatedRoots d := href.symm ▸ hβ
  have hconj := (Root.n_compatible_conj_eq hs.support hnod hrank hn2
    (mem_posNegatedRoots.mp hα).1 (mem_posNegatedRoots.mp hβ).1
    (mem_posNegatedRoots.mp hmem_ref).1
    (fr.compat α hα) (fr.compat β hβ) (fr.compat (d.rootReflection α β) hmem_ref)).2.2.1
  have hconj' : (fr.root α hα).n * (fr.root β hβ).n * (fr.root α hα).n = (fr.root β hβ).n :=
    hconj.trans (fr.root_congr href hmem_ref hβ).2.2.1
  change (fr.root α hα).n * (fr.root β hβ).n = (fr.root β hβ).n * (fr.root α hα).n
  calc (fr.root α hα).n * (fr.root β hβ).n
      = ((fr.root α hα).n * (fr.root β hβ).n * (fr.root α hα).n) * (fr.root α hα).n := by
        rw [mul_assoc, Root.n_sq, mul_one]
    _ = (fr.root β hβ).n * (fr.root α hα).n := by rw [hconj']

end NCompatFrame
end CanonicalFrame

/-! ### Part 3: Divided powers on `α`-strings (`m ∈ {0, 1, 2, 3}`), `R_*`, `S_*`, and `Root.q`-invariance -/

section StringFormulas

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {p : d.RootGroups} (fr : NCompatFrame p)

/-- Polynomial evaluation of `localAd (q.u t) x` truncated at `m + 1` whenever higher terms vanish. -/
theorem parameter_expansion_exact {a : F.P} (q : F.Parameter a) (x : G.lie) (m : ℕ)
    (hhi : ∀ n : ℕ, m < n → q.term x n = 0) (t : K) :
    localAd (q.u t) x = ∑ j ∈ Finset.range (m + 1), t ^ j • q.term x j := by
  obtain ⟨N, hN, hsum⟩ := q.expansion_large x (m + 1)
  rw [hsum t]
  symm
  refine Finset.sum_subset (Finset.range_mono hN) ?_
  intro n _ hn
  rw [Finset.mem_range] at hn
  rw [hhi n (by omega), smul_zero]

/-- On an `α`-string bottom `γ₀ ∈ R \ {±α}` (`γ₀ - α ∉ Φ`), `r.minus.u t` fixes `E_* (γ₀)`,
`r.plus.u t` expands up to degree `m = -⟨γ₀, α^∨⟩`, `localAd (r.plus.u 1) (E_* γ₀)` is fixed by
`Root.q r t` for all `t`, and `localAd r.n (term j) = term (m - j)`. -/
theorem string_bottom_divided_powers (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α γ₀ : F.P} (hα : α ∈ posNegatedRoots d) (hγ₀ : γ₀ ∈ negatedRoots d)
    (hne : γ₀ ≠ α) (hneg : γ₀ ≠ -α) (hbot : γ₀ - α ∉ d.signedRoots) :
    let r := fr.root α hα
    let m : ℕ := (-Lattice.pair γ₀ (d.coroot α)).toNat
    ((m : ℤ) = -Lattice.pair γ₀ (d.coroot α)) ∧ m ≤ 3 ∧
    (∀ t : K, localAd (r.minus.u t) (fr.E γ₀) = fr.E γ₀) ∧
    (∀ t : K, localAd (r.plus.u t) (fr.E γ₀) =
      ∑ j ∈ Finset.range (m + 1), t ^ j • r.plus.term (fr.E γ₀) j) ∧
    (∀ t : K, localAd (Root.q r t) (localAd (r.plus.u 1) (fr.E γ₀)) =
      localAd (r.plus.u 1) (fr.E γ₀)) ∧
    (∀ j ≤ m, localAd r.n (r.plus.term (fr.E γ₀) j) = r.plus.term (fr.E γ₀) (m - j)) ∧
    r.plus.term (fr.E γ₀) m = fr.E (γ₀ + (m : ℤ) • α) := by
  intro r m
  have hαr : α ∈ d.roots := (mem_posNegatedRoots.mp hα).1
  have hαs : α ∈ d.signedRoots := (d.mem_signedRoots α).mpr (Or.inl hαr)
  have hγ₀s : γ₀ ∈ d.signedRoots := ((mem_negatedRoots d).mp hγ₀).1
  have hst := alpha_string_structure p hs hnod hαs hγ₀s hne hneg hbot
  rw [signedCoroot_eq_pos hαr] at hst
  obtain ⟨⟨hm0, hm3⟩, hin, hout_above, hout_below⟩ := hst
  have hm_eq : (m : ℤ) = -Lattice.pair γ₀ (d.coroot α) := Int.toNat_of_nonneg hm0
  have hm_le3 : m ≤ 3 := by omega
  have hminus_fix : ∀ t : K, localAd (r.minus.u t) (fr.E γ₀) = fr.E γ₀ := by
    intro t
    apply r.minus.fixed_of_terms
    intro n hn
    have hwt := r.minus.term_weight (fr.E_weight hγ₀) n
    rw [smul_neg, ← sub_eq_add_neg] at hwt
    by_contra hne0
    have h := hout_below n hn
    have hmem : γ₀ - (n : ℤ) • α ∈ d.signedRoots :=
      (d.mem_signedRoots _).mpr (hs.support _ h.2 _ hne0 hwt)
    exact h.1 hmem
  have hplus_hi : ∀ n : ℕ, m < n → r.plus.term (fr.E γ₀) n = 0 := by
    intro n hn
    have hwt := r.plus.term_weight (fr.E_weight hγ₀) n
    by_contra hne0
    have h := hout_above n (by omega)
    have hmem : γ₀ + (n : ℤ) • α ∈ d.signedRoots :=
      (d.mem_signedRoots _).mpr (hs.support _ h.2 _ hne0 hwt)
    exact h.1 hmem
  have hplus_exp : ∀ t : K, localAd (r.plus.u t) (fr.E γ₀) =
      ∑ j ∈ Finset.range (m + 1), t ^ j • r.plus.term (fr.E γ₀) j :=
    parameter_expansion_exact r.plus (fr.E γ₀) m hplus_hi
  have hq_fix : ∀ t : K, localAd (Root.q r t) (localAd (r.plus.u 1) (fr.E γ₀)) =
      localAd (r.plus.u 1) (fr.E γ₀) := by
    intro t
    rw [Root.q, ← localAd_mul]
    have hp2 : r.plus.u 1 * r.plus.u 1 = 1 := by
      rw [← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]
    have hmul : r.plus.u 1 * r.minus.u t * r.plus.u 1 * r.plus.u 1 = r.plus.u 1 * r.minus.u t := by
      rw [mul_assoc, hp2, mul_one]
    rw [hmul, localAd_mul, hminus_fix t]
  have hn_fix : localAd r.n (localAd (r.plus.u 1) (fr.E γ₀)) = localAd (r.plus.u 1) (fr.E γ₀) := by
    simpa only [Root.q_one] using hq_fix 1
  have hn_swap : ∀ j ≤ m, localAd r.n (r.plus.term (fr.E γ₀) j) = r.plus.term (fr.E γ₀) (m - j) := by
    intro j hj
    have hproj := congrArg (d.weightProj (γ₀ + ((m - j : ℕ) : ℤ) • α)) hn_fix
    rw [hplus_exp 1, map_sum, map_sum, map_sum] at hproj
    have hL : ∑ k ∈ Finset.range (m + 1),
        d.weightProj (γ₀ + ((m - j : ℕ) : ℤ) • α) (localAd r.n ((1 : K) ^ k • r.plus.term (fr.E γ₀) k)) =
        localAd r.n (r.plus.term (fr.E γ₀) j) := by
      rw [Finset.sum_eq_single j]
      · rw [one_pow, one_smul]
        apply d.weightProj_same
        have hw := r.implements.adjoint (r.plus.term_weight (fr.E_weight hγ₀) j)
        have href : d.rootReflection α (γ₀ + (j : ℤ) • α) = γ₀ + ((m - j : ℕ) : ℤ) • α := by
          rw [d.reflection_apply, add_pair, smul_pair, (d.reflection α hαr).1]
          have hsub : (j : ℤ) - (Lattice.pair γ₀ (d.coroot α) + (j : ℤ) * 2) = ((m - j : ℕ) : ℤ) := by
            omega
          rw [add_sub_assoc, ← sub_smul, hsub]
        rwa [href] at hw
      · intro k hk hkj
        rw [one_pow, one_smul]
        have hwt := r.implements.adjoint (r.plus.term_weight (fr.E_weight hγ₀) k)
        have href : d.rootReflection α (γ₀ + (k : ℤ) • α) = γ₀ + ((m : ℤ) - k) • α := by
          rw [d.reflection_apply, add_pair, smul_pair, (d.reflection α hαr).1]
          have hsub : (k : ℤ) - (Lattice.pair γ₀ (d.coroot α) + (k : ℤ) * 2) = (m : ℤ) - k := by
            omega
          rw [add_sub_assoc, ← sub_smul, hsub]
        rw [href] at hwt
        refine d.weightProj_other (fun heq => ?_) hwt
        have hp := congrArg (fun x => Lattice.pair x (d.coroot α)) heq
        rw [add_pair, add_pair, smul_pair, smul_pair, (d.reflection α hαr).1] at hp
        omega
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    have hR : ∑ k ∈ Finset.range (m + 1),
        d.weightProj (γ₀ + ((m - j : ℕ) : ℤ) • α) ((1 : K) ^ k • r.plus.term (fr.E γ₀) k) =
        r.plus.term (fr.E γ₀) (m - j) := by
      rw [Finset.sum_eq_single (m - j)]
      · rw [one_pow, one_smul]
        exact d.weightProj_same (r.plus.term_weight (fr.E_weight hγ₀) (m - j))
      · intro k hk hkne
        rw [one_pow, one_smul]
        refine d.weightProj_other (fun heq => ?_) (r.plus.term_weight (fr.E_weight hγ₀) k)
        have hp := congrArg (fun x => Lattice.pair x (d.coroot α)) heq
        rw [add_pair, add_pair, smul_pair, smul_pair, (d.reflection α hαr).1] at hp
        omega
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    rw [hL, hR] at hproj
    exact hproj
  have htop : r.plus.term (fr.E γ₀) m = fr.E (γ₀ + (m : ℤ) • α) := by
    have h0 := hn_swap 0 (Nat.zero_le m)
    rw [Nat.sub_zero, r.plus.term_zero] at h0
    have href : d.rootReflection α γ₀ = γ₀ + (m : ℤ) • α := by
      rw [d.reflection_apply, show Lattice.pair γ₀ (d.coroot α) = -(m : ℤ) by omega,
        neg_smul, sub_neg_eq_add]
    rw [← h0, fr.localAd_rootN_E hs hnod hrank hα hγ₀, href]
  exact ⟨hm_eq, hm_le3, hminus_fix, hplus_exp, hq_fix, hn_swap, htop⟩

/-- Universal `m = 1` bracket formula on `R`: for ALL `α, γ₀ ∈ R` with `γ₀ - α ∉ Φ` and
`⟨γ₀, α^∨⟩ = -1`, `[E_* γ₀, E_* α] = E_* (γ₀ + α)` with coefficient literally `1`! -/
theorem ad_E_m1 (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α γ₀ : F.P} (hα : α ∈ negatedRoots d) (hγ₀ : γ₀ ∈ negatedRoots d)
    (hbot : γ₀ - α ∉ d.signedRoots) (hpair : Lattice.pair γ₀ (signedCoroot d α) = -1) :
    G.model.ad (fr.E γ₀) (fr.E α) = fr.E (γ₀ + α) := by
  have hstr : p.Strong := hs.support.strong p
  have hαs := ((mem_negatedRoots d).mp hα).1
  have hαw := ((mem_negatedRoots d).mp hα).2
  have hne : γ₀ ≠ α := fun h => by
    rw [h, signedCoroot_pair_self d hαs] at hpair; omega
  have hneg : γ₀ ≠ -α := fun h => by
    rw [h, neg_pair, signedCoroot_pair_self d hαs] at hpair; omega
  rcases (d.mem_signedRoots α).mp hαs with hαp | hαn
  · have hαpos : α ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hαp, hαw⟩
    have hdp := string_bottom_divided_powers fr hs hnod hrank hαpos hγ₀ hne hneg hbot
    rw [signedCoroot_eq_pos hαp] at hpair
    have hm1 : (-Lattice.pair γ₀ (d.coroot α)).toNat = 1 := by omega
    have htop := hdp.2.2.2.2.2.2
    rw [hm1, Parameter.term_one, Nat.cast_one, one_smul] at htop
    rwa [← fr.E_pos hαpos] at htop
  · have hαneg : -α ∈ posNegatedRoots d :=
      mem_posNegatedRoots.mpr ⟨hαn, by rw [map_neg, hαw, neg_neg]⟩
    have hγ₀neg := neg_mem_negatedRoots hγ₀
    have hbot' : (-γ₀) - (-α) ∉ d.signedRoots := by
      intro hmem
      have h' := neg_mem_signedRoots hmem
      rw [sub_neg_eq_add, neg_add, neg_neg, ← sub_eq_add_neg] at h'
      exact hbot h'
    have hpair' : Lattice.pair (-γ₀) (d.coroot (-α)) = -1 := by
      rw [signedCoroot_eq_neg hs.support hαn, pair_neg_right] at hpair
      rw [neg_pair]; omega
    have hdp := string_bottom_divided_powers fr hs hnod hrank hαneg hγ₀neg
      (fun h => hne (neg_injective h)) (fun h => hneg (by rw [← neg_neg γ₀, h, neg_neg])) hbot'
    have hm1 : (-Lattice.pair (-γ₀) (d.coroot (-α))).toNat = 1 := by omega
    have htop := hdp.2.2.2.2.2.2
    rw [hm1, Parameter.term_one, Nat.cast_one, one_smul] at htop
    rw [← fr.E_pos hαneg] at htop
    have hact := congrArg (localAd p.n) htop
    have hsum_mem : γ₀ + α ∈ negatedRoots d := by
      have h1 := add_mem_signedRoots_of_pair_neg p hs hnod hαs ((mem_negatedRoots d).mp hγ₀).1
        hne hneg (by omega)
      exact (mem_negatedRoots d).mpr ⟨h1, by
        rw [map_add, ((mem_negatedRoots d).mp hγ₀).2, hαw, neg_add]⟩
    rw [localAd_ad, fr.localAd_n_E hstr hs.support hγ₀neg,
      fr.localAd_n_E hstr hs.support (posNegatedRoots_subset_negatedRoots hαneg),
      show -γ₀ + -α = -(γ₀ + α) by abel,
      fr.localAd_n_E hstr hs.support (neg_mem_negatedRoots hsum_mem),
      neg_neg, neg_neg, neg_neg] at hact
    exact hact

/-- On an `m = 2` `α`-string `{γ₀, γ₀ + α, γ₀ + 2α}`, the middle root vector `E_* (γ₀ + α)`
commutes with `E_* α`, is fixed by `r.plus.u t`, `r.minus.u t`, and `Root.q r t`, AND
`E_* γ₀ + E_* (γ₀ + 2α)` is fixed by `Root.q r t`, AND `[E_* γ₀, E_* α] = E_* (γ₀ + α)`! -/
theorem string_m2_properties (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α γ₀ : F.P} (hα : α ∈ posNegatedRoots d) (hγ₀ : γ₀ ∈ negatedRoots d)
    (hne : γ₀ ≠ α) (hneg : γ₀ ≠ -α) (hbot : γ₀ - α ∉ d.signedRoots)
    (hm2 : Lattice.pair γ₀ (d.coroot α) = -2) :
    let r := fr.root α hα
    let δ := γ₀ + α
    let β := γ₀ + (2 : ℤ) • α
    G.model.ad (fr.E γ₀) (fr.E α) = fr.E δ ∧
    G.model.ad (fr.E α) (fr.E δ) = 0 ∧
    (∀ t : K, localAd (r.plus.u t) (fr.E δ) = fr.E δ) ∧
    (∀ t : K, localAd (r.minus.u t) (fr.E δ) = fr.E δ) ∧
    (∀ t : K, localAd (Root.q r t) (fr.E δ) = fr.E δ) ∧
    (∀ t : K, localAd (Root.q r t) (fr.E γ₀ + fr.E β) = fr.E γ₀ + fr.E β) ∧
    (∀ t : K, localAd (r.plus.u t) (fr.E γ₀) = fr.E γ₀ + t • fr.E δ + t ^ 2 • fr.E β) := by
  intro r δ β
  have hαr : α ∈ d.roots := (mem_posNegatedRoots.mp hα).1
  have hαw : d.w₀ α = -α := (mem_posNegatedRoots.mp hα).2
  have hαR : α ∈ negatedRoots d := posNegatedRoots_subset_negatedRoots hα
  have hαs : α ∈ d.signedRoots := (d.mem_signedRoots α).mpr (Or.inl hαr)
  have hγ₀s : γ₀ ∈ d.signedRoots := ((mem_negatedRoots d).mp hγ₀).1
  have hγ₀w : d.w₀ γ₀ = -γ₀ := ((mem_negatedRoots d).mp hγ₀).2
  have hst := alpha_string_structure p hs hnod hαs hγ₀s hne hneg hbot
  rw [signedCoroot_eq_pos hαr, hm2] at hst
  have hδs : δ ∈ d.signedRoots := by simpa [δ] using hst.2.1 1 (by omega)
  have hβs : β ∈ d.signedRoots := by simpa [β] using hst.2.1 2 (by omega)
  have hδR : δ ∈ negatedRoots d := (mem_negatedRoots d).mpr
    ⟨hδs, by simp only [δ, map_add, hγ₀w, hαw, neg_add]⟩
  have hβR : β ∈ negatedRoots d := (mem_negatedRoots d).mpr
    ⟨hβs, by simp only [β, map_add, map_smul, hγ₀w, hαw, smul_neg]; abel⟩
  -- Compute metrics in terms of `S := d.metric α α`
  set S := d.metric α α
  have hSpos : 0 < S := d.metric_pos ((d.positive α).mp hαr).1
  have hmet_γα : d.metric γ₀ α = -S := by
    have h1 := d.metric_pair hαr γ₀
    rw [hm2] at h1; omega
  have hpair_αγ : Lattice.pair α (signedCoroot d γ₀) = -1 := by
    have hbd := pair_prod_le_three hs.support hnod hαs hγ₀s hne hneg
    rw [signedCoroot_eq_pos hαr, hm2] at hbd
    have h2 := signedCoroot_metric_pair d hγ₀s α
    rw [d.metric_symm α γ₀, hmet_γα] at h2
    have hγ₀pos := signedCoroot_metric_pos d hγ₀s
    nlinarith
  have hmet_γ₀ : d.metric γ₀ γ₀ = 2 * S := by
    have h2 := signedCoroot_metric_pair d hγ₀s α
    rw [d.metric_symm α γ₀, hmet_γα, hpair_αγ] at h2; omega
  have hmet_β : d.metric β β = 2 * S := by
    have href : d.rootReflection α γ₀ = β := by
      rw [d.reflection_apply, hm2, neg_smul, sub_neg_eq_add]
    rw [← href, d.metric_invariant hαr, hmet_γ₀]
  have hmet_δ : d.metric δ δ = S := by
    simp only [δ, metric_add_left, metric_add_right, d.metric_symm α γ₀, hmet_γ₀, hmet_γα]; omega
  have hmet_δβ : d.metric δ β = S := by
    simp only [δ, β, metric_add_left, metric_add_right, metric_smul_right,
      d.metric_symm α γ₀, hmet_γ₀, hmet_γα]; omega
  have hmet_βδ_sum : d.metric (β + δ) (β + δ) = 5 * S := by
    have h1 := metric_add_left (d := d) β δ (β + δ)
    have h2 := metric_add_right (d := d) β β δ
    have h3 := metric_add_right (d := d) δ β δ
    rw [h2, h3, d.metric_symm β δ, hmet_β, hmet_δ, hmet_δβ] at h1
    omega
  -- 1. `[E_* γ₀, E_* α] = E_* δ` by swapping roles and using `ad_E_m1` on `(α, γ₀)`!
  have hbot_swap : α - γ₀ ∉ d.signedRoots := fun h => by
    have h' := neg_mem_signedRoots h
    rw [neg_sub] at h'; exact hbot h'
  have had_γ₀α : G.model.ad (fr.E γ₀) (fr.E α) = fr.E δ := by
    rw [ad_comm, ad_E_m1 fr hs hnod hrank hγ₀ hαR hbot_swap hpair_αγ, add_comm]
  -- 2. `[E_* α, E_* δ] = 0` via Jacobi on `(E_* δ, E_* (-δ), E_* β)`
  have hβδ_not : β + δ ∉ d.signedRoots := by
    intro hmem
    have hmet_p : d.metric β (β + δ) = 3 * S := by
      rw [metric_add_right, d.metric_symm β δ, hmet_β, hmet_δβ]; omega
    have hpair1 := signedCoroot_metric_pair d hmem β
    rw [hmet_βδ_sum, hmet_p] at hpair1
    have hdiv : 5 * Lattice.pair β (signedCoroot d (β + δ)) = 6 := by nlinarith
    omega
  have hpair_negδ_β : Lattice.pair (-δ) (signedCoroot d β) = -1 := by
    have h1 := signedCoroot_metric_pair d hβs (-δ)
    rw [d.metric_neg, hmet_β, hmet_δβ] at h1; nlinarith
  have hbot_negδ_β : (-δ) - β ∉ d.signedRoots := fun h => by
    have h' := neg_mem_signedRoots h
    rw [sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_comm] at h'
    exact hβδ_not h'
  have had_negδ_β : G.model.ad (fr.E (-δ)) (fr.E β) = fr.E α := by
    have h := ad_E_m1 fr hs hnod hrank hβR (neg_mem_negatedRoots hδR) hbot_negδ_β hpair_negδ_β
    have heq : -δ + β = α := by
      simp only [δ, β, two_smul]; abel
    rwa [heq] at h
  have hpair_β_δ : Lattice.pair β (signedCoroot d δ) = 2 := by
    have h1 := signedCoroot_metric_pair d hδs β
    rw [d.metric_symm β δ, hmet_δ, hmet_δβ] at h1; nlinarith
  have had_hδ_β : G.model.ad (G.model.ad (fr.E δ) (fr.E (-δ))) (fr.E β) = 0 := by
    rcases (d.mem_signedRoots δ).mp hδs with hδp | hδn
    · have hδpos : δ ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hδp, ((mem_negatedRoots d).mp hδR).2⟩
      rw [fr.E_pos hδpos, fr.E_neg_pos hs.support hδpos, ad_comm (fr.root δ hδpos).plus.vector,
        (fr.root δ hδpos).coroot_bracket hδp, (fr.root δ hδpos).coroot_action (fr.E_weight hβR)]
      rw [signedCoroot_eq_pos hδp] at hpair_β_δ
      rw [hpair_β_δ, Int.cast_ofNat, CharTwo.two_eq_zero, zero_smul]
    · have hδneg : -δ ∈ posNegatedRoots d :=
        mem_posNegatedRoots.mpr ⟨hδn, by rw [map_neg, ((mem_negatedRoots d).mp hδR).2, neg_neg]⟩
      rw [fr.E_neg hs.support hδneg, fr.E_pos hδneg, (fr.root (-δ) hδneg).coroot_bracket hδn,
        (fr.root (-δ) hδneg).coroot_action (fr.E_weight hβR)]
      rw [signedCoroot_eq_neg hs.support hδn, pair_neg_right] at hpair_β_δ
      have hp : Lattice.pair β (d.coroot (-δ)) = -2 := by omega
      rw [hp, Int.cast_neg, Int.cast_ofNat, CharTwo.two_eq_zero, neg_zero, zero_smul]
  have had_β_δ : G.model.ad (fr.E β) (fr.E δ) = 0 := by
    by_contra hne0
    have hwt := ad_weight (fr.E_weight hβR) (fr.E_weight hδR)
    have hne_wt : β + δ ≠ 0 := by
      intro h0
      have hmet0 : d.metric (β + δ) (β + δ) = 0 := by rw [h0, metric_zero_left]
      omega
    exact hβδ_not ((d.mem_signedRoots _).mpr (hs.support _ hne_wt _ hne0 hwt))
  have had_αδ : G.model.ad (fr.E α) (fr.E δ) = 0 := by
    have hjac := ad_jacobi (fr.E δ) (fr.E (-δ)) (fr.E β)
    rw [had_hδ_β, zero_add, had_negδ_β, had_β_δ, ad_comm 0, map_zero, add_zero] at hjac
    exact hjac
  -- 3. `r.plus.u t`, `r.minus.u t`, and `Root.q r t` fix `fr.E δ`
  have hplus_fix_δ : ∀ t : K, localAd (r.plus.u t) (fr.E δ) = fr.E δ := by
    intro t
    apply r.plus.fixed_of_terms
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      rw [Parameter.term_one, ← fr.E_pos hα, ad_comm, had_αδ]
    · have hwt := r.plus.term_weight (fr.E_weight hδR) n
      have heq : δ + (n : ℤ) • α = γ₀ + ((n + 1 : ℕ) : ℤ) • α := by
        simp only [δ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      rw [heq] at hwt
      by_contra hne0
      have h := hst.2.2.1 (n + 1) (by omega)
      exact h.1 ((d.mem_signedRoots _).mpr (hs.support _ h.2 _ hne0 hwt))
  have href_δ : d.rootReflection α δ = δ := by
    have hp : Lattice.pair δ (d.coroot α) = 0 := by
      simp only [δ, add_pair, hm2, (d.reflection α hαr).1]; omega
    rw [d.reflection_apply, hp, zero_smul, sub_zero]
  have hn_fix_δ : localAd r.n (fr.E δ) = fr.E δ := by
    rw [fr.localAd_rootN_E hs hnod hrank hα hδR, href_δ]
  have hminus_fix_δ : ∀ t : K, localAd (r.minus.u t) (fr.E δ) = fr.E δ := by
    intro t
    rw [← Root.n_conj_plus r hαr t, localAd_mul, localAd_mul, hn_fix_δ, hplus_fix_δ t, hn_fix_δ]
  have hq_fix_δ : ∀ t : K, localAd (Root.q r t) (fr.E δ) = fr.E δ := by
    intro t
    rw [Root.q, localAd_mul, localAd_mul, hplus_fix_δ, hminus_fix_δ, hplus_fix_δ]
  -- 4. Full expansion of `r.plus.u t` on `fr.E γ₀` and `Root.q r t`-invariance of `E_* γ₀ + E_* β`
  have hdp := string_bottom_divided_powers fr hs hnod hrank hα hγ₀ hne hneg hbot
  have hm_nat : (-Lattice.pair γ₀ (d.coroot α)).toNat = 2 := by rw [hm2]; decide
  have hexp : ∀ t : K, localAd (r.plus.u t) (fr.E γ₀) =
      fr.E γ₀ + t • fr.E δ + t ^ 2 • fr.E β := by
    intro t
    have h := hdp.2.2.2.1 t
    rw [hm_nat] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have htop := hdp.2.2.2.2.2.2
    rw [hm_nat, Nat.cast_ofNat] at htop
    rw [pow_zero, one_smul, r.plus.term_zero, pow_one, r.plus.term_one, ← fr.E_pos hα, had_γ₀α,
      htop]
  have hq_fix_pair : ∀ t : K, localAd (Root.q r t) (fr.E γ₀ + fr.E β) = fr.E γ₀ + fr.E β := by
    intro t
    have hw := hdp.2.2.2.2.1 t
    rw [hexp 1, one_smul, one_pow, one_smul] at hw
    have hsplit : fr.E γ₀ + fr.E β = (fr.E γ₀ + fr.E δ + fr.E β) + fr.E δ := by
      have h1 : (fr.E γ₀ + fr.E δ + fr.E β) + fr.E δ = (fr.E γ₀ + fr.E β) + (fr.E δ + fr.E δ) := by
        abel
      rw [h1, lie_add_self, add_zero]
    rw [hsplit, map_add, hw, hq_fix_δ t]
  exact ⟨had_γ₀α, had_αδ, hplus_fix_δ, hminus_fix_δ, hq_fix_δ, hq_fix_pair, hexp⟩

/-- On an `m = 3` `α`-string `{γ₀, γ₀ + α, γ₀ + 2α, γ₀ + 3α}`, ALL terms have coefficient `1`,
and `(s + t)^j` expansion computes `r.plus.u t` on EVERY root in the string! -/
theorem string_m3_properties (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α γ₀ : F.P} (hα : α ∈ posNegatedRoots d) (hγ₀ : γ₀ ∈ negatedRoots d)
    (hne : γ₀ ≠ α) (hneg : γ₀ ≠ -α) (hbot : γ₀ - α ∉ d.signedRoots)
    (hm3 : Lattice.pair γ₀ (d.coroot α) = -3) :
    let r := fr.root α hα
    let e0 := fr.E γ₀
    let e1 := fr.E (γ₀ + α)
    let e2 := fr.E (γ₀ + (2 : ℤ) • α)
    let e3 := fr.E (γ₀ + (3 : ℤ) • α)
    (∀ t : K, localAd (r.plus.u t) e0 = e0 + t • e1 + t ^ 2 • e2 + t ^ 3 • e3) ∧
    (∀ t : K, localAd (r.plus.u t) e1 = e1 + t ^ 2 • e3) ∧
    (∀ t : K, localAd (r.plus.u t) e2 = e2 + t • e3) ∧
    (∀ t : K, localAd (r.plus.u t) e3 = e3) ∧
    (∀ t : K, localAd (Root.q r t) (e0 + e1 + e2 + e3) = e0 + e1 + e2 + e3) ∧
    d.metric γ₀ γ₀ = 3 * d.metric α α := by
  intro r e0 e1 e2 e3
  have hαr : α ∈ d.roots := (mem_posNegatedRoots.mp hα).1
  have hαw : d.w₀ α = -α := (mem_posNegatedRoots.mp hα).2
  have hαR : α ∈ negatedRoots d := posNegatedRoots_subset_negatedRoots hα
  have hαs : α ∈ d.signedRoots := (d.mem_signedRoots α).mpr (Or.inl hαr)
  have hγ₀s : γ₀ ∈ d.signedRoots := ((mem_negatedRoots d).mp hγ₀).1
  have hγ₀w : d.w₀ γ₀ = -γ₀ := ((mem_negatedRoots d).mp hγ₀).2
  have hst := alpha_string_structure p hs hnod hαs hγ₀s hne hneg hbot
  rw [signedCoroot_eq_pos hαr, hm3] at hst
  have h1R : γ₀ + α ∈ negatedRoots d := (mem_negatedRoots d).mpr
    ⟨by simpa using hst.2.1 1 (by omega), by rw [map_add, hγ₀w, hαw, neg_add]⟩
  have h2R : γ₀ + (2 : ℤ) • α ∈ negatedRoots d := (mem_negatedRoots d).mpr
    ⟨by simpa using hst.2.1 2 (by omega), by rw [map_add, map_smul, hγ₀w, hαw, smul_neg]; abel⟩
  have h3R : γ₀ + (3 : ℤ) • α ∈ negatedRoots d := (mem_negatedRoots d).mpr
    ⟨by simpa using hst.2.1 3 (by omega), by rw [map_add, map_smul, hγ₀w, hαw, smul_neg]; abel⟩
  have hpair_αγ : Lattice.pair α (signedCoroot d γ₀) = -1 := by
    have hbd := pair_prod_le_three hs.support hnod hαs hγ₀s hne hneg
    rw [signedCoroot_eq_pos hαr, hm3] at hbd
    have h1 := d.metric_pair hαr γ₀
    rw [hm3] at h1
    have h2 := signedCoroot_metric_pair d hγ₀s α
    rw [d.metric_symm α γ₀] at h2
    have hαpos := d.metric_pos ((d.positive α).mp hαr).1
    have hγ₀pos := signedCoroot_metric_pos d hγ₀s
    nlinarith
  have hmet3 : d.metric γ₀ γ₀ = 3 * d.metric α α := by
    have h1 := d.metric_pair hαr γ₀
    rw [hm3] at h1
    have h2 := signedCoroot_metric_pair d hγ₀s α
    rw [d.metric_symm α γ₀, hpair_αγ] at h2; omega
  have hbot_swap : α - γ₀ ∉ d.signedRoots := fun h => by
    have h' := neg_mem_signedRoots h; rw [neg_sub] at h'; exact hbot h'
  have had_γ₀α : G.model.ad e0 (fr.E α) = e1 := by
    rw [ad_comm, ad_E_m1 fr hs hnod hrank hγ₀ hαR hbot_swap hpair_αγ, add_comm]
  have hdp := string_bottom_divided_powers fr hs hnod hrank hα hγ₀ hne hneg hbot
  have hm_nat : (-Lattice.pair γ₀ (d.coroot α)).toNat = 3 := by rw [hm3]; decide
  have ht1 : r.plus.term e0 1 = e1 := by
    rw [r.plus.term_one, ← fr.E_pos hα, had_γ₀α]
  have ht2 : r.plus.term e0 2 = e2 := by
    have hsw := hdp.2.2.2.2.2.1 1 (by omega)
    rw [hm_nat, ht1] at hsw
    have href : d.rootReflection α (γ₀ + α) = γ₀ + (2 : ℤ) • α := by
      rw [d.reflection_apply, add_pair, hm3, (d.reflection α hαr).1]
      have : γ₀ + α - (-3 + 2 : ℤ) • α = γ₀ + (2 : ℤ) • α := by
        rw [show (-3 + 2 : ℤ) = -1 by decide, neg_one_smul, sub_neg_eq_add, add_assoc, two_smul]
      exact this
    rw [← hsw, fr.localAd_rootN_E hs hnod hrank hα h1R, href]
  have ht3 : r.plus.term e0 3 = e3 := by
    have h := hdp.2.2.2.2.2.2
    rw [hm_nat, Nat.cast_ofNat] at h
    exact h
  have hexp0 : ∀ t : K, localAd (r.plus.u t) e0 = e0 + t • e1 + t ^ 2 • e2 + t ^ 3 • e3 := by
    intro t
    have h := hdp.2.2.2.1 t
    rw [hm_nat, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, one_smul, r.plus.term_zero, pow_one, ht1, ht2, ht3] at h
    exact h
  have hexp3 : ∀ t : K, localAd (r.plus.u t) e3 = e3 := by
    intro t
    apply r.plus.fixed_of_terms
    intro n hn
    have hwt := r.plus.term_weight (fr.E_weight h3R) n
    have heq : γ₀ + (3 : ℤ) • α + (n : ℤ) • α = γ₀ + ((n + 3 : ℕ) : ℤ) • α := by
      rw [add_assoc, ← add_smul, Nat.cast_add, Nat.cast_ofNat, add_comm (3 : ℤ)]
    rw [heq] at hwt
    by_contra hne0
    have h := hst.2.2.1 (n + 3) (by omega)
    exact h.1 ((d.mem_signedRoots _).mpr (hs.support _ h.2 _ hne0 hwt))
  -- Use `localAd (r.plus.u (s + t)) e0 = localAd (r.plus.u s) (localAd (r.plus.u t) e0)` to read off `e1` and `e2`!
  have hadd_id : ∀ s t : K,
      (s + t) • e1 + (s + t) ^ 2 • e2 + (s + t) ^ 3 • e3 =
        (s • e1 + s ^ 2 • e2 + s ^ 3 • e3) +
        t • localAd (r.plus.u s) e1 + t ^ 2 • localAd (r.plus.u s) e2 + t ^ 3 • e3 := by
    intro s t
    have h := congrArg (fun g => localAd g e0) (r.plus.add s t)
    rw [localAd_mul, hexp0 (s + t), hexp0 t, map_add, map_add, map_add, map_smul, map_smul,
      map_smul, hexp0 s, hexp3 s] at h
    -- Cancel `e0` on both sides
    have h' := congrArg (· + e0) h
    have hL : (e0 + (s + t) • e1 + (s + t) ^ 2 • e2 + (s + t) ^ 3 • e3) + e0 =
        (s + t) • e1 + (s + t) ^ 2 • e2 + (s + t) ^ 3 • e3 := by
      have : (e0 + (s + t) • e1 + (s + t) ^ 2 • e2 + (s + t) ^ 3 • e3) + e0 =
          (e0 + e0) + ((s + t) • e1 + (s + t) ^ 2 • e2 + (s + t) ^ 3 • e3) := by abel
      rw [this, lie_add_self, zero_add]
    have hR : (e0 + s • e1 + s ^ 2 • e2 + s ^ 3 • e3 + t • localAd (r.plus.u s) e1 +
        t ^ 2 • localAd (r.plus.u s) e2 + t ^ 3 • e3) + e0 =
        (s • e1 + s ^ 2 • e2 + s ^ 3 • e3) +
        t • localAd (r.plus.u s) e1 + t ^ 2 • localAd (r.plus.u s) e2 + t ^ 3 • e3 := by
      have : (e0 + s • e1 + s ^ 2 • e2 + s ^ 3 • e3 + t • localAd (r.plus.u s) e1 +
          t ^ 2 • localAd (r.plus.u s) e2 + t ^ 3 • e3) + e0 =
          (e0 + e0) + ((s • e1 + s ^ 2 • e2 + s ^ 3 • e3) +
            t • localAd (r.plus.u s) e1 + t ^ 2 • localAd (r.plus.u s) e2 + t ^ 3 • e3) := by abel
      rw [this, lie_add_self, zero_add]
    rw [hL, hR] at h'
    exact h'
  -- Expand `(s + t)^2 = s^2 + t^2` and `(s + t)^3 = s^3 + s^2 t + s t^2 + t^3` in char 2!
  have hchar2_ident : ∀ s t : K,
      t • (localAd (r.plus.u s) e1 + (e1 + s ^ 2 • e3)) +
      t ^ 2 • (localAd (r.plus.u s) e2 + (e2 + s • e3)) = 0 := by
    intro s t
    have h := hadd_id s t
    have hsq : (s + t) ^ 2 = s ^ 2 + t ^ 2 := by
      calc (s + t) ^ 2 = s ^ 2 + (1 + 1 : K) * (s * t) + t ^ 2 := by ring
        _ = s ^ 2 + t ^ 2 := by rw [CharTwo.add_self_eq_zero, zero_mul, add_zero]
    have hcube : (s + t) ^ 3 = s ^ 3 + s ^ 2 * t + s * t ^ 2 + t ^ 3 := by
      calc (s + t) ^ 3 = (s + t) ^ 2 * (s + t) := by ring
        _ = (s ^ 2 + t ^ 2) * (s + t) := by rw [hsq]
        _ = s ^ 3 + s ^ 2 * t + s * t ^ 2 + t ^ 3 := by ring
    rw [hsq, hcube, add_smul, add_smul, add_smul, add_smul, add_smul] at h
    have h' := congrArg (· + (s • e1 + s ^ 2 • e2 + s ^ 3 • e3 +
      t • e1 + (s ^ 2 * t) • e3 + t ^ 2 • e2 + (s * t ^ 2) • e3 + t ^ 3 • e3)) h
    have hL : (s • e1 + t • e1 + (s ^ 2 • e2 + t ^ 2 • e2) +
        (s ^ 3 • e3 + (s ^ 2 * t) • e3 + (s * t ^ 2) • e3 + t ^ 3 • e3)) +
        (s • e1 + s ^ 2 • e2 + s ^ 3 • e3 + t • e1 + (s ^ 2 * t) • e3 + t ^ 2 • e2 +
          (s * t ^ 2) • e3 + t ^ 3 • e3) = 0 := by
      set u := s • e1 + s ^ 2 • e2 + s ^ 3 • e3 + t • e1 + (s ^ 2 * t) • e3 + t ^ 2 • e2 +
        (s * t ^ 2) • e3 + t ^ 3 • e3
      have heq : (s • e1 + t • e1 + (s ^ 2 • e2 + t ^ 2 • e2) +
          (s ^ 3 • e3 + (s ^ 2 * t) • e3 + (s * t ^ 2) • e3 + t ^ 3 • e3)) = u := by
        dsimp only [u]; abel
      rw [heq, lie_add_self]
    have hR : ((s • e1 + s ^ 2 • e2 + s ^ 3 • e3) + t • localAd (r.plus.u s) e1 +
        t ^ 2 • localAd (r.plus.u s) e2 + t ^ 3 • e3) +
        (s • e1 + s ^ 2 • e2 + s ^ 3 • e3 + t • e1 + (s ^ 2 * t) • e3 + t ^ 2 • e2 +
          (s * t ^ 2) • e3 + t ^ 3 • e3) =
        t • (localAd (r.plus.u s) e1 + (e1 + s ^ 2 • e3)) +
        t ^ 2 • (localAd (r.plus.u s) e2 + (e2 + s • e3)) := by
      have hsm1 : (s ^ 2 * t) • e3 = t • (s ^ 2 • e3) := by rw [mul_comm, mul_smul]
      have hsm2 : (s * t ^ 2) • e3 = t ^ 2 • (s • e3) := by rw [mul_comm, mul_smul]
      rw [hsm1, hsm2, smul_add, smul_add, smul_add, smul_add]
      set a := s • e1 + s ^ 2 • e2 + s ^ 3 • e3
      set b := t ^ 3 • e3
      have hrew : (a + t • localAd (r.plus.u s) e1 + t ^ 2 • localAd (r.plus.u s) e2 + b) +
          (a + t • e1 + t • (s ^ 2 • e3) + t ^ 2 • e2 + t ^ 2 • (s • e3) + b) =
          (a + a) + (b + b) +
          (t • localAd (r.plus.u s) e1 + (t • e1 + t • (s ^ 2 • e3)) +
            (t ^ 2 • localAd (r.plus.u s) e2 + (t ^ 2 • e2 + t ^ 2 • (s • e3)))) := by abel
      rw [hrew, lie_add_self, lie_add_self, zero_add, zero_add]
    rw [hL, hR] at h'
    exact h'.symm
  -- Evaluate `hchar2_ident s t` at `t = 1` and at a primitive cube root `ω` (`ω ≠ 1, ω ≠ 0`)!
  obtain ⟨ω, hω_rel, _, _⟩ := exists_cube_root_primitive (K := K)
  have hω_ne1 : (ω : K) ≠ 1 := fun h1 => by
    rw [h1, one_pow, CharTwo.add_self_eq_zero, zero_add] at hω_rel; exact one_ne_zero hω_rel
  have hexp12 : ∀ s : K,
      localAd (r.plus.u s) e1 = e1 + s ^ 2 • e3 ∧ localAd (r.plus.u s) e2 = e2 + s • e3 := by
    intro s
    set A := localAd (r.plus.u s) e1 + (e1 + s ^ 2 • e3)
    set B := localAd (r.plus.u s) e2 + (e2 + s • e3)
    have h1 : A + B = 0 := by simpa only [A, B, one_pow, one_smul] using hchar2_ident s 1
    have hω := hchar2_ident s (ω : K)
    change (ω : K) • A + (ω : K) ^ 2 • B = 0 at hω
    have hB_eq : B = A := by
      have := congrArg (· + B) h1
      rw [zero_add, add_assoc, lie_add_self, add_zero] at this
      exact this.symm
    rw [hB_eq, ← add_smul] at hω
    have hω_sum : (ω : K) + (ω : K) ^ 2 = 1 := by
      have := congrArg (· + 1) hω_rel
      rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero, add_comm] at this
      exact this
    rw [hω_sum, one_smul] at hω
    have hA0 : A = 0 := hω
    have hB0 : B = 0 := hB_eq.trans hA0
    constructor
    · have := congrArg (· + (e1 + s ^ 2 • e3)) hA0
      rwa [zero_add, add_assoc, lie_add_self, add_zero] at this
    · have := congrArg (· + (e2 + s • e3)) hB0
      rwa [zero_add, add_assoc, lie_add_self, add_zero] at this
  have hq_fix : ∀ t : K, localAd (Root.q r t) (e0 + e1 + e2 + e3) = e0 + e1 + e2 + e3 := by
    intro t
    have h := hdp.2.2.2.2.1 t
    rwa [hexp0 1, one_smul, one_pow, one_smul, one_pow, one_smul] at h
  exact ⟨hexp0, fun s => (hexp12 s).1, fun s => (hexp12 s).2, hexp3, hq_fix, hmet3⟩

/-! ### Classification-free `R_*` and `S_*` (`eq:fixed-vector`) and `Root.q`-invariance -/

/-- Two roots in `R = negatedRoots d` lie in the same irreducible component of `R` if they are
connected by a chain of non-orthogonal pairs in `R`. -/
def SameComponent (d : F.Data) (γ δ : F.P) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ negatedRoots d ∧ y ∈ negatedRoots d ∧ d.metric x y ≠ 0) γ δ

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SameComponent.refl (γ : F.P) : SameComponent d γ γ := Relation.ReflTransGen.refl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SameComponent.symm {γ δ : F.P} (h : SameComponent d γ δ) : SameComponent d δ γ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, by rw [d.metric_symm]; exact hstep.2.2⟩ ih

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SameComponent.trans {x y z : F.P} (h1 : SameComponent d x y) (h2 : SameComponent d y z) :
    SameComponent d x z := Relation.ReflTransGen.trans h1 h2

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SameComponent.step {x y : F.P} (hx : x ∈ negatedRoots d) (hy : y ∈ negatedRoots d)
    (hmet : d.metric x y ≠ 0) : SameComponent d x y :=
  Relation.ReflTransGen.single ⟨hx, hy, hmet⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem sameComponent_neg {γ : F.P} (hγ : γ ∈ negatedRoots d) : SameComponent d γ (-γ) :=
  SameComponent.step hγ (neg_mem_negatedRoots hγ) (by
    rw [metric_neg_right]
    exact neg_ne_zero.mpr (signedCoroot_metric_pos d ((mem_negatedRoots d).mp hγ).1).ne')

/-- `γ ∈ R` is long in its irreducible component of `R`. -/
def IsLongInR (d : F.Data) (γ : F.P) : Prop :=
  ∀ δ ∈ negatedRoots d, SameComponent d γ δ → d.metric δ δ ≤ d.metric γ γ

/-- The component of `γ` in `R` contains a short cascade root. -/
def ComponentHasShortCascade (d : F.Data) (γ : F.P) : Prop :=
  ∃ β ∈ d.cascade, SameComponent d γ β ∧ ¬ IsLongInR d β

/-- The root subset `R_* ⊆ R` appearing in `eq:fixed-vector`: all long roots in `R` together with
every root in a component of `R` that contains a short cascade root. -/
def RStar (d : F.Data) : Finset F.P := by
  classical
  exact (negatedRoots d).filter (fun γ => IsLongInR d γ ∨ ComponentHasShortCascade d γ)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem mem_RStar {γ : F.P} :
    γ ∈ RStar d ↔ γ ∈ negatedRoots d ∧ (IsLongInR d γ ∨ ComponentHasShortCascade d γ) := by
  classical
  exact Finset.mem_filter

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem neg_mem_RStar {γ : F.P} (hγ : γ ∈ RStar d) : -γ ∈ RStar d := by
  obtain ⟨hγR, hor⟩ := mem_RStar.mp hγ
  have hsc := sameComponent_neg hγR
  refine mem_RStar.mpr ⟨neg_mem_negatedRoots hγR, ?_⟩
  rcases hor with hlong | ⟨β, hβK, hβsc, hβshort⟩
  · left
    intro δ hδR hδsc
    have hmet : d.metric (-γ) (-γ) = d.metric γ γ := by rw [d.metric_neg, metric_neg_right, neg_neg]
    rw [hmet]
    exact hlong δ hδR (hsc.trans hδsc)
  · right
    exact ⟨β, hβK, hsc.symm.trans hβsc, hβshort⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cascade_mem_RStar (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {β : F.P} (hβ : β ∈ d.cascade) : β ∈ RStar d := by
  have hβR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβ)
  refine mem_RStar.mpr ⟨hβR, ?_⟩
  by_cases hlong : IsLongInR d β
  · exact Or.inl hlong
  · exact Or.inr ⟨β, hβ, SameComponent.refl β, hlong⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem neg_cascade_mem_RStar (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {β : F.P} (hβ : β ∈ d.cascade) : -β ∈ RStar d :=
  neg_mem_RStar (cascade_mem_RStar hex hw hβ)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem weightNeg4_mem_RStar (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {α : F.P} (hα : α ∈ weightNeg4 d) : α ∈ RStar d := by
  have hαR : α ∈ negatedRoots d := (Finset.mem_filter.mp hα).1
  have hαs := ((mem_negatedRoots d).mp hαR).1
  refine mem_RStar.mpr ⟨hαR, ?_⟩
  by_cases hlong : IsLongInR d α
  · exact Or.inl hlong
  · right
    have hdeg : d.degree α = -4 := (Finset.mem_filter.mp hα).2
    have hexβ : ∃ β ∈ d.cascade, Lattice.pair α (d.coroot β) ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : d.degree α = 0 := by
        rw [d.degree_sum]
        exact Finset.sum_eq_zero hall
      omega
    obtain ⟨β, hβK, hne⟩ := hexβ
    have hβr := d.recursion.subset hβK
    have hβR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβK)
    have hpair_nonpos := weightNeg4_pair_nonpos d hex hα
    have hβα : Lattice.pair β (signedCoroot d α) = -1 := hpair_nonpos.2 β hβK hne
    have hαβ_le : Lattice.pair α (d.coroot β) ≤ -1 := by
      have := hpair_nonpos.1 β hβK; omega
    have h1 := d.metric_pair hβr α
    have h2 := signedCoroot_metric_pair d hαs β
    rw [d.metric_symm β α, hβα] at h2
    have hβpos : 0 < d.metric β β := d.metric_pos ((d.positive β).mp hβr).1
    have hαpos : 0 < d.metric α α := signedCoroot_metric_pos d hαs
    have hmet_ne : d.metric α β ≠ 0 := by nlinarith
    have hmet_le : d.metric β β ≤ d.metric α α := by nlinarith
    have hsc : SameComponent d α β := SameComponent.step hαR hβR hmet_ne
    refine ⟨β, hβK, hsc, fun hβlong => hlong fun δ hδR hδsc => ?_⟩
    exact (hβlong δ hδR (hsc.symm.trans hδsc)).trans hmet_le

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- If `d.metric γ₀ γ₀ = 3 * d.metric α α` (`m = 3` string in `R`), then `ComponentHasShortCascade d γ₀`
holds automatically because `3 ∤ 4 = ∑_{β ∈ K} ⟨α, β^∨⟩ ⟨β, α^∨⟩`! -/
theorem m3_componentHasShortCascade (hs : d.RootSupport) (hnod : d.NoDouble)
    (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {α γ₀ : F.P} (hα : α ∈ negatedRoots d) (hγ₀ : γ₀ ∈ negatedRoots d)
    (hmet3 : d.metric γ₀ γ₀ = 3 * d.metric α α) (hmet_ne : d.metric γ₀ α ≠ 0) :
    ComponentHasShortCascade d γ₀ := by
  have hsc_γα : SameComponent d γ₀ α := SameComponent.step hγ₀ hα hmet_ne
  have hαs := ((mem_negatedRoots d).mp hα).1
  have hαpos : 0 < d.metric α α := signedCoroot_metric_pos d hαs
  by_contra hno
  -- Every `β ∈ d.cascade` with `⟨α, β^∨⟩ ≠ 0` must be long in `α`'s component, forcing `3 ∣ term`!
  have hdvd : ∀ β ∈ d.cascade,
      3 ∣ (Lattice.pair α (d.coroot β) * Lattice.pair β (signedCoroot d α)) := by
    intro β hβK
    set m := Lattice.pair α (d.coroot β)
    set n := Lattice.pair β (signedCoroot d α)
    by_cases hm : m = 0
    · rw [hm, zero_mul]; exact dvd_zero 3
    · have hβr := d.recursion.subset hβK
      have hβR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβK)
      have hβs : β ∈ d.signedRoots := (d.mem_signedRoots β).mpr (Or.inl hβr)
      have hβpos : 0 < d.metric β β := d.metric_pos ((d.positive β).mp hβr).1
      have h1 : m * d.metric β β = 2 * d.metric α β := d.metric_pair hβr α
      have h2 : n * d.metric α α = 2 * d.metric β α := signedCoroot_metric_pair d hαs β
      rw [d.metric_symm β α] at h2
      have hmet_αβ : d.metric α β ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact hm ((mul_eq_zero.mp h1).resolve_right hβpos.ne')
      have hsc_γβ : SameComponent d γ₀ β := hsc_γα.trans (SameComponent.step hα hβR hmet_αβ)
      have hβlong : IsLongInR d β := by
        by_contra hshort
        exact hno ⟨β, hβK, hsc_γβ, hshort⟩
      have hβge : 3 * d.metric α α ≤ d.metric β β := by
        rw [← hmet3]
        exact hβlong γ₀ hγ₀ hsc_γβ.symm
      have hne1 : β ≠ α := fun h => by rw [h] at hβge; omega
      have hne2 : β ≠ -α := fun h => by
        rw [h, d.metric_neg, metric_neg_right, neg_neg] at hβge; omega
      have hbd := pair_prod_le_three hs hnod hαs hβs hne1 hne2
      rw [signedCoroot_eq_pos hβr] at hbd
      have hbd_le : m * n ≤ 3 := by
        have := hbd.2; rwa [mul_comm] at this
      have hrel : m * d.metric β β = n * d.metric α α := by linarith
      have hmn3 : m * n = 3 := by
        have hsq_rel : (m * m) * d.metric β β = (m * n) * d.metric α α := by
          calc (m * m) * d.metric β β = m * (m * d.metric β β) := by ring
            _ = m * (n * d.metric α α) := by rw [hrel]
            _ = (m * n) * d.metric α α := by ring
        have hm2 : 1 ≤ m * m := by
          have : 1 ≤ |m| := Int.one_le_abs hm
          have : |m| * |m| = m * m := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg m)]
          nlinarith
        have h3m2 : 3 * (m * m) ≤ m * n := by nlinarith
        omega
      rw [hmn3]
  have hsum_dvd : 3 ∣ ∑ β ∈ d.cascade,
      Lattice.pair α (d.coroot β) * Lattice.pair β (signedCoroot d α) :=
    Finset.dvd_sum hdvd
  rw [negatedRoots_norm_sum d hex hα] at hsum_dvd
  omega

/-- The toral sum `dη = ∑_{β ∈ K} h_β` in `eq:fixed-vector`. -/
def dEta (p : d.RootGroups) : G.lie :=
  ∑ i ∈ d.cascade.attach, (p.member i).corootTangent

omit [Algebra.FiniteType K A] in
theorem dEta_mem_torus (p : d.RootGroups) : dEta p ∈ subgroupLie F.T.τ.range :=
  Submodule.sum_mem _ fun i _ => (p.member i).coroot_mem

omit [Algebra.FiniteType K A] in
theorem dEta_weight_zero (p : d.RootGroups) : F.T.Weight 0 (dEta p) :=
  F.T.tangent_weight_zero (dEta_mem_torus p)

omit [Algebra.FiniteType K A] in
theorem dEta_dChar (p : d.RootGroups) (a : F.P) :
    F.T.dChar a (dEta p) = (d.degree a : K) := by
  rw [dEta, map_sum, d.degree_sum, Int.cast_sum, ← Finset.sum_attach d.cascade]
  exact Finset.sum_congr rfl fun i _ => (p.member i).coroot_pair a

/-- The `J_n`-fixed vector `S_* = dη + ∑_{γ ∈ R_*} E_* (γ)` (`eq:fixed-vector`). -/
def SStar (fr : NCompatFrame p) : G.lie :=
  dEta p + ∑ γ ∈ RStar d, fr.E γ

/-- `Root.q (fr.root α hα) t` fixes `dEta p` for every `α ∈ R⁺`. -/
theorem localAd_q_dEta (red : G.Reductive) (hnod : d.NoDouble) (hs : d.RootSupport)
    {α : F.P} (hα : α ∈ posNegatedRoots d) (t : K) :
    localAd (Root.q (fr.root α hα) t) (dEta p) = dEta p := by
  set r := fr.root α hα
  have hαr : α ∈ d.roots := (mem_posNegatedRoots.mp hα).1
  have hαR : α ∈ negatedRoots d := posNegatedRoots_subset_negatedRoots hα
  have hev : Even (d.degree α) := negatedRoots_degree_even d red hαR
  have hdeg0 : (d.degree α : K) = 0 := by
    obtain ⟨k, hk⟩ := hev
    rw [hk, Int.cast_add, CharTwo.add_self_eq_zero]
  have hplus_fix : ∀ s : K, localAd (r.plus.u s) (dEta p) = dEta p := by
    intro s
    apply r.plus.fixed_of_terms
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      rw [Parameter.term_one, F.T.tangent_ad (dEta_mem_torus p) r.plus.vector_weight,
        dEta_dChar p α, hdeg0, zero_smul]
    · have hwt := r.plus.term_weight (dEta_weight_zero p) n
      rw [zero_add] at hwt
      exact hs.multiple hnod hαr n (by omega) _ hwt
  have hminus_fix : ∀ s : K, localAd (r.minus.u s) (dEta p) = dEta p := by
    intro s
    apply r.minus.fixed_of_terms
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      rw [Parameter.term_one, F.T.tangent_ad (dEta_mem_torus p) r.minus.vector_weight,
        F.T.dChar_neg (dEta_mem_torus p), dEta_dChar p α, hdeg0, neg_zero, zero_smul]
    · have hwt := r.minus.term_weight (dEta_weight_zero p) n
      rw [zero_add] at hwt
      exact signed_multiple_zero hs hnod ((d.mem_signedRoots (-α)).mpr (Or.inr (by rwa [neg_neg])))
        n (by omega) hwt
  rw [Root.q, localAd_mul, localAd_mul, hplus_fix, hminus_fix, hplus_fix]

/-- `Root.q (fr.root α hα) t` fixes `E_* α + E_* (-α)` for every `α ∈ R⁺`. -/
theorem localAd_q_pair_alpha (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α : F.P} (hα : α ∈ posNegatedRoots d) (t : K) :
    localAd (Root.q (fr.root α hα) t) (fr.E α + fr.E (-α)) = fr.E α + fr.E (-α) := by
  set r := fr.root α hα
  have hαr : α ∈ d.roots := (mem_posNegatedRoots.mp hα).1
  have hαs : α ∈ d.signedRoots := (d.mem_signedRoots α).mpr (Or.inl hαr)
  have hnαs : -α ∈ d.signedRoots := neg_mem_signedRoots hαs
  have hαR : α ∈ negatedRoots d := posNegatedRoots_subset_negatedRoots hα
  have hEα : fr.E α = r.plus.vector := fr.E_pos hα
  have hEnα : fr.E (-α) = r.minus.vector := fr.E_neg_pos hs.support hα
  -- 1. `r.minus.u s` fixes `r.minus.vector`
  have hminus_fix : ∀ s : K, localAd (r.minus.u s) r.minus.vector = r.minus.vector := by
    intro s
    apply r.minus.fixed_of_terms
    intro n hn
    have hwt := r.minus.term_weight r.minus.vector_weight n
    have heq : -α + (n : ℤ) • (-α) = ((n + 1 : ℕ) : ℤ) • (-α) := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
    rw [heq] at hwt
    exact signed_multiple_zero hs.support hnod hnαs (n + 1) (by omega) hwt
  -- 2. `w := localAd (r.plus.u 1) r.minus.vector = r.minus.vector + r.corootTangent + r.plus.vector`
  have hplus_exp : ∀ s : K, localAd (r.plus.u s) r.minus.vector =
      r.minus.vector + s • r.corootTangent + s ^ 2 • r.plus.vector := by
    have hhi : ∀ n : ℕ, 2 < n → r.plus.term r.minus.vector n = 0 := by
      intro n hn
      have hwt := r.plus.term_weight r.minus.vector_weight n
      have heq : -α + (n : ℤ) • α = ((n - 1 : ℕ) : ℤ) • α := by
        have hsub : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
        rw [← hsub, sub_smul, one_smul, sub_eq_add_neg, add_comm]
      rw [heq] at hwt
      exact hs.support.multiple hnod hαr (n - 1) (by omega) _ hwt
    have hw_fix : localAd r.n (localAd (r.plus.u 1) r.minus.vector) =
        localAd (r.plus.u 1) r.minus.vector := by
      have hp2 : r.plus.u 1 * r.plus.u 1 = 1 := by
        rw [← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]
      rw [← localAd_mul, r.representative, mul_assoc, hp2, mul_one, localAd_mul, hminus_fix 1]
    have ht2 : r.plus.term r.minus.vector 2 = r.plus.vector := by
      have hproj := congrArg (d.weightProj α) hw_fix
      have hex1 := parameter_expansion_exact r.plus r.minus.vector 2 hhi 1
      rw [hex1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        pow_zero, one_smul, pow_one, one_pow, one_smul, one_smul, r.plus.term_zero, r.plus.term_one,
        r.coroot_bracket hαr] at hproj
      have hne0 : α ≠ 0 := ((d.positive α).mp hαr).1
      have hne_neg : α ≠ -α := fun h => hs.support.signed.asymmetric hαr (h ▸ hαr)
      have hn_minus : localAd r.n r.minus.vector = r.plus.vector := by
        rw [← hEnα, ← hEα, fr.localAd_rootN_E hs hnod hrank hα (neg_mem_negatedRoots hαR),
          map_neg, d.reflection_neg α hαr, neg_neg]
      have hn_h : F.T.Weight 0 (localAd r.n r.corootTangent) := by
        have h := r.implements.adjoint (F.T.tangent_weight_zero r.coroot_mem)
        rwa [map_zero] at h
      have hn_t2 : F.T.Weight (-α) (localAd r.n (r.plus.term r.minus.vector 2)) := by
        have h := r.implements.adjoint (r.plus.term_weight r.minus.vector_weight 2)
        have heq : -α + ((2 : ℕ) : ℤ) • α = α := by rw [Nat.cast_ofNat, two_smul]; abel
        rwa [heq, d.reflection_neg α hαr] at h
      have ht2_wt : F.T.Weight α (r.plus.term r.minus.vector 2) := by
        have h := r.plus.term_weight r.minus.vector_weight 2
        have heq : -α + ((2 : ℕ) : ℤ) • α = α := by rw [Nat.cast_ofNat, two_smul]; abel
        rwa [heq] at h
      rw [map_add, map_add, map_add, map_add, map_add, map_add,
        hn_minus, d.weightProj_same r.plus.vector_weight,
        d.weightProj_other hne0 hn_h,
        d.weightProj_other hne_neg hn_t2,
        d.weightProj_other hne_neg r.minus.vector_weight,
        d.weightProj_other hne0 (F.T.tangent_weight_zero r.coroot_mem),
        d.weightProj_same ht2_wt] at hproj
      simp only [add_zero, zero_add] at hproj
      exact hproj.symm
    intro s
    rw [parameter_expansion_exact r.plus r.minus.vector 2 hhi s,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, one_smul, pow_one, r.plus.term_zero, r.plus.term_one,
      r.coroot_bracket hαr, ht2]
  -- 3. `Root.q r t` fixes `w = localAd (r.plus.u 1) r.minus.vector` AND fixes `r.corootTangent`
  have hq_w : localAd (Root.q r t) (localAd (r.plus.u 1) r.minus.vector) =
      localAd (r.plus.u 1) r.minus.vector := by
    have hp2 : r.plus.u 1 * r.plus.u 1 = 1 := by
      rw [← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]
    rw [Root.q, ← localAd_mul, mul_assoc, hp2, mul_one, localAd_mul, hminus_fix t]
  have hplus_h : ∀ s : K, localAd (r.plus.u s) r.corootTangent = r.corootTangent := by
    intro s
    apply r.plus.fixed_of_terms
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      rw [Parameter.term_one, r.coroot_action r.plus.vector_weight, (d.reflection α hαr).1,
        Int.cast_ofNat, CharTwo.two_eq_zero, zero_smul]
    · have hwt := r.plus.term_weight (F.T.tangent_weight_zero r.coroot_mem) n
      rw [zero_add] at hwt
      exact hs.support.multiple hnod hαr n (by omega) _ hwt
  have hminus_h : ∀ s : K, localAd (r.minus.u s) r.corootTangent = r.corootTangent := by
    intro s
    apply r.minus.fixed_of_terms
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      rw [Parameter.term_one, r.coroot_self hαr]
    · have hwt := r.minus.term_weight (F.T.tangent_weight_zero r.coroot_mem) n
      rw [zero_add] at hwt
      exact signed_multiple_zero hs.support hnod hnαs n (by omega) hwt
  have hq_h : localAd (Root.q r t) r.corootTangent = r.corootTangent := by
    rw [Root.q, localAd_mul, localAd_mul, hplus_h, hminus_h, hplus_h]
  rw [hEα, hEnα]
  have hrew : r.plus.vector + r.minus.vector =
      localAd (r.plus.u 1) r.minus.vector + r.corootTangent := by
    rw [hplus_exp 1, one_smul, one_pow, one_smul]
    have h1 : r.minus.vector + r.corootTangent + r.plus.vector + r.corootTangent =
        (r.plus.vector + r.minus.vector) + (r.corootTangent + r.corootTangent) := by abel
    rw [h1, lie_add_self, add_zero]
  rw [hrew, map_add, hq_w, hq_h]

/-- For every `α ∈ R⁺` and every `t : K`, `Root.q (fr.root α hα) t` fixes `S_*`! -/
theorem localAd_q_SStar (red : G.Reductive) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {α : F.P} (hα : α ∈ posNegatedRoots d) (t : K) :
    localAd (Root.q (fr.root α hα) t) (SStar fr) = SStar fr := by
  classical
  rw [SStar, map_add, localAd_q_dEta fr red hnod hs.support hα t]
  set r := fr.root α hα
  have hαr : α ∈ d.roots := (mem_posNegatedRoots.mp hα).1
  have hαw : d.w₀ α = -α := (mem_posNegatedRoots.mp hα).2
  have hαR : α ∈ negatedRoots d := posNegatedRoots_subset_negatedRoots hα
  have hαs : α ∈ d.signedRoots := (d.mem_signedRoots α).mpr (Or.inl hαr)
  congr 1
  -- Split `RStar d` into `RStar d ∩ {α, -α}` and `RStar d \ {α, -α}`
  set Pα : Finset F.P := {α, -α}
  set R_in := (RStar d).filter (fun γ => γ ∈ Pα)
  set R_out := (RStar d).filter (fun γ => γ ∉ Pα)
  have hsplit : ∑ γ ∈ RStar d, fr.E γ = (∑ γ ∈ R_in, fr.E γ) + (∑ γ ∈ R_out, fr.E γ) :=
    (Finset.sum_filter_add_sum_filter_not (RStar d) (fun γ => γ ∈ Pα) fr.E).symm
  rw [hsplit, map_add]
  congr 1
  · -- Part A: `R_in` is either `∅` or `{α, -α}`
    by_cases hα_in : α ∈ RStar d
    · have hne_α : α ≠ -α := fun h => hs.support.signed.asymmetric hαr (h ▸ hαr)
      have hEq : R_in = {α, -α} := by
        ext x
        simp only [R_in, Pα, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨hα_in, Or.inl rfl⟩
          · exact ⟨neg_mem_RStar hα_in, Or.inr rfl⟩
      rw [hEq, Finset.sum_pair hne_α]
      exact localAd_q_pair_alpha fr hs hnod hrank hα t
    · have hEq : R_in = ∅ := by
        ext x
        simp only [R_in, Pα, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨hxR, rfl | rfl⟩
        · exact hα_in hxR
        · have := neg_mem_RStar hxR; rw [neg_neg] at this; exact hα_in this
      rw [hEq, Finset.sum_empty, map_zero]
  · -- Part B: partition `R_out` by `α`-string bottoms `B := {γ₀ ∈ R : γ₀ ≠ ±α ∧ γ₀ - α ∉ Φ}`
    set B : Finset F.P := (negatedRoots d).filter
      (fun γ₀ => γ₀ ≠ α ∧ γ₀ ≠ -α ∧ γ₀ - α ∉ d.signedRoots)
    let str (γ₀ : F.P) : Finset F.P :=
      ((Finset.range ((-Lattice.pair γ₀ (d.coroot α)).toNat + 1)).image
        (fun j : ℕ => γ₀ + (j : ℤ) • α)).filter (fun γ => γ ∈ RStar d)
    have hdisj : Set.PairwiseDisjoint (B : Set F.P) str := by
      intro γ₁ hγ₁ γ₂ hγ₂ hne
      change Disjoint (str γ₁) (str γ₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [str, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨⟨j₁, hj₁, rfl⟩, _⟩ := hx1
      obtain ⟨⟨j₂, hj₂, heq⟩, _⟩ := hx2
      have h1 := Finset.mem_filter.mp hγ₁
      have h2 := Finset.mem_filter.mp hγ₂
      have hst1 := alpha_string_structure p hs hnod hαs ((mem_negatedRoots d).mp h1.1).1
        h1.2.1 h1.2.2.1 h1.2.2.2
      have hst2 := alpha_string_structure p hs hnod hαs ((mem_negatedRoots d).mp h2.1).1
        h2.2.1 h2.2.2.1 h2.2.2.2
      rw [signedCoroot_eq_pos hαr] at hst1 hst2
      by_cases hj : j₁ = j₂
      · subst hj
        exact hne (add_right_cancel heq.symm)
      · rcases lt_or_gt_of_ne hj with hlt | hgt
        · have hsub : γ₁ - ((j₂ - j₁ : ℕ) : ℤ) • α = γ₂ := by
            have hd : ((j₂ - j₁ : ℕ) : ℤ) = (j₂ : ℤ) - (j₁ : ℤ) := by omega
            rw [hd, sub_smul]
            calc γ₁ - ((j₂ : ℤ) • α - (j₁ : ℤ) • α)
                = (γ₁ + (j₁ : ℤ) • α) - (j₂ : ℤ) • α := by abel
              _ = (γ₂ + (j₂ : ℤ) • α) - (j₂ : ℤ) • α := by rw [heq]
              _ = γ₂ := add_sub_cancel_right _ _
          have hbad := hst1.2.2.2 (j₂ - j₁) (by omega)
          exact hbad.1 (hsub.symm ▸ ((mem_negatedRoots d).mp h2.1).1)
        · have hsub : γ₂ - ((j₁ - j₂ : ℕ) : ℤ) • α = γ₁ := by
            have hd : ((j₁ - j₂ : ℕ) : ℤ) = (j₁ : ℤ) - (j₂ : ℤ) := by omega
            rw [hd, sub_smul]
            calc γ₂ - ((j₁ : ℤ) • α - (j₂ : ℤ) • α)
                = (γ₂ + (j₂ : ℤ) • α) - (j₁ : ℤ) • α := by abel
              _ = (γ₁ + (j₁ : ℤ) • α) - (j₁ : ℤ) • α := by rw [← heq]
              _ = γ₁ := add_sub_cancel_right _ _
          have hbad := hst2.2.2.2 (j₁ - j₂) (by omega)
          exact hbad.1 (hsub.symm ▸ ((mem_negatedRoots d).mp h1.1).1)
    have hbiUnion : B.biUnion str = R_out := by
      ext x
      simp only [Finset.mem_biUnion, B, str, R_out, Pα, Finset.mem_filter, Finset.mem_image,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨γ₀, ⟨hγ₀R, hne1, hne2, hbot⟩, ⟨⟨j, hj, rfl⟩, hxR⟩⟩
        refine ⟨hxR, ?_⟩
        have hst := alpha_string_structure p hs hnod hαs ((mem_negatedRoots d).mp hγ₀R).1
          hne1 hne2 hbot
        rw [signedCoroot_eq_pos hαr] at hst
        rintro (heq | heq)
        · have hγ₀_eq : γ₀ = (1 - (j : ℤ)) • α := by
            have h1 := congrArg (· - (j : ℤ) • α) heq
            rw [add_sub_cancel_right] at h1
            rw [h1, sub_smul, one_smul]
          have hm0 := hst.1.1; have hm3 := hst.1.2
          have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj_cases with rfl | rfl | rfl | rfl
          · exact hne1 (by simpa using hγ₀_eq)
          · exact d.signedRoot_ne ⟨γ₀, ((mem_negatedRoots d).mp hγ₀R).1⟩ (by simpa using hγ₀_eq)
          · exact hne2 (by simpa using hγ₀_eq)
          · have h2 : -γ₀ = (2 : ℤ) • α := by
              rw [hγ₀_eq]; change -((-2 : ℤ) • α) = (2 : ℤ) • α; rw [neg_smul, neg_neg]
            exact no_double_signed hs.support hnod hαs (h2 ▸ neg_mem_signedRoots ((mem_negatedRoots d).mp hγ₀R).1)
        · have hγ₀_eq : γ₀ = (-1 - (j : ℤ)) • α := by
            have h1 := congrArg (· - (j : ℤ) • α) heq
            rw [add_sub_cancel_right] at h1
            rw [h1, sub_smul, neg_one_smul]
          have hm0 := hst.1.1; have hm3 := hst.1.2
          have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj_cases with rfl | rfl | rfl | rfl
          · exact hne2 (by simpa using hγ₀_eq)
          · have h2 : -γ₀ = (2 : ℤ) • α := by
              rw [hγ₀_eq]; change -((-2 : ℤ) • α) = (2 : ℤ) • α; rw [neg_smul, neg_neg]
            exact no_double_signed hs.support hnod hαs (h2 ▸ neg_mem_signedRoots ((mem_negatedRoots d).mp hγ₀R).1)
          · have h3 : -γ₀ = (3 : ℤ) • α := by
              rw [hγ₀_eq]; change -((-3 : ℤ) • α) = (3 : ℤ) • α; rw [neg_smul, neg_neg]
            exact fr.E_ne_zero hs.support hnod (neg_mem_negatedRoots hγ₀R)
              (signed_multiple_zero hs.support hnod hαs 3 (by decide) (h3 ▸ fr.E_weight (neg_mem_negatedRoots hγ₀R)))
          · have h4 : -γ₀ = (4 : ℤ) • α := by
              rw [hγ₀_eq]; change -((-4 : ℤ) • α) = (4 : ℤ) • α; rw [neg_smul, neg_neg]
            exact fr.E_ne_zero hs.support hnod (neg_mem_negatedRoots hγ₀R)
              (signed_multiple_zero hs.support hnod hαs 4 (by decide) (h4 ▸ fr.E_weight (neg_mem_negatedRoots hγ₀R)))
      · intro ⟨hxR, hnotP⟩
        have hxN : x ∈ negatedRoots d := (mem_RStar.mp hxR).1
        have hxs : x ∈ d.signedRoots := ((mem_negatedRoots d).mp hxN).1
        have hxw : d.w₀ x = -x := ((mem_negatedRoots d).mp hxN).2
        have hne1 : x ≠ α := fun h => hnotP (Or.inl h)
        have hne2 : x ≠ -α := fun h => hnotP (Or.inr h)
        -- Find maximal `k ∈ {0, 1, 2, 3}` with `x - k • α ∈ d.signedRoots`
        have hnot4 : ∀ k : ℕ, 4 ≤ k → x - (k : ℤ) • α ∉ d.signedRoots := by
          intro k hk hmem
          -- `⟨x, α^∨⟩ ≤ 3`, so `⟨x - k α, α^∨⟩ = ⟨x, α^∨⟩ - 2k ≤ 3 - 8 = -5 < -3`!
          have hxabs := pair_abs_le_three hs.support hnod hαs hxs hne1 hne2
          rw [signedCoroot_eq_pos hαr] at hxabs
          have hpair : Lattice.pair (x - (k : ℤ) • α) (d.coroot α) =
              Lattice.pair x (d.coroot α) - 2 * (k : ℤ) := by
            rw [sub_pair, smul_pair, (d.reflection α hαr).1]; ring
          have hmem_ne1 : x - (k : ℤ) • α ≠ α := fun h => by
            have := congrArg (fun u => Lattice.pair u (d.coroot α)) h
            rw [hpair, (d.reflection α hαr).1] at this; have := (abs_le.mp hxabs).2; omega
          have hmem_ne2 : x - (k : ℤ) • α ≠ -α := fun h => by
            have := congrArg (fun u => Lattice.pair u (d.coroot α)) h
            rw [hpair, neg_pair, (d.reflection α hαr).1] at this; have := (abs_le.mp hxabs).2; omega
          have habs2 := pair_abs_le_three hs.support hnod hαs hmem hmem_ne1 hmem_ne2
          rw [signedCoroot_eq_pos hαr, hpair] at habs2
          have := (abs_le.mp hxabs).2; have := (abs_le.mp habs2).1; omega
        have hex_k : ∃ k : ℕ, k ≤ 3 ∧ x - (k : ℤ) • α ∈ d.signedRoots ∧
            x - ((k + 1 : ℕ) : ℤ) • α ∉ d.signedRoots := by
          by_cases h1 : x - (1 : ℤ) • α ∈ d.signedRoots
          · by_cases h2 : x - (2 : ℤ) • α ∈ d.signedRoots
            · by_cases h3 : x - (3 : ℤ) • α ∈ d.signedRoots
              · exact ⟨3, le_rfl, h3, hnot4 4 le_rfl⟩
              · exact ⟨2, by omega, h2, by simpa using h3⟩
            · exact ⟨1, by omega, h1, by simpa using h2⟩
          · exact ⟨0, by omega, by simpa using hxs, by simpa using h1⟩
        obtain ⟨k, hk3, hk_mem, hk_next⟩ := hex_k
        set γ₀ := x - (k : ℤ) • α
        have hγ₀R : γ₀ ∈ negatedRoots d := (mem_negatedRoots d).mpr
          ⟨hk_mem, by simp only [γ₀, map_sub, map_smul, hxw, hαw, smul_neg]; abel⟩
        have hγ₀_bot : γ₀ - α ∉ d.signedRoots := by
          have heq : γ₀ - α = x - ((k + 1 : ℕ) : ℤ) • α := by
            simp only [γ₀, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
          rwa [heq]
        have hγ₀_ne1 : γ₀ ≠ α := fun h => by
          have hx_eq : x = ((k + 1 : ℕ) : ℤ) • α := by
            have := congrArg (· + (k : ℤ) • α) h
            simp only [γ₀, sub_add_cancel] at this
            rw [this, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
          rcases Nat.eq_zero_or_pos k with rfl | hkp
          · exact hne1 (by simpa using hx_eq)
          · have h2 : 2 ≤ k + 1 := by omega
            have hwt : F.T.Weight (((k + 1 : ℕ) : ℤ) • α) (fr.E x) := hx_eq ▸ fr.E_weight hxN
            exact fr.E_ne_zero hs.support hnod hxN (signed_multiple_zero hs.support hnod hαs (k + 1) h2 hwt)
        have hγ₀_ne2 : γ₀ ≠ -α := fun h => by
          rcases Nat.eq_zero_or_pos k with rfl | hkp
          · exact hne2 (by simpa [γ₀] using h)
          · have hx_eq : x = ((k - 1 : ℕ) : ℤ) • α := by
              have h1 := congrArg (· + (k : ℤ) • α) h
              simp only [γ₀, sub_add_cancel] at h1
              have hsub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
              rw [h1, ← hsub, sub_smul, one_smul, sub_eq_add_neg, add_comm]
            rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
            · rw [Nat.sub_self, Nat.cast_zero, zero_smul] at hx_eq
              exact d.signedRoot_ne ⟨x, hxs⟩ hx_eq
            · exact hne1 (by simpa using hx_eq)
            · exact no_double_signed hs.support hnod hαs (hx_eq ▸ hxs)
        have hst := alpha_string_structure p hs hnod hαs hk_mem hγ₀_ne1 hγ₀_ne2 hγ₀_bot
        rw [signedCoroot_eq_pos hαr] at hst
        have hkx : γ₀ + (k : ℤ) • α = x := sub_add_cancel x ((k : ℤ) • α)
        have hk_le : (k : ℤ) ≤ -Lattice.pair γ₀ (d.coroot α) := by
          by_contra hgt
          push Not at hgt
          exact (hst.2.2.1 k hgt).1 (hkx.symm ▸ hxs)
        refine ⟨γ₀, ⟨hγ₀R, hγ₀_ne1, hγ₀_ne2, hγ₀_bot⟩, ⟨⟨k, ?_, hkx⟩, hxR⟩⟩
        have hm0 := hst.1.1
        omega
    rw [← hbiUnion, Finset.sum_biUnion hdisj, map_sum]
    refine Finset.sum_congr rfl fun γ₀ hγ₀B => ?_
    obtain ⟨hγ₀R, hne1, hne2, hbot⟩ := Finset.mem_filter.mp hγ₀B
    have hγ₀s := ((mem_negatedRoots d).mp hγ₀R).1
    have hdp := string_bottom_divided_powers fr hs hnod hrank hα hγ₀R hne1 hne2 hbot
    set m : ℕ := (-Lattice.pair γ₀ (d.coroot α)).toNat
    have hm_eq : (m : ℤ) = -Lattice.pair γ₀ (d.coroot α) := hdp.1
    have hm_le3 : m ≤ 3 := hdp.2.1
    have hst := alpha_string_structure p hs hnod hαs hγ₀s hne1 hne2 hbot
    rw [signedCoroot_eq_pos hαr] at hst
    have hmet_same : ∀ x ∈ negatedRoots d, SameComponent d γ₀ x → d.metric x x = d.metric γ₀ γ₀ →
        (γ₀ ∈ RStar d ↔ x ∈ RStar d) := by
      intro x hxR hsc hmeq
      simp only [mem_RStar, hγ₀R, hxR, true_and]
      constructor
      · rintro (hlong | ⟨β, hβK, hβsc, hβsh⟩)
        · left; intro δ hδR hδsc; rw [hmeq]; exact hlong δ hδR (hsc.trans hδsc)
        · right; exact ⟨β, hβK, hsc.symm.trans hβsc, hβsh⟩
      · rintro (hlong | ⟨β, hβK, hβsc, hβsh⟩)
        · left; intro δ hδR hδsc; rw [← hmeq]; exact hlong δ hδR (hsc.symm.trans hδsc)
        · right; exact ⟨β, hβK, hsc.trans hβsc, hβsh⟩
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with hm0 | hm1 | hm2 | hm3
    · -- `m = 0`: `str γ₀` is either `{γ₀}` or `∅`; `r.plus.u` and `r.minus.u` both fix `E_* γ₀`
      have hstr_sub : str γ₀ = if γ₀ ∈ RStar d then {γ₀} else ∅ := by
        ext x
        change x ∈ ((Finset.range (m + 1)).image (fun j : ℕ => γ₀ + (j : ℤ) • α)).filter
          (fun γ => γ ∈ RStar d) ↔ _
        rw [hm0]
        simp only [zero_add, Finset.range_one, Finset.image_singleton, Nat.cast_zero,
          zero_smul, add_zero, Finset.mem_filter, Finset.mem_singleton]
        by_cases h : γ₀ ∈ RStar d
        · rw [ite_eq_left h, Finset.mem_singleton]; exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ h⟩⟩
        · rw [ite_eq_right h]; simp only [Finset.notMem_empty, iff_false]; rintro ⟨rfl, hx⟩; exact h hx
      rw [hstr_sub]
      split_ifs with h
      · rw [Finset.sum_singleton]
        have hpf : ∀ s : K, localAd (r.plus.u s) (fr.E γ₀) = fr.E γ₀ := fun s => by
          have := hdp.2.2.2.1 s
          rw [hm0, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, r.plus.term_zero] at this
          exact this
        rw [Root.q, localAd_mul, localAd_mul, hpf, hdp.2.2.1, hpf]
      · rw [Finset.sum_empty, map_zero]
    · -- `m = 1`: `γ₀` and `γ₀ + α` have same length & component; `str γ₀` is `{γ₀, γ₀ + α}` or `∅`
      have hγ₁R : γ₀ + α ∈ negatedRoots d := (mem_negatedRoots d).mpr
        ⟨by simpa using hst.2.1 1 (by omega),
          by rw [map_add, ((mem_negatedRoots d).mp hγ₀R).2, hαw, neg_add]⟩
      have href : d.rootReflection α γ₀ = γ₀ + α := by
        rw [d.reflection_apply, show Lattice.pair γ₀ (d.coroot α) = -1 by omega, neg_one_smul, sub_neg_eq_add]
      have hmeq : d.metric (γ₀ + α) (γ₀ + α) = d.metric γ₀ γ₀ := by
        rw [← href, d.metric_invariant hαr]
      have hαpos : 0 < d.metric α α := d.metric_pos ((d.positive α).mp hαr).1
      have hmet_γα : d.metric γ₀ α ≠ 0 := by
        have h1 := d.metric_pair hαr γ₀
        have : Lattice.pair γ₀ (d.coroot α) = -1 := by omega
        rw [this] at h1; omega
      have hsc_01 : SameComponent d γ₀ (γ₀ + α) :=
        (SameComponent.step hγ₀R hαR hmet_γα).trans
          (SameComponent.step hαR hγ₁R (by
            have h1 := d.metric_pair hαr (γ₀ + α)
            rw [add_pair, show Lattice.pair γ₀ (d.coroot α) = -1 by omega, (d.reflection α hαr).1] at h1
            rw [d.metric_symm]; omega))
      have hiff := hmet_same (γ₀ + α) hγ₁R hsc_01 hmeq
      have hne01 : γ₀ ≠ γ₀ + α := fun h => ((d.positive α).mp hαr).1 (by
        have := congrArg (· - γ₀) h; simpa using this.symm)
      have hstr_eq : str γ₀ = if γ₀ ∈ RStar d then {γ₀, γ₀ + α} else ∅ := by
        ext x
        change x ∈ ((Finset.range (m + 1)).image (fun j : ℕ => γ₀ + (j : ℤ) • α)).filter
          (fun γ => γ ∈ RStar d) ↔ _
        rw [hm1]
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        split_ifs with hin
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨j, hj, rfl⟩, _⟩
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
          · rintro (rfl | rfl)
            · exact ⟨⟨0, by omega, by simp⟩, hin⟩
            · exact ⟨⟨1, by omega, by simp⟩, hiff.mp hin⟩
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨⟨j, hj, rfl⟩, hxR⟩
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · exact hin (by simpa using hxR)
          · exact hin (hiff.mpr (by simpa using hxR))
      rw [hstr_eq]
      split_ifs with hin
      · rw [Finset.sum_pair hne01]
        have hq := hdp.2.2.2.2.1 t
        have he1 := hdp.2.2.2.1 1
        rw [hm1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one,
          one_smul, r.plus.term_zero] at he1
        have htop := hdp.2.2.2.2.2.2
        rw [hm1, Nat.cast_one, one_smul] at htop
        rw [htop] at he1
        rwa [he1] at hq
      · rw [Finset.sum_empty, map_zero]
    · -- `m = 2`: `γ₀` and `γ₀ + 2α` have same length & component; `γ₀ + α` is individually fixed!
      have hp2 : Lattice.pair γ₀ (d.coroot α) = -2 := by omega
      have hm2p := string_m2_properties fr hs hnod hrank hα hγ₀R hne1 hne2 hbot hp2
      set δ := γ₀ + α
      set β := γ₀ + (2 : ℤ) • α
      have hβR : β ∈ negatedRoots d := (mem_negatedRoots d).mpr
        ⟨by simpa [β] using hst.2.1 2 (by omega),
          by simp only [β, map_add, map_smul, ((mem_negatedRoots d).mp hγ₀R).2, hαw, smul_neg]; abel⟩
      have href : d.rootReflection α γ₀ = β := by
        rw [d.reflection_apply, hp2, neg_smul, sub_neg_eq_add]
      have hmeq : d.metric β β = d.metric γ₀ γ₀ := by rw [← href, d.metric_invariant hαr]
      have hαpos : 0 < d.metric α α := d.metric_pos ((d.positive α).mp hαr).1
      have hsc_02 : SameComponent d γ₀ β :=
        (SameComponent.step hγ₀R hαR (by
          have h1 := d.metric_pair hαr γ₀; rw [hp2] at h1; omega)).trans
          (SameComponent.step hαR hβR (by
            have h1 := d.metric_pair hαr β
            have hpβ : Lattice.pair β (d.coroot α) = 2 := by
              simp only [β, add_pair, smul_pair, hp2, (d.reflection α hαr).1]; ring
            rw [hpβ] at h1
            rw [d.metric_symm α β]; omega))
      have hiff := hmet_same β hβR hsc_02 hmeq
      have hne01 : γ₀ ≠ δ := fun h => ((d.positive α).mp hαr).1 (by
        have := congrArg (· - γ₀) h; simpa [δ] using this.symm)
      have hne02 : γ₀ ≠ β := fun h => ((d.positive α).mp hαr).1 (by
        have h' := congrArg (fun u => Lattice.pair u (d.coroot α)) h
        simp only [β, add_pair, smul_pair, (d.reflection α hαr).1] at h'
        have : (2 : ℤ) * 2 = 0 := by omega
        omega)
      have hne12 : δ ≠ β := fun h => ((d.positive α).mp hαr).1 (by
        have h1 : γ₀ + α = γ₀ + (α + α) := by simpa only [δ, β, two_smul] using h
        have h2 := congrArg (· - (γ₀ + α)) h1
        rw [sub_self] at h2
        calc α = γ₀ + (α + α) - (γ₀ + α) := by abel
          _ = 0 := h2.symm)
      have hsum_str : ∑ x ∈ str γ₀, fr.E x =
          (if γ₀ ∈ RStar d then fr.E γ₀ + fr.E β else 0) +
          (if δ ∈ RStar d then fr.E δ else 0) := by
        have hfin : (Finset.range (m + 1)).image (fun j : ℕ => γ₀ + (j : ℤ) • α) = {γ₀, δ, β} := by
          ext x
          simp only [hm2, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨j, hj, rfl⟩
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
            · left; simp
            · right; left; simp [δ]
            · right; right; simp [β]
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, by omega, by simp⟩
            · exact ⟨1, by omega, by simp [δ]⟩
            · exact ⟨2, by omega, by simp [β]⟩
        change ∑ x ∈ ((Finset.range (m + 1)).image (fun j : ℕ => γ₀ + (j : ℤ) • α)).filter
          (fun γ => γ ∈ RStar d), fr.E x = _
        rw [hfin, Finset.sum_filter, Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
        by_cases h0 : γ₀ ∈ RStar d
        · simp only [ite_eq_left h0, ite_eq_left (hiff.mp h0)]; abel
        · simp only [ite_eq_right h0, ite_eq_right (fun h => h0 (hiff.mpr h))]; abel
      rw [hsum_str, map_add]
      congr 1
      · split_ifs
        · exact hm2p.2.2.2.2.2.1 t
        · exact map_zero _
      · split_ifs
        · exact hm2p.2.2.2.2.1 t
        · exact map_zero _
    · -- `m = 3`: ALL 4 roots belong to `RStar d`, and their sum is fixed by `Root.q r t`!
      have hp3 : Lattice.pair γ₀ (d.coroot α) = -3 := by omega
      have hm3p := string_m3_properties fr hs hnod hrank hα hγ₀R hne1 hne2 hbot hp3
      have hαpos : 0 < d.metric α α := d.metric_pos ((d.positive α).mp hαr).1
      have hmet_γα : d.metric γ₀ α ≠ 0 := by
        have h1 := d.metric_pair hαr γ₀; rw [hp3] at h1; omega
      have hsc_short : ComponentHasShortCascade d γ₀ :=
        m3_componentHasShortCascade hs.support hnod hex hw hαR hγ₀R hm3p.2.2.2.2.2 hmet_γα
      have hall_in : ∀ j : ℕ, j ≤ 3 → γ₀ + (j : ℤ) • α ∈ RStar d := by
        intro j hj
        have hjR : γ₀ + (j : ℤ) • α ∈ negatedRoots d := (mem_negatedRoots d).mpr
          ⟨hst.2.1 j (by omega),
            by rw [map_add, map_smul, ((mem_negatedRoots d).mp hγ₀R).2, hαw, smul_neg]; abel⟩
        refine mem_RStar.mpr ⟨hjR, Or.inr ?_⟩
        obtain ⟨β, hβK, hβsc, hβsh⟩ := hsc_short
        have hsc_j : SameComponent d (γ₀ + (j : ℤ) • α) γ₀ := by
          have hpair_j : Lattice.pair (γ₀ + (j : ℤ) • α) (d.coroot α) = 2 * (j : ℤ) - 3 := by
            rw [add_pair, smul_pair, hp3, (d.reflection α hαr).1]; ring
          have hmet_jα : d.metric (γ₀ + (j : ℤ) • α) α ≠ 0 := by
            have h1 := d.metric_pair hαr (γ₀ + (j : ℤ) • α)
            rw [hpair_j] at h1
            have : (2 * (j : ℤ) - 3) ≠ 0 := by omega
            intro h0; rw [h0, mul_zero] at h1
            exact this (mul_eq_zero.mp h1 |>.resolve_right hαpos.ne')
          exact (SameComponent.step hjR hαR hmet_jα).trans (SameComponent.step hγ₀R hαR hmet_γα).symm
        exact ⟨β, hβK, hsc_j.trans hβsc, hβsh⟩
      have hinj : ∀ j₁ ∈ Finset.range 4, ∀ j₂ ∈ Finset.range 4,
          γ₀ + (j₁ : ℤ) • α = γ₀ + (j₂ : ℤ) • α → j₁ = j₂ := by
        intro j₁ _ j₂ _ heq
        have hp := congrArg (fun u => Lattice.pair u (d.coroot α)) heq
        rw [add_pair, add_pair, smul_pair, smul_pair, (d.reflection α hαr).1] at hp
        omega
      have hstr_eq : str γ₀ = (Finset.range 4).image (fun j : ℕ => γ₀ + (j : ℤ) • α) := by
        ext x
        change x ∈ ((Finset.range (m + 1)).image (fun j : ℕ => γ₀ + (j : ℤ) • α)).filter
          (fun γ => γ ∈ RStar d) ↔ _
        rw [hm3]
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · exact fun h => h.1
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j, hj, rfl⟩, hall_in j (by omega)⟩
      rw [hstr_eq, Finset.sum_image hinj, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_smul, add_zero, Nat.cast_one, one_smul, Nat.cast_ofNat]
      exact hm3p.2.2.2.2.1 t

end StringFormulas
end
end CharTwo.Extension.FixedVector

#print axioms CharTwo.Extension.FixedVector.ad_jacobi
#print axioms CharTwo.Extension.FixedVector.pair_prod_le_three
#print axioms CharTwo.Extension.FixedVector.alpha_string_structure
#print axioms CharTwo.Extension.FixedVector.buildNCompatFrame
#print axioms CharTwo.Extension.FixedVector.NCompatFrame.localAd_rootN_E
#print axioms CharTwo.Extension.FixedVector.ad_E_m1
#print axioms CharTwo.Extension.FixedVector.string_m2_properties
#print axioms CharTwo.Extension.FixedVector.string_m3_properties
#print axioms CharTwo.Extension.FixedVector.m3_componentHasShortCascade
#print axioms CharTwo.Extension.FixedVector.localAd_q_SStar

