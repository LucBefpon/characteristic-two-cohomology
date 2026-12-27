import CharTwo.ExampleSpinChevalley
import CharTwo.ExampleSpinMinuscule
import CharTwo.CascadeProduct
import CharTwo.SymbolBigCell

/-!
# Simply Laced Minuscule Root Partitions, Full-`g` Cocycles, and the Group-Level `a_λ` Bridge

Formalizes the general simply laced minuscule partition theorem (`ex:spin`, `degrees.tex`
L381–411):

1. `IsSimplyLaced R` & `IsSelfDualMinuscule R w`:
   - `simplyLaced_norm_eq_deg`: `R.B (twoLamVec R w) (twoLamVec R w) = 2 * d(λ)` (`2(λ, λ) = d(λ)`).
   - `simplyLaced_partition_orthogonal`: every multiset of `d(λ)` positive roots summing to `2λ`
     consists of **distinct, pairwise orthogonal** positive roots each pairing to `1` with `λ`.
2. Full Chevalley cocycle, `U`-invariance, and cascade evaluation theorems:
   - `simplyLaced_partPoly_cocycle`: `chevDer R K (partPoly R K (minPartSet R w)) = 0`
     (and hence `borelDer = 0` on `B₁⁻`).
   - `simplyLaced_partPoly_U_invariant`: `posRootAction R K α t (partPolyQB R K (minPartSet R w)) = partPolyQB R K (minPartSet R w)`.
   - `simplyLaced_partPoly_cascadeEval`: `cascadeEval R K (partPoly R K (minPartSet R w)) = 1`.
   - `simplyLaced_unique_of_eval_one`: any homogeneous degree-`d(λ)` weight-`2λ` polynomial in
     `Q_B` evaluating to `1` on `∑_{β ∈ S} E_{-β}` for every `S ∈ minPartSet R w` equals
     `partPolyQB R K (minPartSet R w)`.
3. Group-level `a_λ` bridge on `AffineGroup` (`degrees.tex` L398–408):
   - `group_eval_minus_prod`: for any two-sided highest `a : A` of minuscule self-dual weight
     `(lam, lam)` and any commuting orthogonal subset `L` of `d(λ)` positive roots summing to
     `2 • lam` with `⟨lam, β^∨⟩ = 1`, `G.regular a n_L ≠ 0` and
     `G.regular a (∏_{β ∈ L} x_{-β}(z)) = z^{|L|} * G.regular a n_L` for all `z : Kˣ`.
-/

namespace CharTwo.Spin
open CharTwo CharTwo.DegreeTable MvPolynomial
noncomputable section
set_option autoImplicit false

/-! ### Simply laced root systems and self-dual minuscule weights -/

/-- A Cartan root system is simply laced when its symmetrizer is identically `1` and every
positive coroot coincides with the corresponding positive root. -/
structure IsSimplyLaced {n : ℕ} (R : CartanSystem n) : Prop where
  sym_one : ∀ i, R.sym i = 1
  coroot_eq : ∀ x ∈ R.posRoots, R.coroot x = x

/-- Pairing `⟨λ, y^∨⟩` between a weight `w` in fundamental-weight coordinates and a vector `y`
in simple-coroot coordinates. -/
def wtPair {n : ℕ} (w y : Fin n → ℤ) : ℤ := ∑ i : Fin n, w i * y i

theorem wtPair_add {n : ℕ} (w y₁ y₂ : Fin n → ℤ) :
    wtPair w (y₁ + y₂) = wtPair w y₁ + wtPair w y₂ := by
  simp only [wtPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem wtPair_sub {n : ℕ} (w y₁ y₂ : Fin n → ℤ) :
    wtPair w (y₁ - y₂) = wtPair w y₁ - wtPair w y₂ := by
  simp only [wtPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem wtPair_smul {n : ℕ} (w : Fin n → ℤ) (k : ℤ) (y : Fin n → ℤ) :
    wtPair w (k • y) = k * wtPair w y := by
  simp only [wtPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem wtPair_unitVec {n : ℕ} (w : Fin n → ℤ) (i : Fin n) : wtPair w (unitVec i) = w i := by
  unfold wtPair unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem wtPair_sum {n : ℕ} {ι : Type} (w : Fin n → ℤ) (S : Finset ι) (f : ι → Fin n → ℤ) :
    wtPair w (∑ a ∈ S, f a) = ∑ a ∈ S, wtPair w (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wtPair]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, wtPair_add, ih, Finset.sum_insert ha]

/-- A dominant self-dual minuscule weight `w` in fundamental-weight coordinates. -/
structure IsSelfDualMinuscule {n : ℕ} (R : CartanSystem n) (w : Fin n → ℤ) : Prop where
  selfDual : R.SelfDual w
  nonneg : ∀ i, 0 ≤ w i
  minuscule : ∀ x ∈ R.posRoots, wtPair w (R.coroot x) = 0 ∨ wtPair w (R.coroot x) = 1

/-- The cascade sum `2λ = ∑_{β ∈ K} ⟨λ, β^∨⟩ β` in simple-root coordinates. -/
def twoLamVec {n : ℕ} (R : CartanSystem n) (w : Fin n → ℤ) : Fin n → ℤ :=
  ∑ b ∈ R.cascade, wtPair w (R.coroot b) • b

/-- Cascade roots pairing to `1` with `w`. -/
def cascadeSupport {n : ℕ} (R : CartanSystem n) (w : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  R.cascade.filter (fun b => wtPair w (R.coroot b) = 1)

/-- Partition sets of `d` positive roots summing to `target`. -/
def partSet {n : ℕ} (R : CartanSystem n) (d : ℕ) (target : Fin n → ℤ) :
    Finset (Finset ↥R.posRoots) :=
  Finset.univ.filter fun S => S.card = d ∧ (∑ β ∈ S, β.val) = target

/-- Minuscule partition sets `{S ⊆ Φ⁺ | |S| = d(λ), ∑_{β ∈ S} β = 2λ}`. -/
def minPartSet {n : ℕ} (R : CartanSystem n) (w : Fin n → ℤ) :
    Finset (Finset ↥R.posRoots) :=
  partSet R (cascadeSupport R w).card (twoLamVec R w)

/-! ### Basic Gram-form geometry of simply laced systems -/

section SimplyLacedBasic

variable {n : ℕ} {R : CartanSystem n} (hsl : IsSimplyLaced R)

include hsl

theorem IsSimplyLaced.C_symm (i j : Fin n) : R.C i j = R.C j i := by
  have h := R.sym_eq i j
  rw [hsl.sym_one j, hsl.sym_one i, mul_one, mul_one] at h
  exact h

theorem IsSimplyLaced.B_eq_cartanPair (x y : Fin n → ℤ) : R.B x y = cartanPair R.C x y := by
  unfold CartanSystem.B gramForm cartanPair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsl.sym_one j, mul_one]

theorem IsSimplyLaced.B_eq_pair (x : Fin n → ℤ) {y : Fin n → ℤ} (hy : y ∈ R.posRoots) :
    R.B x y = R.pair x y := by
  rw [hsl.B_eq_cartanPair, CartanSystem.pair, hsl.coroot_eq y hy]

theorem IsSimplyLaced.B_root_self {x : Fin n → ℤ} (hx : x ∈ R.posRoots) : R.B x x = 2 := by
  rw [hsl.B_eq_pair x hx, R.pair_self_two hx]

omit hsl in
theorem B_add_right (x y₁ y₂ : Fin n → ℤ) :
    R.B x (y₁ + y₂) = R.B x y₁ + R.B x y₂ := by
  rw [R.B_symm, R.B_add_left, R.B_symm y₁ x, R.B_symm y₂ x]

theorem IsSimplyLaced.B_sum_left {ι : Type} (S : Finset ι) (f : ι → Fin n → ℤ) (y : Fin n → ℤ) :
    R.B (∑ a ∈ S, f a) y = ∑ a ∈ S, R.B (f a) y := by
  simp only [hsl.B_eq_cartanPair, cartanPair_sum_left]

theorem IsSimplyLaced.B_sum_right {ι : Type} (x : Fin n → ℤ) (S : Finset ι) (f : ι → Fin n → ℤ) :
    R.B x (∑ a ∈ S, f a) = ∑ a ∈ S, R.B x (f a) := by
  rw [R.B_symm, hsl.B_sum_left]
  refine Finset.sum_congr rfl fun a _ => R.B_symm _ _

theorem IsSimplyLaced.B_root_bounds {x y : Fin n → ℤ} (hx : x ∈ R.posRoots) (hy : y ∈ R.posRoots)
    (hne : x ≠ y) : R.B x y = -1 ∨ R.B x y = 0 ∨ R.B x y = 1 := by
  have hsub : 0 < R.B (x - y) (x - y) := R.pos_def (x - y) (sub_ne_zero.mpr hne)
  have hsum_ne : x + y ≠ 0 := by
    intro hz
    have hcs := congrArg coordSum hz
    rw [coordSum_add] at hcs
    have h1 := coordSum_pos_of_nonneg (R.pos_nonneg x hx) (R.pos_nonzero x hx)
    have h2 := coordSum_pos_of_nonneg (R.pos_nonneg y hy) (R.pos_nonzero y hy)
    have h0 : coordSum (0 : Fin n → ℤ) = 0 := by simp [coordSum]
    rw [h0] at hcs
    omega
  have hadd : 0 < R.B (x + y) (x + y) := R.pos_def (x + y) hsum_ne
  rw [R.B_sub_left, R.B_sub_right, R.B_sub_right, hsl.B_root_self hx, hsl.B_root_self hy,
    R.B_symm y x] at hsub
  rw [R.B_add_left, B_add_right, B_add_right, hsl.B_root_self hx, hsl.B_root_self hy,
    R.B_symm y x] at hadd
  omega

theorem IsSimplyLaced.add_mem_of_B_neg_one {x y : Fin n → ℤ} (hx : x ∈ R.posRoots)
    (hy : y ∈ R.posRoots) (hB : R.B x y = -1) : x + y ∈ R.posRoots := by
  have hr : R.rootRefl x y = x + y := by
    unfold CartanSystem.rootRefl
    rw [← hsl.B_eq_pair y hx, R.B_symm y x, hB]
    funext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rcases R.rootRefl_closed hx y hy with hp | hn
  · rwa [hr] at hp
  · exfalso
    rw [hr] at hn
    have h1 := coordSum_pos_of_nonneg (R.pos_nonneg x hx) (R.pos_nonzero x hx)
    have h2 := coordSum_pos_of_nonneg (R.pos_nonneg y hy) (R.pos_nonzero y hy)
    have h3 := coordSum_pos_of_nonneg (R.pos_nonneg _ hn) (R.pos_nonzero _ hn)
    have hneg : coordSum (-(x + y)) = -(coordSum x + coordSum y) := by
      simp only [coordSum, Pi.neg_apply, Pi.add_apply, Finset.sum_neg_distrib,
        Finset.sum_add_distrib]
    omega

theorem IsSimplyLaced.B_eq_neg_one_of_add_mem {x y : Fin n → ℤ} (hx : x ∈ R.posRoots)
    (hy : y ∈ R.posRoots) (hxy : x + y ∈ R.posRoots) : R.B x y = -1 := by
  have h2 := hsl.B_root_self hxy
  rw [R.B_add_left, B_add_right, B_add_right, hsl.B_root_self hx, hsl.B_root_self hy,
    R.B_symm y x] at h2
  omega

theorem IsSimplyLaced.sub_isSignedRoot_of_B_one {x y : Fin n → ℤ} (hx : x ∈ R.posRoots)
    (hy : y ∈ R.posRoots) (hB : R.B x y = 1) : IsSignedRoot R (x - y) := by
  have hr : R.rootRefl y x = x - y := by
    unfold CartanSystem.rootRefl
    rw [← hsl.B_eq_pair x hy, hB, one_smul]
  rcases R.rootRefl_closed hy x hx with hp | hn
  · exact Or.inl (hr ▸ hp)
  · exact Or.inr (hr ▸ hn)

theorem IsSimplyLaced.B_eq_two_of_isSignedRoot {z : Fin n → ℤ} (hz : IsSignedRoot R z) :
    R.B z z = 2 := by
  rcases hz with hp | hn
  · exact hsl.B_root_self hp
  · have h := hsl.B_root_self hn
    rwa [show R.B (-z) (-z) = R.B z z by
      rw [show -z = (-1 : ℤ) • z by ext i; simp, R.B_smul_left, R.B_smul_right]; ring] at h

theorem IsSimplyLaced.not_isSignedRoot_sub_of_add_mem {x y : Fin n → ℤ} (hx : x ∈ R.posRoots)
    (hy : y ∈ R.posRoots) (hxy : x + y ∈ R.posRoots) : ¬ IsSignedRoot R (x - y) := by
  intro hs
  have h2 := hsl.B_eq_two_of_isSignedRoot hs
  have hneg := hsl.B_eq_neg_one_of_add_mem hx hy hxy
  rw [R.B_sub_left, R.B_sub_right, R.B_sub_right, hsl.B_root_self hx, hsl.B_root_self hy,
    R.B_symm y x, hneg] at h2
  omega

theorem IsSimplyLaced.not_isSignedRoot_add_smul {x y : Fin n → ℤ} (hx : x ∈ R.posRoots)
    (hy : y ∈ R.posRoots) {k : ℤ} (hk : 2 ≤ k) (hB : -1 ≤ R.B x y) :
    ¬ IsSignedRoot R (x + k • y) := by
  intro hs
  have h2 := hsl.B_eq_two_of_isSignedRoot hs
  rw [R.B_add_left, B_add_right, B_add_right, R.B_smul_left, R.B_smul_right,
    R.B_smul_left, R.B_smul_right, hsl.B_root_self hx, hsl.B_root_self hy, R.B_symm y x] at h2
  nlinarith

theorem IsSimplyLaced.cascade_pairwise_orth :
    ∀ a ∈ R.cascade, ∀ b ∈ R.cascade, a ≠ b → R.B a b = 0 := by
  have aux : ∀ {S K : Finset (Fin n → ℤ)}, Cascade R.C R.coroot S K → S ⊆ R.posRoots →
      ∀ a ∈ K, ∀ b ∈ K, a ≠ b → R.B a b = 0 := by
    intro S K hc
    induction hc with
    | empty => intro _ a ha; exact (Finset.notMem_empty a ha).elim
    | @step S K a high rest ih =>
      intro hsub x hx y hy hxy
      have hKsub : K ⊆ S.filter (fun b => cartanPair R.C b (R.coroot a) = 0) := rest.subset
      have haP : a ∈ R.posRoots := hsub high.1
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hxK <;> rcases hy with rfl | hyK
      · exact (hxy rfl).elim
      · have hfilt := (Finset.mem_filter.mp (hKsub hyK)).2
        rw [R.B_symm, hsl.B_eq_pair y haP]
        exact hfilt
      · have hfilt := (Finset.mem_filter.mp (hKsub hxK)).2
        rw [hsl.B_eq_pair x haP]
        exact hfilt
      · exact ih ((Finset.filter_subset _ _).trans hsub) x hxK y hyK hxy
  exact aux R.cascade_valid (Finset.Subset.refl _)

end SimplyLacedBasic

/-! ### Simply laced self-dual minuscule partition theorem -/

section SimplyLacedMinuscule

variable {n : ℕ} {R : CartanSystem n} (hsl : IsSimplyLaced R) {w : Fin n → ℤ}
  (hmin : IsSelfDualMinuscule R w)

include hsl hmin

theorem simplyLaced_wtPair_mem {x : Fin n → ℤ} (hx : x ∈ R.posRoots) :
    wtPair w x = 0 ∨ wtPair w x = 1 := by
  have h := hmin.minuscule x hx
  rwa [hsl.coroot_eq x hx] at h

omit hsl in
theorem simplyLaced_twoLamVec_eq_sum_support :
    twoLamVec R w = ∑ b ∈ cascadeSupport R w, b := by
  unfold twoLamVec cascadeSupport
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rcases hmin.minuscule b (R.cascade_valid.subset hb) with h0 | h1
  · simp [h0]
  · simp [h1]

omit hsl in
theorem simplyLaced_weightDegree_eq_card :
    R.weightDegree w = (cascadeSupport R w).card := by
  unfold CartanSystem.weightDegree CartanSystem.fundDegree CartanSystem.η cascadeSupport
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ b ∈ R.cascade, ∑ i : Fin n, w i * R.coroot b i =
      if wtPair w (R.coroot b) = 1 then (1 : ℤ) else 0 := by
    intro b hb
    change wtPair w (R.coroot b) = _
    rcases hmin.minuscule b (R.cascade_valid.subset hb) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Fundamental pairing identity `⟨2λ, α_j^∨⟩ = 2 w_j` in simple-root coordinates. -/
theorem simplyLaced_cartanPair_twoLam_unitVec (j : Fin n) :
    cartanPair R.C (twoLamVec R w) (unitVec j) = 2 * w j := by
  have hw0 : ∑ b ∈ R.cascade, cartanPair R.C (unitVec j) (R.coroot b) • b =
      unitVec j + unitVec (R.opp j) := by
    have h := R.w₀_simple j
    unfold reflectSum at h
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢
    omega
  unfold twoLamVec
  rw [cartanPair_sum_left]
  have hstep : ∑ b ∈ R.cascade, cartanPair R.C (wtPair w (R.coroot b) • b) (unitVec j) =
      ∑ i : Fin n, w i * (∑ b ∈ R.cascade, cartanPair R.C (unitVec j) (R.coroot b) * b i) := by
    have h1 : ∀ b ∈ R.cascade,
        cartanPair R.C (wtPair w (R.coroot b) • b) (unitVec j) =
          ∑ i : Fin n, w i * (cartanPair R.C (unitVec j) (R.coroot b) * b i) := by
      intro b hb
      rw [cartanPair_smul_left, hsl.coroot_eq b (R.cascade_valid.subset hb)]
      have hsym : cartanPair R.C b (unitVec j) = cartanPair R.C (unitVec j) b := by
        rw [← hsl.B_eq_cartanPair, R.B_symm, hsl.B_eq_cartanPair]
      rw [hsym]
      unfold wtPair
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hstep]
  have hcoord : ∀ i : Fin n,
      ∑ b ∈ R.cascade, cartanPair R.C (unitVec j) (R.coroot b) * b i =
        unitVec j i + unitVec (R.opp j) i := by
    intro i
    have hi := congrFun hw0 i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] using hi
  simp_rw [hcoord, mul_add, Finset.sum_add_distrib]
  change wtPair w (unitVec j) + wtPair w (unitVec (R.opp j)) = 2 * w j
  rw [wtPair_unitVec, wtPair_unitVec, hmin.selfDual j]
  ring

theorem simplyLaced_B_twoLam (y : Fin n → ℤ) : R.B (twoLamVec R w) y = 2 * wtPair w y := by
  have hy : y = ∑ j : Fin n, y j • unitVec j := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitVec]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hy]
  rw [hsl.B_sum_right]
  have h1 : ∀ j : Fin n, R.B (twoLamVec R w) (y j • unitVec j) = 2 * (w j * y j) := by
    intro j
    rw [R.B_smul_right, hsl.B_eq_cartanPair, simplyLaced_cartanPair_twoLam_unitVec hsl hmin j]
    ring
  simp_rw [h1, ← Finset.mul_sum]
  rfl

/-- `2(λ, λ) = d(λ)`: in squared-length-2 normalization, `B(2λ, 2λ) = 2 d(λ)`. -/
theorem simplyLaced_norm_eq_deg :
    R.B (twoLamVec R w) (twoLamVec R w) = 2 * (cascadeSupport R w).card := by
  conv_lhs => arg 3; rw [simplyLaced_twoLamVec_eq_sum_support hmin]
  rw [hsl.B_sum_right]
  have h1 : ∀ b ∈ cascadeSupport R w, R.B (twoLamVec R w) b = 2 := by
    intro b hb
    have hmem := (Finset.mem_filter.mp hb).1
    have hpair := (Finset.mem_filter.mp hb).2
    rw [simplyLaced_B_twoLam hsl hmin, ← hsl.coroot_eq b (R.cascade_valid.subset hmem), hpair,
      mul_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Simply Laced Minuscule Partition Orthogonality Theorem (`degrees.tex` L387–396):**
Every multiset of `d(λ)` positive roots summing to `2λ` consists of **distinct, pairwise
orthogonal** roots each pairing to `1` with `λ`. -/
theorem simplyLaced_partition_orthogonal (M : Multiset ↥R.posRoots)
    (hcard : M.card = (cascadeSupport R w).card)
    (hsum : (M.map Subtype.val).sum = twoLamVec R w) :
    (∀ β ∈ M, wtPair w β.val = 1) ∧
    M.Nodup ∧
    (∀ β ∈ M, ∀ γ ∈ M, β ≠ γ → R.B β.val γ.val = 0) := by
  -- Step 1: Every root in M pairs to 1 with λ
  have hwt_sum : (M.map fun β => wtPair w β.val).sum = (cascadeSupport R w).card := by
    have hB : R.B (twoLamVec R w) (M.map Subtype.val).sum = 2 * (cascadeSupport R w).card := by
      rw [hsum, simplyLaced_norm_eq_deg hsl hmin]
    have hB2 : R.B (twoLamVec R w) (M.map Subtype.val).sum =
        2 * (M.map fun β => wtPair w β.val).sum := by
      rw [simplyLaced_B_twoLam hsl hmin]
      have aux : ∀ N : Multiset ↥R.posRoots,
          wtPair w (N.map Subtype.val).sum = (N.map fun β => wtPair w β.val).sum := by
        intro N
        induction N using Multiset.induction_on with
        | empty => simp [wtPair]
        | cons a N ih => simp only [Multiset.map_cons, Multiset.sum_cons, wtPair_add, ih]
      rw [aux M]
    omega
  have hwt1 : ∀ β ∈ M, wtPair w β.val = 1 := by
    intro β hβ
    rcases simplyLaced_wtPair_mem hsl hmin β.property with h0 | h1
    · exfalso
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hβ
      have hle : (M'.map fun γ => wtPair w γ.val).sum ≤ M'.card := by
        have aux : ∀ N : Multiset ↥R.posRoots, (N.map fun γ => wtPair w γ.val).sum ≤ N.card := by
          intro N
          induction N using Multiset.induction_on with
          | empty => simp
          | cons a N ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
              Nat.cast_one]
            rcases simplyLaced_wtPair_mem hsl hmin a.property with ha0 | ha1 <;> omega
        exact aux M'
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, h0, zero_add] at hwt_sum hcard
      omega
    · exact h1
  -- Step 2: No two roots in M have negative inner product
  have hnonneg : ∀ β ∈ M, ∀ γ ∈ M, 0 ≤ R.B β.val γ.val := by
    intro β hβ γ hγ
    by_cases heq : β = γ
    · subst heq; rw [hsl.B_root_self β.property]; omega
    · rcases hsl.B_root_bounds β.property γ.property (Subtype.coe_ne_coe.mpr heq) with hneg | h0 | h1
      · exfalso
        have hadd := hsl.add_mem_of_B_neg_one β.property γ.property hneg
        have h2 : wtPair w (β.val + γ.val) = 2 := by
          rw [wtPair_add, hwt1 β hβ, hwt1 γ hγ]
          norm_num
        rcases simplyLaced_wtPair_mem hsl hmin hadd with h | h <;> omega
      · omega
      · omega
  -- Step 3: Represent M as a list L and expand B(∑ L, ∑ L) = 2|L| + ∑_{i≠j} B(L[i], L[j])
  induction M using Quotient.inductionOn with
  | _ L =>
  change L.length = (cascadeSupport R w).card at hcard
  have hLsum : (∑ i : Fin L.length, (L[i]).val) = twoLamVec R w := by
    rw [← hsum]
    change (∑ i : Fin L.length, (L[i]).val) = (L.map Subtype.val).sum
    have h1 : (L.map Subtype.val).sum = ∑ i : Fin (L.map Subtype.val).length, (L.map Subtype.val)[i] :=
      (Fin.sum_univ_getElem (L.map Subtype.val)).symm
    rw [h1]
    refine Finset.sum_equiv (finCongr (List.length_map _).symm) (fun _ => by simp) (fun i _ => ?_)
    simp
  have hsq : ∑ i : Fin L.length, ∑ j : Fin L.length, R.B (L[i]).val (L[j]).val =
      2 * (L.length : ℤ) := by
    have h1 := simplyLaced_norm_eq_deg hsl hmin
    rw [← hLsum, hsl.B_sum_left] at h1
    simp_rw [hsl.B_sum_right] at h1
    rw [h1, hcard]
  have hsplit : ∑ i : Fin L.length, ∑ j : Fin L.length, R.B (L[i]).val (L[j]).val =
      2 * (L.length : ℤ) +
        ∑ i : Fin L.length, ∑ j ∈ Finset.univ.erase i, R.B (L[i]).val (L[j]).val := by
    have hrow : ∀ i : Fin L.length,
        ∑ j : Fin L.length, R.B (L[i]).val (L[j]).val =
          2 + ∑ j ∈ Finset.univ.erase i, R.B (L[i]).val (L[j]).val := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsl.B_root_self (L[i]).property]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  have hoff_zero : ∑ i : Fin L.length, ∑ j ∈ Finset.univ.erase i, R.B (L[i]).val (L[j]).val = 0 := by
    omega
  have hoff_nn : ∀ i : Fin L.length, ∀ j ∈ Finset.univ.erase i,
      0 ≤ R.B (L[i]).val (L[j]).val := fun i j _ =>
    hnonneg L[i] (List.getElem_mem _) L[j] (List.getElem_mem _)
  have hrow_zero : ∀ i : Fin L.length,
      ∑ j ∈ Finset.univ.erase i, R.B (L[i]).val (L[j]).val = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      Finset.sum_nonneg (fun j hj => hoff_nn k j hj))).mp hoff_zero i (Finset.mem_univ i)
  have hpair_zero : ∀ i j : Fin L.length, i ≠ j → R.B (L[i]).val (L[j]).val = 0 := by
    intro i j hij
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => hoff_nn i k hk)).mp (hrow_zero i) j
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have h0 := hpair_zero i j hne
    have hval : (L[i]).val = (L[j]).val := congrArg Subtype.val hij
    rw [hval, hsl.B_root_self (L[j]).property] at h0
    omega
  refine ⟨hwt1, hnodup, ?_⟩
  intro β hβ γ hγ hne
  have hβL : β ∈ L := hβ
  have hγL : γ ∈ L := hγ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hβL
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hγL
  have hij : (⟨i, hi⟩ : Fin L.length) ≠ ⟨j, hj⟩ := by
    intro heq
    exact hne (by cases heq; rfl)
  exact hpair_zero ⟨i, hi⟩ ⟨j, hj⟩ hij

theorem simplyLaced_part_props {S : Finset ↥R.posRoots} (hS : S ∈ minPartSet R w) :
    S.card = (cascadeSupport R w).card ∧
    (∑ β ∈ S, β.val) = twoLamVec R w ∧
    (∀ β ∈ S, wtPair w β.val = 1) ∧
    (∀ β ∈ S, ∀ γ ∈ S, β ≠ γ → R.B β.val γ.val = 0) := by
  have hf := (Finset.mem_filter.mp hS).2
  have hsumM : (S.val.map Subtype.val).sum = twoLamVec R w := hf.2
  obtain ⟨hwt, _, horth⟩ := simplyLaced_partition_orthogonal hsl hmin S.val hf.1 hsumM
  exact ⟨hf.1, hf.2, fun β hβ => hwt β hβ, fun β hβ γ hγ hne => horth β hβ γ hγ hne⟩

/-! ### The uniqueness & swap lemma for `S ∈ minPartSet R w` -/

/-- For `S ∈ minPartSet R w` and `α ∈ R.posRoots` with `wtPair w α = 0`:
if `β ∈ S` has `R.B β α = -1` (equivalently `β + α ∈ R.posRoots`), then `β` is the UNIQUE
root in `S` with `R.B · α = -1`, AND there is a UNIQUE `γ ∈ S` with `R.B γ α = 1`
(satisfying `γ - α ∈ R.posRoots`). Symmetrically if `γ ∈ S` has `R.B γ α = 1`. -/
theorem simplyLaced_part_unique_partner {S : Finset ↥R.posRoots} (hS : S ∈ minPartSet R w)
    {α : Fin n → ℤ} (hα : α ∈ R.posRoots) (hα0 : wtPair w α = 0) :
    (∀ β ∈ S, R.B β.val α = -1 ∨ R.B β.val α = 0 ∨ R.B β.val α = 1) ∧
    (S.filter (fun β => R.B β.val α = -1)).card = (S.filter (fun β => R.B β.val α = 1)).card ∧
    (S.filter (fun β => R.B β.val α = -1)).card ≤ 1 := by
  obtain ⟨hcard, hsum, hwt, horth⟩ := simplyLaced_part_props hsl hmin hS
  have hbd : ∀ β ∈ S, R.B β.val α = -1 ∨ R.B β.val α = 0 ∨ R.B β.val α = 1 := by
    intro β hβ
    have hne : β.val ≠ α := by
      intro h; have := hwt β hβ; rw [h, hα0] at this; omega
    exact hsl.B_root_bounds β.property hα hne
  -- Sum of R.B β α over S is 0
  have hsum0 : ∑ β ∈ S, R.B β.val α = 0 := by
    rw [← hsl.B_sum_left, hsum, simplyLaced_B_twoLam hsl hmin, hα0, mul_zero]
  let Sneg := S.filter (fun β => R.B β.val α = -1)
  let Spos := S.filter (fun β => R.B β.val α = 1)
  have hcard_eq : Sneg.card = Spos.card := by
    have hsplit : ∑ β ∈ S, R.B β.val α = (Spos.card : ℤ) - (Sneg.card : ℤ) := by
      have h1 : ∀ β ∈ S, R.B β.val α =
          (if R.B β.val α = 1 then (1 : ℤ) else 0) -
          (if R.B β.val α = -1 then (1 : ℤ) else 0) := by
        intro β hβ
        rcases hbd β hβ with h | h | h <;> simp [h]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_ite,
        Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    omega
  refine ⟨hbd, hcard_eq, ?_⟩
  by_contra hgt
  push Not at hgt
  change 1 < Sneg.card at hgt
  have hpos_ge2 : 1 < Spos.card := by omega
  obtain ⟨β, hβneg⟩ := Finset.card_pos.mp (by omega : 0 < Sneg.card)
  obtain ⟨γ₁, hγ₁pos, γ₂, hγ₂pos, hγne⟩ := Finset.one_lt_card.mp hpos_ge2
  have hβS : β ∈ S := (Finset.mem_filter.mp hβneg).1
  have hβB : R.B β.val α = -1 := (Finset.mem_filter.mp hβneg).2
  have hγ₁S : γ₁ ∈ S := (Finset.mem_filter.mp hγ₁pos).1
  have hγ₁B : R.B γ₁.val α = 1 := (Finset.mem_filter.mp hγ₁pos).2
  have hγ₂S : γ₂ ∈ S := (Finset.mem_filter.mp hγ₂pos).1
  have hγ₂B : R.B γ₂.val α = 1 := (Finset.mem_filter.mp hγ₂pos).2
  have hβγ₁ : β ≠ γ₁ := by intro h; rw [h, hγ₁B] at hβB; omega
  have hβγ₂ : β ≠ γ₂ := by intro h; rw [h, hγ₂B] at hβB; omega
  have hba_mem : β.val + α ∈ R.posRoots := hsl.add_mem_of_B_neg_one β.property hα hβB
  have hga_mem : γ₁.val - α ∈ R.posRoots := by
    rcases hsl.sub_isSignedRoot_of_B_one γ₁.property hα hγ₁B with hp | hn
    · exact hp
    · exfalso
      have h1 : wtPair w (-(γ₁.val - α)) = -1 := by
        rw [show -(γ₁.val - α) = α - γ₁.val by abel, wtPair_sub, hα0, hwt γ₁ hγ₁S]
        omega
      rcases simplyLaced_wtPair_mem hsl hmin hn with h | h <;> omega
  let ba : ↥R.posRoots := ⟨β.val + α, hba_mem⟩
  let ga : ↥R.posRoots := ⟨γ₁.val - α, hga_mem⟩
  let Srest : Finset ↥R.posRoots := (S.erase β).erase γ₁
  let M : Multiset ↥R.posRoots := ba ::ₘ ga ::ₘ Srest.val
  have hMcard : M.card = (cascadeSupport R w).card := by
    have hγ₁_in : γ₁ ∈ S.erase β := Finset.mem_erase.mpr ⟨hβγ₁.symm, hγ₁S⟩
    have hc1 : (S.erase β).card + 1 = S.card := Finset.card_erase_add_one hβS
    have hc2 : Srest.card + 1 = (S.erase β).card := Finset.card_erase_add_one hγ₁_in
    simp only [M, Multiset.card_cons]
    change Srest.card + 1 + 1 = _
    omega
  have hMsum : (M.map Subtype.val).sum = twoLamVec R w := by
    have hγ₁_in : γ₁ ∈ S.erase β := Finset.mem_erase.mpr ⟨hβγ₁.symm, hγ₁S⟩
    have hsum_rest : (Srest.val.map Subtype.val).sum + γ₁.val + β.val = twoLamVec R w := by
      change (∑ η ∈ Srest, η.val) + γ₁.val + β.val = twoLamVec R w
      rw [add_comm (∑ η ∈ Srest, η.val), Finset.add_sum_erase _ _ hγ₁_in,
        add_comm _ β.val, Finset.add_sum_erase _ _ hβS, hsum]
    simp only [M, Multiset.map_cons, Multiset.sum_cons, ba, ga]
    rw [← hsum_rest]
    abel
  obtain ⟨_, _, hMorth⟩ := simplyLaced_partition_orthogonal hsl hmin M hMcard hMsum
  have hγ₂_M : γ₂ ∈ M := by
    apply Multiset.mem_cons_of_mem
    apply Multiset.mem_cons_of_mem
    exact Finset.mem_erase.mpr ⟨hγne.symm, Finset.mem_erase.mpr ⟨hβγ₂.symm, hγ₂S⟩⟩
  have hga_M : ga ∈ M := Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have hB_calc : R.B γ₂.val ga.val = -1 := by
    change R.B γ₂.val (γ₁.val - α) = -1
    rw [R.B_sub_right, horth γ₂ hγ₂S γ₁ hγ₁S hγne.symm, hγ₂B]
    omega
  have hne_ga : γ₂ ≠ ga := by
    intro h; rw [h, hsl.B_root_self ga.property] at hB_calc; omega
  have h0 := hMorth γ₂ hγ₂_M ga hga_M hne_ga
  omega

/-- Performing the double-root swap `β ↦ β + α, γ ↦ γ - α` stays inside `minPartSet R w`. -/
theorem simplyLaced_swap_mem {S : Finset ↥R.posRoots} (hS : S ∈ minPartSet R w)
    {α : Fin n → ℤ} (hα : α ∈ R.posRoots) (hα0 : wtPair w α = 0)
    {β γ : ↥R.posRoots} (hβS : β ∈ S) (hγS : γ ∈ S)
    (hβB : R.B β.val α = -1) (hγB : R.B γ.val α = 1) :
    ∃ (hba : β.val + α ∈ R.posRoots) (hga : γ.val - α ∈ R.posRoots),
      let ba : ↥R.posRoots := ⟨β.val + α, hba⟩
      let ga : ↥R.posRoots := ⟨γ.val - α, hga⟩
      let S' : Finset ↥R.posRoots := insert ba (insert ga ((S.erase β).erase γ))
      S' ∈ minPartSet R w ∧
      ba ∉ (S.erase β).erase γ ∧ ga ∉ (S.erase β).erase γ ∧ ba ≠ ga ∧
      R.B ba.val α = 1 ∧ R.B ga.val α = -1 := by
  obtain ⟨hcard, hsum, hwt, horth⟩ := simplyLaced_part_props hsl hmin hS
  have hβγ : β ≠ γ := by intro h; rw [h, hγB] at hβB; omega
  have hba : β.val + α ∈ R.posRoots := hsl.add_mem_of_B_neg_one β.property hα hβB
  have hga : γ.val - α ∈ R.posRoots := by
    rcases hsl.sub_isSignedRoot_of_B_one γ.property hα hγB with hp | hn
    · exact hp
    · exfalso
      have h1 : wtPair w (-(γ.val - α)) = -1 := by
        rw [show -(γ.val - α) = α - γ.val by abel, wtPair_sub, hα0, hwt γ hγS]; omega
      rcases simplyLaced_wtPair_mem hsl hmin hn with h | h <;> omega
  refine ⟨hba, hga, ?_⟩
  dsimp only
  set ba : ↥R.posRoots := ⟨β.val + α, hba⟩
  set ga : ↥R.posRoots := ⟨γ.val - α, hga⟩
  set Srest : Finset ↥R.posRoots := (S.erase β).erase γ
  have hbaB : R.B ba.val α = 1 := by
    change R.B (β.val + α) α = 1
    rw [R.B_add_left, hβB, hsl.B_root_self hα]; omega
  have hgaB : R.B ga.val α = -1 := by
    change R.B (γ.val - α) α = -1
    rw [R.B_sub_left, hγB, hsl.B_root_self hα]; omega
  have hba_ne_ga : ba ≠ ga := by intro h; rw [h, hgaB] at hbaB; omega
  -- Neither ba nor ga lies in Srest (since they have B(·, α) = ±1, while every root in Srest has 0!)
  obtain ⟨_, hceq, hle1⟩ := simplyLaced_part_unique_partner hsl hmin hS hα hα0
  have hrest0 : ∀ η ∈ Srest, R.B η.val α = 0 := by
    intro η hη
    have hηS : η ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hη)
    have hηβ : η ≠ β := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hη)).1
    have hηγ : η ≠ γ := (Finset.mem_erase.mp hη).1
    rcases (simplyLaced_part_unique_partner hsl hmin hS hα hα0).1 η hηS with hneg | h0 | hpos
    · exfalso
      have h2 : 2 ≤ (S.filter (fun δ => R.B δ.val α = -1)).card := by
        have hsub : ({β, η} : Finset ↥R.posRoots) ⊆ S.filter (fun δ => R.B δ.val α = -1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
        calc 2 = ({β, η} : Finset ↥R.posRoots).card := (Finset.card_pair hηβ.symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
    · exact h0
    · exfalso
      have h2 : 2 ≤ (S.filter (fun δ => R.B δ.val α = 1)).card := by
        have hsub : ({γ, η} : Finset ↥R.posRoots) ⊆ S.filter (fun δ => R.B δ.val α = 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
        calc 2 = ({γ, η} : Finset ↥R.posRoots).card := (Finset.card_pair hηγ.symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
  have hba_nmem : ba ∉ Srest := fun h => by have := hrest0 ba h; omega
  have hga_nmem : ga ∉ Srest := fun h => by have := hrest0 ga h; omega
  have hγ_in : γ ∈ S.erase β := Finset.mem_erase.mpr ⟨hβγ.symm, hγS⟩
  have hS'_mem : insert ba (insert ga Srest) ∈ minPartSet R w := by
    rw [minPartSet, partSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hba_ne_ga, hba_nmem]),
        Finset.card_insert_of_notMem hga_nmem]
      have hc1 : (S.erase β).card + 1 = S.card := Finset.card_erase_add_one hβS
      have hc2 : Srest.card + 1 = (S.erase β).card := Finset.card_erase_add_one hγ_in
      omega
    · rw [Finset.sum_insert (by simp [hba_ne_ga, hba_nmem]), Finset.sum_insert hga_nmem]
      have hsum_rest : (∑ η ∈ Srest, η.val) + γ.val + β.val = twoLamVec R w := by
        rw [add_comm (∑ η ∈ Srest, η.val), Finset.add_sum_erase _ _ hγ_in,
          add_comm _ β.val, Finset.add_sum_erase _ _ hβS, hsum]
      change (β.val + α) + ((γ.val - α) + ∑ η ∈ Srest, η.val) = twoLamVec R w
      rw [← hsum_rest]; abel
  exact ⟨hS'_mem, hba_nmem, hga_nmem, hba_ne_ga, hbaB, hgaB⟩

/-! ### Full-`g` cocycle theorem, `U`-invariance, and cascade evaluation -/

/-- Type II cancellation lemma for a fixed `α ∈ Φ⁺`: any sum over `(S, β)` with
`S ∈ minPartSet R w`, `β ∈ S`, `β + α ∈ R.posRoots` whose value depends only on
`insert (β + α) (S.erase β)` vanishes in characteristic two. -/
private theorem simplyLaced_typeII_at_zero {K M : Type} [Field K] [CharP K 2]
    [AddCommGroup M] [Module K M] (α : ↥R.posRoots)
    (val : Finset ↥R.posRoots → ↥R.posRoots → ↥R.posRoots → M)
    (hval : ∀ (S₁ S₂ : Finset ↥R.posRoots) (β₁ β₂ ba₁ ba₂ : ↥R.posRoots),
      insert ba₁ (S₁.erase β₁) = insert ba₂ (S₂.erase β₂) →
      ba₁ ∉ S₁.erase β₁ → ba₂ ∉ S₂.erase β₂ →
      val S₁ β₁ ba₁ = val S₂ β₂ ba₂) :
    (∑ S ∈ minPartSet R w, ∑ β ∈ S,
      if h : β.val + α.val ∈ R.posRoots then val S β ⟨β.val + α.val, h⟩ else 0) = 0 := by
  classical
  by_cases hα0 : wtPair w α.val = 0
  · let Pα : Finset (Finset ↥R.posRoots × ↥R.posRoots) :=
      (minPartSet R w).biUnion fun S =>
        (S.filter fun β => β.val + α.val ∈ R.posRoots).image fun β => (S, β)
    have hsumP :
        (∑ S ∈ minPartSet R w, ∑ β ∈ S,
          if h : β.val + α.val ∈ R.posRoots then val S β ⟨β.val + α.val, h⟩ else 0) =
        ∑ x ∈ Pα,
          if h : x.2.val + α.val ∈ R.posRoots then val x.1 x.2 ⟨x.2.val + α.val, h⟩ else 0 := by
      unfold Pα
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun β _ => by split_ifs <;> rfl
      · intro S₁ _ S₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx2
        exact hne (Prod.mk.inj hEq).1.symm
    rw [hsumP]
    have hdata : ∀ x ∈ Pα, ∃! y, y ∈ Pα ∧ y ≠ x ∧
        ∃ (hba : x.2.val + α.val ∈ R.posRoots) (hga : y.2.val + α.val ∈ R.posRoots),
          y.1 = insert ⟨x.2.val + α.val, hba⟩ (insert y.2 ((x.1.erase x.2).erase ⟨y.2.val + α.val, hga⟩)) ∧
          ⟨y.2.val + α.val, hga⟩ ∈ x.1 ∧
          R.B (y.2.val + α.val) α.val = 1 := by
      intro ⟨S, β⟩ hx
      obtain ⟨S', hS', hx'⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨β', hβ'f, hEq⟩ := Finset.mem_image.mp hx'
      cases hEq
      have hβS : β ∈ S := (Finset.mem_filter.mp hβ'f).1
      have hba : β.val + α.val ∈ R.posRoots := (Finset.mem_filter.mp hβ'f).2
      have hβB : R.B β.val α.val = -1 := hsl.B_eq_neg_one_of_add_mem β.property α.property hba
      obtain ⟨_, hceq, hle1⟩ := simplyLaced_part_unique_partner hsl hmin hS' α.property hα0
      have hpos_card : (S.filter (fun γ => R.B γ.val α.val = 1)).card = 1 := by
        have hge1 : 1 ≤ (S.filter (fun δ => R.B δ.val α.val = -1)).card :=
          Finset.one_le_card.mpr ⟨β, Finset.mem_filter.mpr ⟨hβS, hβB⟩⟩
        omega
      obtain ⟨γ, hγeq⟩ := Finset.card_eq_one.mp hpos_card
      have hγf : γ ∈ S.filter (fun δ => R.B δ.val α.val = 1) := by
        rw [hγeq]; exact Finset.mem_singleton_self γ
      have hγS : γ ∈ S := (Finset.mem_filter.mp hγf).1
      have hγB : R.B γ.val α.val = 1 := (Finset.mem_filter.mp hγf).2
      obtain ⟨hba', hga, hS'_mem, _, _, _, _, _⟩ :=
        simplyLaced_swap_mem hsl hmin hS' α.property hα0 hβS hγS hβB hγB
      let ba : ↥R.posRoots := ⟨β.val + α.val, hba'⟩
      let ga : ↥R.posRoots := ⟨γ.val - α.val, hga⟩
      let S_new : Finset ↥R.posRoots := insert ba (insert ga ((S.erase β).erase γ))
      have hga_add : ga.val + α.val = γ.val := by change γ.val - α.val + α.val = γ.val; abel
      have hga_mem_pos : ga.val + α.val ∈ R.posRoots := hga_add ▸ γ.property
      have hy_mem : (S_new, ga) ∈ Pα := by
        refine Finset.mem_biUnion.mpr ⟨S_new, hS'_mem, Finset.mem_image.mpr ⟨ga, ?_, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hga_mem_pos⟩
      have hβγ : β ≠ γ := by intro h; rw [h, hγB] at hβB; omega
      have hne_ga_β : ga ≠ β := by
        intro h
        have horth := (simplyLaced_part_props hsl hmin hS').2.2.2 β hβS γ hγS hβγ
        have h1 : R.B β.val ga.val = 1 := by
          change R.B β.val (γ.val - α.val) = 1
          rw [R.B_sub_right, horth, hβB]; omega
        rw [h, hsl.B_root_self β.property] at h1; omega
      refine ⟨(S_new, ga), ⟨hy_mem, fun he => hne_ga_β (Prod.mk.inj he).2, hba', hga_mem_pos, ?_, ?_, ?_⟩, ?_⟩
      · have hγ_eq : (⟨ga.val + α.val, hga_mem_pos⟩ : ↥R.posRoots) = γ := Subtype.ext hga_add
        rw [hγ_eq]
      · have hγ_eq : (⟨ga.val + α.val, hga_mem_pos⟩ : ↥R.posRoots) = γ := Subtype.ext hga_add
        rwa [hγ_eq]
      · rw [hga_add]; exact hγB
      · rintro ⟨S₂, δ₂⟩ ⟨_, _, _, hga₂, hS₂eq, hγ₂S, hγ₂B⟩
        have hγ₂_mem : (⟨δ₂.val + α.val, hga₂⟩ : ↥R.posRoots) ∈ S.filter (fun δ => R.B δ.val α.val = 1) :=
          Finset.mem_filter.mpr ⟨hγ₂S, hγ₂B⟩
        rw [hγeq, Finset.mem_singleton] at hγ₂_mem
        have hδ₂_eq : δ₂ = ga := by
          apply Subtype.ext
          have := congrArg Subtype.val hγ₂_mem
          change δ₂.val + α.val = γ.val at this
          change δ₂.val = γ.val - α.val
          rw [← this]; abel
        subst hδ₂_eq
        refine Prod.ext ?_ rfl
        rw [hS₂eq]
        have hγ_eq : (⟨ga.val + α.val, hga₂⟩ : ↥R.posRoots) = γ := Subtype.ext hga_add
        rw [hγ_eq]
    let σ : Finset ↥R.posRoots × ↥R.posRoots → Finset ↥R.posRoots × ↥R.posRoots := fun x =>
      if hx : x ∈ Pα then (hdata x hx).choose else x
    have hσ_eq : ∀ x (hx : x ∈ Pα), σ x = (hdata x hx).choose := fun x hx => dite_eq_left hx
    have hσ_mem : ∀ x ∈ Pα, σ x ∈ Pα := fun x hx => by
      rw [hσ_eq x hx]; exact (hdata x hx).choose_spec.1.1
    have hσ_ne : ∀ x ∈ Pα, σ x ≠ x := fun x hx => by
      rw [hσ_eq x hx]; exact (hdata x hx).choose_spec.1.2.1
    have hσ_inv : ∀ x ∈ Pα, σ (σ x) = x := by
      intro x hx
      rw [hσ_eq x hx]
      set y := (hdata x hx).choose with hy_def
      have hspec : y ∈ Pα ∧ y ≠ x ∧
          ∃ (hba : x.2.val + α.val ∈ R.posRoots) (hga : y.2.val + α.val ∈ R.posRoots),
            y.1 = insert ⟨x.2.val + α.val, hba⟩ (insert y.2 ((x.1.erase x.2).erase ⟨y.2.val + α.val, hga⟩)) ∧
            ⟨y.2.val + α.val, hga⟩ ∈ x.1 ∧ R.B (y.2.val + α.val) α.val = 1 :=
        (hdata x hx).choose_spec.1
      obtain ⟨hyP, hy_ne, hba, hga, hy1, hγS, hγB⟩ := hspec
      have hS_mem : x.1 ∈ minPartSet R w := by
        obtain ⟨S', hS', hx'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx'
        exact (Prod.mk.inj hEq).1 ▸ hS'
      have hx2S : x.2 ∈ x.1 := by
        obtain ⟨S', _, hx'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨β', hβ'f, hEq⟩ := Finset.mem_image.mp hx'
        have h1 := (Prod.mk.inj hEq).1; have h2 := (Prod.mk.inj hEq).2
        rw [← h1, ← h2]; exact (Finset.mem_filter.mp hβ'f).1
      have hβB : R.B x.2.val α.val = -1 :=
        hsl.B_eq_neg_one_of_add_mem x.2.property α.property hba
      let γ : ↥R.posRoots := ⟨y.2.val + α.val, hga⟩
      obtain ⟨hba', hga', _, hba_nmem, hga_nmem, hba_ne_ga, hbaB, _⟩ :=
        simplyLaced_swap_mem hsl hmin hS_mem α.property hα0 hx2S hγS hβB hγB
      have hga'_eq : (⟨γ.val - α.val, hga'⟩ : ↥R.posRoots) = y.2 :=
        Subtype.ext (by change y.2.val + α.val - α.val = y.2.val; abel)
      have hy2_nmem : y.2 ∉ (x.1.erase x.2).erase γ := hga'_eq ▸ hga_nmem
      have hba_ne_y2 : (⟨x.2.val + α.val, hba⟩ : ↥R.posRoots) ≠ y.2 := hga'_eq ▸ hba_ne_ga
      have hba_in_y : (⟨x.2.val + α.val, hba⟩ : ↥R.posRoots) ∈ y.1 := by
        rw [hy1]; exact Finset.mem_insert_self _ _
      have hrest_eq : (y.1.erase y.2).erase ⟨x.2.val + α.val, hba⟩ = (x.1.erase x.2).erase γ := by
        rw [hy1, Finset.erase_insert_of_ne hba_ne_y2, Finset.erase_insert hy2_nmem,
          Finset.erase_insert hba_nmem]
      have hx1_eq : x.1 = insert γ (insert x.2 ((y.1.erase y.2).erase ⟨x.2.val + α.val, hba⟩)) := by
        rw [hrest_eq]
        have hβγ : x.2 ≠ γ := by
          intro h; have h1 : R.B γ.val α.val = 1 := hγB; rw [← h, hβB] at h1; omega
        rw [Finset.insert_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hβγ.symm, hγS⟩),
          Finset.insert_erase hx2S]
      have huniq := (hdata y hyP).choose_spec.2 x ⟨hx, hy_ne.symm, hga, hba, hx1_eq, hba_in_y, hbaB⟩
      rw [hσ_eq y hyP]
      exact huniq.symm
    have hσ_val : ∀ x ∈ Pα,
        (if h : (σ x).2.val + α.val ∈ R.posRoots then val (σ x).1 (σ x).2 ⟨(σ x).2.val + α.val, h⟩ else 0) =
        (if h : x.2.val + α.val ∈ R.posRoots then val x.1 x.2 ⟨x.2.val + α.val, h⟩ else 0) := by
      intro x hx
      rw [hσ_eq x hx]
      set y := (hdata x hx).choose with hy_def
      have hspec : y ∈ Pα ∧ y ≠ x ∧
          ∃ (hba : x.2.val + α.val ∈ R.posRoots) (hga : y.2.val + α.val ∈ R.posRoots),
            y.1 = insert ⟨x.2.val + α.val, hba⟩ (insert y.2 ((x.1.erase x.2).erase ⟨y.2.val + α.val, hga⟩)) ∧
            ⟨y.2.val + α.val, hga⟩ ∈ x.1 ∧ R.B (y.2.val + α.val) α.val = 1 :=
        (hdata x hx).choose_spec.1
      obtain ⟨_, _, hba, hga, hy1, hγS, hγB⟩ := hspec
      rw [dite_eq_left hga, dite_eq_left hba]
      let ba : ↥R.posRoots := ⟨x.2.val + α.val, hba⟩
      let γ : ↥R.posRoots := ⟨y.2.val + α.val, hga⟩
      have hS_mem : x.1 ∈ minPartSet R w := by
        obtain ⟨S', hS', hx'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx'
        exact (Prod.mk.inj hEq).1 ▸ hS'
      have hx2S : x.2 ∈ x.1 := by
        obtain ⟨S', _, hx'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨β', hβ'f, hEq⟩ := Finset.mem_image.mp hx'
        have h1 := (Prod.mk.inj hEq).1; have h2 := (Prod.mk.inj hEq).2
        rw [← h1, ← h2]; exact (Finset.mem_filter.mp hβ'f).1
      have hβB : R.B x.2.val α.val = -1 :=
        hsl.B_eq_neg_one_of_add_mem x.2.property α.property hba
      have hβγ : x.2 ≠ γ := by
        intro h; have h1 : R.B γ.val α.val = 1 := hγB; rw [← h, hβB] at h1; omega
      obtain ⟨_, hga', _, _, hga_nmem, hba_ne_ga, _, _⟩ :=
        simplyLaced_swap_mem hsl hmin hS_mem α.property hα0 hx2S hγS hβB hγB
      have hga'_eq : (⟨γ.val - α.val, hga'⟩ : ↥R.posRoots) = y.2 :=
        Subtype.ext (by change y.2.val + α.val - α.val = y.2.val; abel)
      have hy2_nmem : y.2 ∉ (x.1.erase x.2).erase γ := hga'_eq ▸ hga_nmem
      have hba_ne_y2 : ba ≠ y.2 := hga'_eq ▸ hba_ne_ga
      have hγ_nmem_y : γ ∉ y.1.erase y.2 := by
        rw [hy1, Finset.erase_insert_of_ne hba_ne_y2, Finset.erase_insert hy2_nmem]
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        refine ⟨?_, fun h => h.1 rfl⟩
        intro hEq
        have horth := (simplyLaced_part_props hsl hmin hS_mem).2.2.2 x.2 hx2S γ hγS hβγ
        have h1 : R.B γ.val ba.val = 1 := by
          change R.B γ.val (x.2.val + α.val) = 1
          rw [B_add_right, R.B_symm γ.val x.2.val, horth, hγB]; omega
        rw [← hEq, hsl.B_root_self γ.property] at h1; omega
      have hba_nmem_x : ba ∉ x.1.erase x.2 := by
        intro hmem
        have hbaS : ba ∈ x.1 := Finset.mem_of_mem_erase hmem
        have hne_ba : ba ≠ x.2 := (Finset.mem_erase.mp hmem).1
        have horth := (simplyLaced_part_props hsl hmin hS_mem).2.2.2 ba hbaS x.2 hx2S hne_ba
        have h1 : R.B ba.val x.2.val = 1 := by
          change R.B (x.2.val + α.val) x.2.val = 1
          rw [R.B_add_left, hsl.B_root_self x.2.property, R.B_symm, hβB]; omega
        omega
      have hset_eq : insert γ (y.1.erase y.2) = insert ba (x.1.erase x.2) := by
        rw [hy1, Finset.erase_insert_of_ne hba_ne_y2, Finset.erase_insert hy2_nmem,
          Finset.insert_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hβγ.symm, hγS⟩)]
      exact hval y.1 x.1 y.2 x.2 γ ba hset_eq hγ_nmem_y hba_nmem_x
    exact sum_eq_zero_of_involution (K := K) _ σ hσ_mem hσ_inv hσ_ne hσ_val
  · have hα1 : wtPair w α.val = 1 := (simplyLaced_wtPair_mem hsl hmin α.property).resolve_left hα0
    refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun β hβ => ?_
    rw [dite_eq_right]
    intro hba
    have h2 : wtPair w (β.val + α.val) = 2 := by
      rw [wtPair_add, (simplyLaced_part_props hsl hmin hS).2.2.1 β hβ, hα1]
      norm_num
    rcases simplyLaced_wtPair_mem hsl hmin hba with h | h <;> omega

/-- Type II (`posVar α`) cancellation in `chevDer (partPoly)`. -/
private theorem simplyLaced_typeII_zero {K : Type} [Field K] [CharP K 2] :
    (∑ S ∈ minPartSet R w, ∑ α : ↥R.posRoots, ∑ β ∈ S,
      if h : β.val + α.val ∈ R.posRoots then
        posVar R K α * ((∏ η ∈ S.erase β, negVar R K η) * negVar R K ⟨β.val + α.val, h⟩)
      else 0) = 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ => ?_
  exact simplyLaced_typeII_at_zero hsl hmin (K := K) α
    (fun S β ba => posVar R K α * ((∏ η ∈ S.erase β, negVar R K η) * negVar R K ba))
    (fun S₁ S₂ β₁ β₂ ba₁ ba₂ hset hn1 hn2 => by
      congr 1
      rw [mul_comm _ (negVar R K ba₁), ← Finset.prod_insert hn1,
        mul_comm _ (negVar R K ba₂), ← Finset.prod_insert hn2, hset])

/-- Type I (`negSplits`) cancellation in `chevDer (partPoly)`. -/
private theorem simplyLaced_typeI_zero {K : Type} [Field K] [CharP K 2] :
    (∑ S ∈ minPartSet R w, ∑ β ∈ S, ∑ p ∈ negSplits R β,
      (∏ η ∈ S.erase β, negVar R K η) * ∏ γ ∈ p, negVar R K γ) = 0 := by
  classical
  let T : Finset (Finset ↥R.posRoots × ↥R.posRoots × Finset ↥R.posRoots) :=
    (minPartSet R w).biUnion fun S =>
      S.biUnion fun β =>
        (negSplits R β).image fun p => (S, β, p)
  have hsumT :
      (∑ S ∈ minPartSet R w, ∑ β ∈ S, ∑ p ∈ negSplits R β,
        (∏ η ∈ S.erase β, negVar R K η) * ∏ γ ∈ p, negVar R K γ) =
      ∑ t ∈ T, (∏ η ∈ t.1.erase t.2.1, negVar R K η) * ∏ γ ∈ t.2.2, negVar R K γ := by
    unfold T
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_image]
        intro p₁ _ p₂ _ heq; exact (Prod.mk.inj (Prod.mk.inj heq).2).2
      · intro β₁ _ β₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx2
        exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, hx1'⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨_, _, hx2'⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1'
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx2'
      exact hne (Prod.mk.inj hEq).1.symm
  rw [hsumT]
  have hsplit_pair : ∀ (β : ↥R.posRoots), wtPair w β.val = 1 → ∀ p ∈ negSplits R β,
      ∃ (α δ : ↥R.posRoots), α ≠ δ ∧ p = {α, δ} ∧ α.val + δ.val = β.val ∧
        wtPair w α.val = 0 ∧ wtPair w δ.val = 1 ∧ R.B β.val α.val = 1 := by
    intro β hβ1 p hp
    have hcard : p.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
    have hsum : (∑ γ ∈ p, γ.val) = β.val := (Finset.mem_filter.mp hp).2.1
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.sum_pair hxy] at hsum
    have hwt_sum : wtPair w x.val + wtPair w y.val = 1 := by
      rw [← wtPair_add, hsum, hβ1]
    rcases simplyLaced_wtPair_mem hsl hmin x.property with hx0 | hx1 <;>
    rcases simplyLaced_wtPair_mem hsl hmin y.property with hy0 | hy1
    · omega
    · refine ⟨x, y, hxy, rfl, hsum, hx0, hy1, ?_⟩
      rw [← hsum, R.B_add_left, hsl.B_root_self x.property, R.B_symm,
        hsl.B_eq_neg_one_of_add_mem x.property y.property (hsum ▸ β.property)]
      omega
    · refine ⟨y, x, hxy.symm, Finset.pair_comm x y, add_comm x.val y.val ▸ hsum, hy0, hx1, ?_⟩
      rw [← hsum, R.B_add_left, hsl.B_root_self y.property,
        hsl.B_eq_neg_one_of_add_mem x.property y.property (hsum ▸ β.property)]
      omega
    · omega
  have hT_mem : ∀ t, t ∈ T ↔ t.1 ∈ minPartSet R w ∧ t.2.1 ∈ t.1 ∧ t.2.2 ∈ negSplits R t.2.1 := by
    intro ⟨S, β, p⟩
    simp only [T, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨S', hS', β', hβ', p', hp', hEq⟩
      cases hEq; exact ⟨hS', hβ', hp'⟩
    · rintro ⟨hS, hβ, hp⟩
      exact ⟨S, hS, β, hβ, p, hp, rfl⟩
  have hTdata : ∀ t ∈ T, ∃! t', t' ∈ T ∧ t' ≠ t ∧
      ∃ (α δ η : ↥R.posRoots),
        α ≠ δ ∧ α ≠ η ∧ t.2.2 = {α, δ} ∧ t'.2.2 = {α, η} ∧
        wtPair w α.val = 0 ∧ η ∈ t.1 ∧ R.B η.val α.val = -1 ∧
        t'.2.1.val = η.val + α.val ∧
        t'.1 = insert t'.2.1 (insert δ ((t.1.erase t.2.1).erase η)) := by
    intro ⟨S, β, p⟩ ht
    obtain ⟨hS, hβS, hp⟩ := (hT_mem _).mp ht
    have hβ1 := (simplyLaced_part_props hsl hmin hS).2.2.1 β hβS
    obtain ⟨α, δ, hαδ, rfl, hsumαδ, hα0, hδ1, hβB⟩ := hsplit_pair β hβ1 p hp
    obtain ⟨_, hceq, hle1⟩ := simplyLaced_part_unique_partner hsl hmin hS α.property hα0
    have hneg_card : (S.filter (fun η => R.B η.val α.val = -1)).card = 1 := by
      have hge1 : 1 ≤ (S.filter (fun ζ => R.B ζ.val α.val = 1)).card :=
        Finset.one_le_card.mpr ⟨β, Finset.mem_filter.mpr ⟨hβS, hβB⟩⟩
      change (S.filter (fun ζ => R.B ζ.val α.val = -1)).card =
        (S.filter (fun ζ => R.B ζ.val α.val = 1)).card at hceq
      change (S.filter (fun ζ => R.B ζ.val α.val = -1)).card ≤ 1 at hle1
      change (S.filter (fun ζ => R.B ζ.val α.val = -1)).card = 1
      omega
    obtain ⟨η, hηeq⟩ := Finset.card_eq_one.mp hneg_card
    have hηf : η ∈ S.filter (fun ζ => R.B ζ.val α.val = -1) := by
      rw [hηeq]; exact Finset.mem_singleton_self η
    have hηS : η ∈ S := (Finset.mem_filter.mp hηf).1
    have hηB : R.B η.val α.val = -1 := (Finset.mem_filter.mp hηf).2
    obtain ⟨hηa, hβa, hS'_mem, _, _, _, _, _⟩ :=
      simplyLaced_swap_mem hsl hmin hS α.property hα0 hηS hβS hηB hβB
    let ηa : ↥R.posRoots := ⟨η.val + α.val, hηa⟩
    have hδ_eq : δ = ⟨β.val - α.val, hβa⟩ := by
      apply Subtype.ext; change δ.val = β.val - α.val; rw [← hsumαδ]; abel
    let S' : Finset ↥R.posRoots := insert ηa (insert δ ((S.erase β).erase η))
    have hS'_eq : S' = insert ηa (insert ⟨β.val - α.val, hβa⟩ ((S.erase η).erase β)) := by
      simp only [S', hδ_eq, Finset.erase_right_comm]
    have hS'_in : S' ∈ minPartSet R w := hS'_eq ▸ hS'_mem
    have hαη : α ≠ η := by
      intro h; have := (simplyLaced_part_props hsl hmin hS).2.2.1 η hηS
      rw [← h, hα0] at this; omega
    have hp'_mem : ({α, η} : Finset ↥R.posRoots) ∈ negSplits R ηa := by
      rw [negSplits, Finset.mem_filter]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hαη⟩, ?_, ?_⟩
      · rw [Finset.sum_pair hαη]; change α.val + η.val = η.val + α.val; abel
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hsl.not_isSignedRoot_sub_of_add_mem x.property y.property (add_comm y.val x.val ▸ hηa)
        · exact hsl.not_isSignedRoot_sub_of_add_mem x.property y.property hηa
        · exact (hxy rfl).elim
    have ht'_mem : (S', ηa, ({α, η} : Finset ↥R.posRoots)) ∈ T :=
      (hT_mem _).mpr ⟨hS'_in, Finset.mem_insert_self _ _, hp'_mem⟩
    have hηβ : η ≠ β := by intro h; rw [h, hβB] at hηB; omega
    have hηa_ne_β : ηa ≠ β := by
      intro h
      have horth := (simplyLaced_part_props hsl hmin hS).2.2.2 η hηS β hβS hηβ
      have h1 : R.B ηa.val η.val = 1 := by
        change R.B (η.val + α.val) η.val = 1
        rw [R.B_add_left, hsl.B_root_self η.property, R.B_symm, hηB]; omega
      rw [h, R.B_symm, horth] at h1; omega
    refine ⟨(S', ηa, {α, η}),
      ⟨ht'_mem, fun h => hηa_ne_β (Prod.mk.inj (Prod.mk.inj h).2).1,
       α, δ, η, hαδ, hαη, rfl, rfl, hα0, hηS, hηB, rfl, rfl⟩, ?_⟩
    rintro ⟨S₂, β₂, p₂⟩ ⟨_, _, α₂, δ₂, η₂, hα₂δ₂, _, hp_eq, hp₂_eq, hα₂0, hη₂S, hη₂B, hβ₂_val, hS₂_eq⟩
    change ({α, δ} : Finset ↥R.posRoots) = {α₂, δ₂} at hp_eq
    have hα₂_mem : α₂ ∈ ({α, δ} : Finset ↥R.posRoots) := by
      rw [hp_eq]; exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα₂_mem
    have hα₂_eq : α₂ = α := by
      rcases hα₂_mem with rfl | rfl
      · rfl
      · exfalso; omega
    have hδ₂_eq : δ₂ = δ := by
      have hmem : δ₂ ∈ ({α, δ} : Finset ↥R.posRoots) := by
        rw [hp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left (by rw [← hα₂_eq]; exact hα₂δ₂.symm)
    have hη₂_eq : η₂ = η := by
      have hmem : η₂ ∈ S.filter (fun ζ => R.B ζ.val α.val = -1) :=
        Finset.mem_filter.mpr ⟨hη₂S, by rw [← hα₂_eq]; exact hη₂B⟩
      rwa [hηeq, Finset.mem_singleton] at hmem
    have hβ₂_eq : β₂ = ηa := Subtype.ext (by rw [hβ₂_val, hη₂_eq, hα₂_eq])
    refine Prod.ext (by rw [hS₂_eq, hβ₂_eq, hδ₂_eq, hη₂_eq])
      (Prod.ext hβ₂_eq (by rw [hp₂_eq, hα₂_eq, hη₂_eq]))
  let τ : Finset ↥R.posRoots × ↥R.posRoots × Finset ↥R.posRoots →
      Finset ↥R.posRoots × ↥R.posRoots × Finset ↥R.posRoots := fun t =>
    if ht : t ∈ T then (hTdata t ht).choose else t
  have hτ_eq : ∀ t (ht : t ∈ T), τ t = (hTdata t ht).choose := fun t ht => dite_eq_left ht
  have hτ_mem : ∀ t ∈ T, τ t ∈ T := fun t ht => by
    rw [hτ_eq t ht]; exact (hTdata t ht).choose_spec.1.1
  have hτ_ne : ∀ t ∈ T, τ t ≠ t := fun t ht => by
    rw [hτ_eq t ht]; exact (hTdata t ht).choose_spec.1.2.1
  have hτ_inv : ∀ t ∈ T, τ (τ t) = t := by
    intro t ht
    rw [hτ_eq t ht]
    set t' := (hTdata t ht).choose with ht'_def
    have hspec : t' ∈ T ∧ t' ≠ t ∧
        ∃ (α δ η : ↥R.posRoots),
          α ≠ δ ∧ α ≠ η ∧ t.2.2 = {α, δ} ∧ t'.2.2 = {α, η} ∧
          wtPair w α.val = 0 ∧ η ∈ t.1 ∧ R.B η.val α.val = -1 ∧
          t'.2.1.val = η.val + α.val ∧
          t'.1 = insert t'.2.1 (insert δ ((t.1.erase t.2.1).erase η)) :=
      (hTdata t ht).choose_spec.1
    obtain ⟨ht'T, ht'_ne, α, δ, η, hαδ, hαη, hp, hp', hα0, hηS, hηB, hβ'val, hS'eq⟩ := hspec
    obtain ⟨hS, hβS, hp_neg⟩ := (hT_mem t).mp ht
    have hsumαδ : α.val + δ.val = t.2.1.val := by
      have hs := (Finset.mem_filter.mp hp_neg).2.1
      rw [hp, Finset.sum_pair hαδ] at hs; exact hs
    have hβB : R.B t.2.1.val α.val = 1 := by
      rw [← hsumαδ, R.B_add_left, hsl.B_root_self α.property, R.B_symm,
        hsl.B_eq_neg_one_of_add_mem α.property δ.property (hsumαδ ▸ t.2.1.property)]
      omega
    have hδB : R.B δ.val α.val = -1 := by
      have hδsub : δ.val = t.2.1.val - α.val := by rw [← hsumαδ]; abel
      rw [hδsub, R.B_sub_left, hβB, hsl.B_root_self α.property]; omega
    have hηβ : η ≠ t.2.1 := by intro h; rw [h, hβB] at hηB; omega
    obtain ⟨hηa, hβa, _, hηa_nmem, hβa_nmem, hηa_ne_βa, _, _⟩ :=
      simplyLaced_swap_mem hsl hmin hS α.property hα0 hηS hβS hηB hβB
    have hδ_eq : δ = ⟨t.2.1.val - α.val, hβa⟩ := Subtype.ext (by change δ.val = t.2.1.val - α.val; rw [← hsumαδ]; abel)
    have hβ'_eq : t'.2.1 = ⟨η.val + α.val, hηa⟩ := Subtype.ext hβ'val
    have hβ'_ne_δ : t'.2.1 ≠ δ := by rw [hβ'_eq, hδ_eq]; exact hηa_ne_βa
    have hβ'_nmem : t'.2.1 ∉ (t.1.erase t.2.1).erase η := by
      rw [hβ'_eq, Finset.erase_right_comm]; exact hηa_nmem
    have hδ_nmem : δ ∉ (t.1.erase t.2.1).erase η := by
      rw [hδ_eq, Finset.erase_right_comm]; exact hβa_nmem
    have hδ_in_S' : δ ∈ t'.1 := by
      rw [hS'eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hrest_eq : (t'.1.erase t'.2.1).erase δ = (t.1.erase t.2.1).erase η := by
      rw [hS'eq, Finset.erase_insert (by simp [hβ'_ne_δ, hβ'_nmem]), Finset.erase_insert hδ_nmem]
    have ht1_eq : t.1 = insert t.2.1 (insert η ((t'.1.erase t'.2.1).erase δ)) := by
      rw [hrest_eq, Finset.insert_erase (Finset.mem_erase.mpr ⟨hηβ, hηS⟩), Finset.insert_erase hβS]
    have huniq := (hTdata t' ht'T).choose_spec.2 t
      ⟨ht, ht'_ne.symm, α, η, δ, hαη, hαδ, hp', hp, hα0, hδ_in_S', hδB,
       by rw [← hsumαδ]; abel, ht1_eq⟩
    rw [hτ_eq t' ht'T]
    exact huniq.symm
  have hτ_val : ∀ t ∈ T,
      (∏ ζ ∈ (τ t).1.erase (τ t).2.1, negVar R K ζ) * ∏ γ ∈ (τ t).2.2, negVar R K γ =
      (∏ ζ ∈ t.1.erase t.2.1, negVar R K ζ) * ∏ γ ∈ t.2.2, negVar R K γ := by
    intro t ht
    rw [hτ_eq t ht]
    set t' := (hTdata t ht).choose with ht'_def
    have hspec : t' ∈ T ∧ t' ≠ t ∧
        ∃ (α δ η : ↥R.posRoots),
          α ≠ δ ∧ α ≠ η ∧ t.2.2 = {α, δ} ∧ t'.2.2 = {α, η} ∧
          wtPair w α.val = 0 ∧ η ∈ t.1 ∧ R.B η.val α.val = -1 ∧
          t'.2.1.val = η.val + α.val ∧
          t'.1 = insert t'.2.1 (insert δ ((t.1.erase t.2.1).erase η)) :=
      (hTdata t ht).choose_spec.1
    obtain ⟨_, _, α, δ, η, hαδ, hαη, hp, hp', hα0, hηS, hηB, hβ'val, hS'eq⟩ := hspec
    obtain ⟨hS, hβS, hp_neg⟩ := (hT_mem t).mp ht
    have hsumαδ : α.val + δ.val = t.2.1.val := by
      have hs := (Finset.mem_filter.mp hp_neg).2.1
      rw [hp, Finset.sum_pair hαδ] at hs; exact hs
    have hβB : R.B t.2.1.val α.val = 1 := by
      rw [← hsumαδ, R.B_add_left, hsl.B_root_self α.property, R.B_symm,
        hsl.B_eq_neg_one_of_add_mem α.property δ.property (hsumαδ ▸ t.2.1.property)]
      omega
    have hηβ : η ≠ t.2.1 := by intro h; rw [h, hβB] at hηB; omega
    obtain ⟨hηa, hβa, _, hηa_nmem, hβa_nmem, hηa_ne_βa, _, _⟩ :=
      simplyLaced_swap_mem hsl hmin hS α.property hα0 hηS hβS hηB hβB
    have hδ_eq : δ = ⟨t.2.1.val - α.val, hβa⟩ := Subtype.ext (by change δ.val = t.2.1.val - α.val; rw [← hsumαδ]; abel)
    have hβ'_eq : t'.2.1 = ⟨η.val + α.val, hηa⟩ := Subtype.ext hβ'val
    have hβ'_ne_δ : t'.2.1 ≠ δ := by rw [hβ'_eq, hδ_eq]; exact hηa_ne_βa
    have hβ'_nmem : t'.2.1 ∉ (t.1.erase t.2.1).erase η := by
      rw [hβ'_eq, Finset.erase_right_comm]; exact hηa_nmem
    have hδ_nmem : δ ∉ (t.1.erase t.2.1).erase η := by
      rw [hδ_eq, Finset.erase_right_comm]; exact hβa_nmem
    have hS'_er : t'.1.erase t'.2.1 = insert δ ((t.1.erase t.2.1).erase η) := by
      rw [hS'eq, Finset.erase_insert (by simp [hβ'_ne_δ, hβ'_nmem])]
    rw [hS'_er, Finset.prod_insert hδ_nmem, hp', Finset.prod_pair hαη,
      hp, Finset.prod_pair hαδ,
      ← Finset.mul_prod_erase (t.1.erase t.2.1) _ (Finset.mem_erase.mpr ⟨hηβ, hηS⟩)]
    ring
  exact sum_eq_zero_of_involution (K := K) _ τ hτ_mem hτ_inv hτ_ne hτ_val

/-- **Full-`g` Chevalley Cocycle Theorem (`degrees.tex` L387–411):**
For EVERY simply laced Cartan system `R` and self-dual minuscule weight `w`, the partition
polynomial `partPoly R K (minPartSet R w)` is a cocycle (`chevDer = 0`) on the full
char-2 Chevalley restricted Lie algebra `g`, and hence also a cocycle (`borelDer = 0`) on `B₁⁻`. -/
theorem simplyLaced_partPoly_cocycle {K : Type} [Field K] [CharP K 2] :
    chevDer R K (partPoly R K (minPartSet R w)) = 0 := by
  classical
  unfold partPoly
  rw [map_sum]
  have hexp : ∀ S ∈ minPartSet R w,
      chevDer R K (∏ β ∈ S, negVar R K β) =
        (∑ β ∈ S, ∑ p ∈ negSplits R β,
          (∏ η ∈ S.erase β, negVar R K η) * ∏ γ ∈ p, negVar R K γ) +
        (∑ α : ↥R.posRoots, ∑ β ∈ S,
          if h : β.val + α.val ∈ R.posRoots then
            posVar R K α * ((∏ η ∈ S.erase β, negVar R K η) * negVar R K ⟨β.val + α.val, h⟩)
          else 0) := by
    intro S hS
    obtain ⟨_, hsumS, _, _⟩ := simplyLaced_part_props hsl hmin hS
    rw [chevDer_prod]
    simp_rw [chevDer_negVar, mul_add, Finset.sum_add_distrib]
    have htoral0 :
        ∑ β ∈ S, (∏ η ∈ S.erase β, negVar R K η) *
          (∑ i : Fin n, ((cartanPair R.C β.val (unitVec i) : ℤ) : K) •
            (toralVar R K i * negVar R K β)) = 0 := by
      have hrewrite : ∀ β ∈ S,
          (∏ η ∈ S.erase β, negVar R K η) *
            (∑ i : Fin n, ((cartanPair R.C β.val (unitVec i) : ℤ) : K) •
              (toralVar R K i * negVar R K β)) =
          ∑ i : Fin n, ((cartanPair R.C β.val (unitVec i) : ℤ) : K) •
            (toralVar R K i * ∏ η ∈ S, negVar R K η) := by
        intro β hβ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul_comm]
        congr 1
        rw [← Finset.mul_prod_erase _ _ hβ]
        ring
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_smul]
      have hcast : (∑ β ∈ S, ((cartanPair R.C β.val (unitVec i) : ℤ) : K)) = 0 := by
        rw [← Int.cast_sum, ← cartanPair_sum_left, hsumS,
          simplyLaced_cartanPair_twoLam_unitVec hsl hmin i]
        push_cast
        rw [CharTwo.two_eq_zero, zero_mul]
      rw [hcast, zero_smul]
    rw [htoral0, zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun β _ => by rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      by_cases hba : β.val + α.val ∈ R.posRoots
      · rw [dite_eq_left hba]
        have hno2 : ¬ IsSignedRoot R (β.val + (2 : ℤ) • α.val) :=
          hsl.not_isSignedRoot_add_smul β.property α.property (by omega)
            (by rw [hsl.B_eq_neg_one_of_add_mem β.property α.property hba])
        rw [Finset.sum_eq_single ⟨β.val + α.val, hba⟩]
        · rw [ite_eq_left ⟨rfl, hno2⟩]; ring
        · intro γ _ hγ
          rw [ite_eq_right (fun hc => hγ (Subtype.ext hc.1)), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [dite_eq_right hba]
        refine Finset.sum_eq_zero fun γ _ => ?_
        have hnc : ¬ (γ.val = β.val + α.val ∧ ¬ IsSignedRoot R (β.val + (2 : ℤ) • α.val)) :=
          fun hc => hba (hc.1 ▸ γ.property)
        rw [ite_eq_right hnc, mul_zero]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
  rw [simplyLaced_typeI_zero hsl hmin, simplyLaced_typeII_zero hsl hmin, add_zero]

/-- Restriction to `B₁⁻`: `partPolyBorel` is a cocycle for `borelDer`. -/
theorem simplyLaced_partPoly_borel_cocycle {K : Type} [Field K] [CharP K 2] :
    borelDer R K (partPolyBorel R K (minPartSet R w)) = 0 :=
  borelDer_eq_zero_of_chevDer R K (by rw [ofBorel_partPolyBorel]; exact simplyLaced_partPoly_cocycle hsl hmin)

/-- **`U`-Invariance Theorem:** for every positive root `α` and every `t : K`, the root-group
action `posRootAction R K α t` fixes `partPolyQB R K (minPartSet R w)`. -/
theorem simplyLaced_partPoly_U_invariant {K : Type} [Field K] [CharP K 2]
    (α : ↥R.posRoots) (t : K) :
    posRootAction R K α t (partPolyQB R K (minPartSet R w)) =
      partPolyQB R K (minPartSet R w) := by
  classical
  unfold partPolyQB
  rw [map_sum]
  have hterm : ∀ S ∈ minPartSet R w,
      posRootAction R K α t (∏ β ∈ S, X β) =
        (∏ β ∈ S, X β) +
        (∑ β ∈ S, if h : β.val + α.val ∈ R.posRoots then
          C t * ((∏ η ∈ S.erase β, X η) * X ⟨β.val + α.val, h⟩) else 0) := by
    intro S hS
    rw [map_prod]
    have hstr : ∀ β ∈ S,
        (β.val + α.val ∉ R.posRoots → stringUp R α β = 0) ∧
        (β.val + α.val ∈ R.posRoots → stringUp R α β = 1) := by
      intro β _
      have hBge : -1 ≤ R.B β.val α.val := by
        by_cases heq : β.val = α.val
        · rw [heq, hsl.B_root_self α.property]; omega
        · rcases hsl.B_root_bounds β.property α.property heq with h | h | h <;> omega
      have h2 : β.val + (2 : ℤ) • α.val ∉ R.posRoots := fun hm =>
        hsl.not_isSignedRoot_add_smul β.property α.property (by omega) hBge (Or.inl hm)
      have h3 : β.val + (3 : ℤ) • α.val ∉ R.posRoots := fun hm =>
        hsl.not_isSignedRoot_add_smul β.property α.property (by omega) hBge (Or.inl hm)
      exact ⟨fun h1 => stringUp_eq_zero R h1 h2 h3, fun h1 => stringUp_eq_one R h1 h2 h3⟩
    by_cases hex : ∃ β ∈ S, β.val + α.val ∈ R.posRoots
    · obtain ⟨β, hβS, hba⟩ := hex
      have hα0 : wtPair w α.val = 0 := by
        rcases simplyLaced_wtPair_mem hsl hmin α.property with h0 | h1
        · exact h0
        · exfalso
          have h2 : wtPair w (β.val + α.val) = 2 := by
            rw [wtPair_add, (simplyLaced_part_props hsl hmin hS).2.2.1 β hβS, h1]
            norm_num
          rcases simplyLaced_wtPair_mem hsl hmin hba with h | h <;> omega
      have huniq : ∀ η ∈ S, η ≠ β → η.val + α.val ∉ R.posRoots := by
        intro η hηS hηβ hηa
        have hβB := hsl.B_eq_neg_one_of_add_mem β.property α.property hba
        have hηB := hsl.B_eq_neg_one_of_add_mem η.property α.property hηa
        have hle1 := (simplyLaced_part_unique_partner hsl hmin hS α.property hα0).2.2
        have h2 : 2 ≤ (S.filter (fun δ => R.B δ.val α.val = -1)).card := by
          have hsub : ({β, η} : Finset ↥R.posRoots) ⊆ S.filter (fun δ => R.B δ.val α.val = -1) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
          calc 2 = ({β, η} : Finset ↥R.posRoots).card := (Finset.card_pair hηβ.symm).symm
            _ ≤ _ := Finset.card_le_card hsub
        omega
      rw [← Finset.mul_prod_erase S _ hβS, posRootAction_X_one R K t ((hstr β hβS).2 hba) hba]
      have hrest : ∏ η ∈ S.erase β, posRootAction R K α t (X η) = ∏ η ∈ S.erase β, X η := by
        refine Finset.prod_congr rfl fun η hη => ?_
        have hηS := Finset.mem_of_mem_erase hη
        have hηβ := (Finset.mem_erase.mp hη).1
        exact posRootAction_X_zero R K t ((hstr η hηS).1 (huniq η hηS hηβ))
      rw [hrest, add_mul, Finset.mul_prod_erase S _ hβS]
      congr 1
      rw [Finset.sum_eq_single β]
      · rw [dite_eq_left hba]; ring
      · intro η hηS hηβ; rw [dite_eq_right (huniq η hηS hηβ)]
      · intro h; exact (h hβS).elim
    · push Not at hex
      have hfix : ∏ β ∈ S, posRootAction R K α t (X β) = ∏ β ∈ S, X β :=
        Finset.prod_congr rfl fun β hβ => posRootAction_X_zero R K t ((hstr β hβ).1 (hex β hβ))
      have hzero : (∑ β ∈ S, if h : β.val + α.val ∈ R.posRoots then
          C t * ((∏ η ∈ S.erase β, X η) * X ⟨β.val + α.val, h⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun β hβ => dite_eq_right (hex β hβ)
      rw [hfix, hzero, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hcancel :
      (∑ S ∈ minPartSet R w, ∑ β ∈ S,
        if h : β.val + α.val ∈ R.posRoots then
          C t * ((∏ η ∈ S.erase β, X η) * X ⟨β.val + α.val, h⟩) else 0) = 0 :=
    simplyLaced_typeII_at_zero hsl hmin (K := K) α
      (fun S β ba => C t * ((∏ η ∈ S.erase β, X η) * X ba))
      (fun S₁ S₂ β₁ β₂ ba₁ ba₂ hset hn1 hn2 => by
        congr 1
        rw [mul_comm _ (X ba₁), ← Finset.prod_insert hn1,
          mul_comm _ (X ba₂), ← Finset.prod_insert hn2, hset])
  rw [hcancel, add_zero]

/-- **Cascade Evaluation Theorem (`degrees.tex` L409–411):**
`partPoly R K (minPartSet R w)` evaluates to `1` at the cascade element `X = ∑_{β ∈ K} E_{-β}`. -/
theorem simplyLaced_partPoly_cascadeEval {K : Type} [Field K] :
    cascadeEval R K (partPoly R K (minPartSet R w)) = 1 := by
  classical
  -- The cascade support embedded as a Finset of ↥R.posRoots
  let K_w : Finset ↥R.posRoots :=
    Finset.univ.filter fun β : ↥R.posRoots => β.val ∈ cascadeSupport R w
  have hKw_img : K_w.image Subtype.val = cascadeSupport R w := by
    ext x
    simp only [K_w, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨β, hβ, rfl⟩; exact hβ
    · intro hx
      have hmem : x ∈ R.posRoots := R.cascade_valid.subset (Finset.mem_filter.mp hx).1
      exact ⟨⟨x, hmem⟩, hx, rfl⟩
  have hKw_mem : K_w ∈ minPartSet R w := by
    rw [minPartSet, partSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← hKw_img, Finset.card_image_of_injective _ Subtype.val_injective]
    · have hsum_img := Finset.sum_image (f := fun x : Fin n → ℤ => x) (g := Subtype.val) (s := K_w)
        (fun _ _ _ _ h => Subtype.val_injective h)
      rw [← hsum_img, hKw_img]
      exact (simplyLaced_twoLamVec_eq_sum_support hmin).symm
  -- K_w is the UNIQUE S ∈ minPartSet R w contained in R.cascade!
  have hKw_uniq : ∀ S ∈ minPartSet R w, (∀ β ∈ S, β.val ∈ R.cascade) → S = K_w := by
    intro S hS hScasc
    have hsumS := (simplyLaced_part_props hsl hmin hS).2.1
    ext β
    simp only [K_w, Finset.mem_filter, Finset.mem_univ, true_and, cascadeSupport]
    constructor
    · intro hβS
      refine ⟨hScasc β hβS, ?_⟩
      rw [hsl.coroot_eq β.val β.property]
      exact (simplyLaced_part_props hsl hmin hS).2.2.1 β hβS
    · rintro ⟨hβc, hβpair⟩
      by_contra hβnS
      have hB0 : R.B (∑ γ ∈ S, γ.val) β.val = 0 := by
        rw [hsl.B_sum_left]
        refine Finset.sum_eq_zero fun γ hγS => ?_
        have hne : γ.val ≠ β.val := fun h => hβnS (Subtype.ext h ▸ hγS)
        exact hsl.cascade_pairwise_orth γ.val (hScasc γ hγS) β.val hβc hne
      rw [hsumS, simplyLaced_B_twoLam hsl hmin, ← hsl.coroot_eq β.val β.property, hβpair] at hB0
      omega
  unfold partPoly
  rw [map_sum, Finset.sum_eq_single K_w]
  · rw [map_prod]
    refine Finset.prod_eq_one fun β hβ => ?_
    have hc : β.val ∈ R.cascade := (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).2).1
    simp [cascadeEval, negVar, hc]
  · intro S hS hne
    have hnot : ¬ ∀ β ∈ S, β.val ∈ R.cascade := fun h => hne (hKw_uniq S hS h)
    push Not at hnot
    obtain ⟨β, hβS, hβnc⟩ := hnot
    rw [map_prod]
    refine Finset.prod_eq_zero hβS ?_
    simp [cascadeEval, negVar, hβnc]
  · intro h; exact (h hKw_mem).elim

/-- **Uniqueness of `eq:partitions` from evaluation on `∑_{β ∈ S} E_{-β}` (`degrees.tex` L409–411):**
Any polynomial `P ∈ K[Q_B]` whose monomials all have total degree `d(λ)` and weight `2λ`,
and which evaluates to `1` at `X_S = ∑_{β ∈ S} E_{-β}` for every `S ∈ minPartSet R w`,
equals `partPolyQB R K (minPartSet R w)`. -/
theorem simplyLaced_unique_of_eval_one {K : Type} [Field K]
    (P : MvPolynomial ↥R.posRoots K)
    (hdeg : ∀ u ∈ P.support, (u.sum fun _ k => k) = (cascadeSupport R w).card)
    (hwt : ∀ u ∈ P.support, (u.sum fun β k => (k : ℤ) • β.val) = twoLamVec R w)
    (heval : ∀ S ∈ minPartSet R w,
      eval (fun β : ↥R.posRoots => if β ∈ S then (1 : K) else 0) P = 1) :
    P = partPolyQB R K (minPartSet R w) := by
  classical
  -- Indicator Finsupp for a Finset S
  let ind : Finset ↥R.posRoots → (↥R.posRoots →₀ ℕ) :=
    fun S => ∑ β ∈ S, Finsupp.single β 1
  have hind_apply : ∀ S β, ind S β = if β ∈ S then 1 else 0 := by
    intro S β
    induction S using Finset.induction_on with
    | empty => simp [ind]
    | insert a S ha ih =>
      simp only [ind, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
      change (if a = β then 1 else 0) + ind S β = _
      rw [ih]
      by_cases h1 : β = a
      · subst h1; simp [ha]
      · have h1' : a ≠ β := Ne.symm h1
        simp [h1, h1']
  -- Every u ∈ P.support is of the form ind S for some S ∈ minPartSet R w!
  have hsupp_mem : ∀ u ∈ P.support, ∃ S ∈ minPartSet R w, u = ind S := by
    intro u hu
    let M : Multiset ↥R.posRoots := u.toMultiset
    have hMcard : M.card = (cascadeSupport R w).card := by
      have h1 : M.card = u.sum (fun _ k => k) := Finsupp.card_toMultiset u
      rw [h1, hdeg u hu]
    have hMsum : (M.map Subtype.val).sum = twoLamVec R w := by
      have h1 : ∀ v : ↥R.posRoots →₀ ℕ,
          (v.toMultiset.map Subtype.val).sum = v.sum (fun β k => (k : ℤ) • β.val) := by
        intro v
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg =>
          rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, hf, hg]
          symm
          exact Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => by push_cast; rw [add_smul])
        | single β k =>
          rw [Finsupp.toMultiset_single, Finsupp.sum_single_index (zero_smul ℤ β.val),
            Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
            natCast_zsmul]
      rw [h1 u, hwt u hu]
    obtain ⟨_, hMnd, _⟩ := simplyLaced_partition_orthogonal hsl hmin M hMcard hMsum
    have hu_le1 : ∀ β, u β ≤ 1 := by
      intro β
      have hc := Multiset.nodup_iff_count_le_one.mp hMnd β
      simpa [M, Finsupp.count_toMultiset] using hc
    refine ⟨u.support, ?_, ?_⟩
    · rw [minPartSet, partSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hsum_deg := hdeg u hu
        rw [Finsupp.sum] at hsum_deg
        have h1 : ∀ β ∈ u.support, u β = 1 := fun β hβ => by
          have hp := Finsupp.mem_support_iff.mp hβ; have hl := hu_le1 β; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hsum_deg
        exact hsum_deg
      · have hsum_wt := hwt u hu
        rw [Finsupp.sum] at hsum_wt
        have h1 : ∀ β ∈ u.support, (u β : ℤ) • β.val = β.val := fun β hβ => by
          have hp := Finsupp.mem_support_iff.mp hβ; have hl := hu_le1 β
          have : u β = 1 := by omega
          rw [this]; simp
        rwa [Finset.sum_congr rfl h1] at hsum_wt
    · ext β
      rw [hind_apply]
      by_cases hβ : β ∈ u.support
      · rw [ite_eq_left hβ]
        have hp := Finsupp.mem_support_iff.mp hβ; have hl := hu_le1 β; omega
      · rw [ite_eq_right hβ]
        exact Finsupp.notMem_support_iff.mp hβ
  -- Helper: monomial evaluation at S ∈ minPartSet R w
  have hprod_mon : ∀ S : Finset ↥R.posRoots,
      (∏ β ∈ S, (X β : MvPolynomial ↥R.posRoots K)) = monomial (ind S) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [ind]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, ih]
      simp only [ind, Finset.sum_insert ha, X, monomial_mul_monomial, mul_one]
  -- Extract P.coeff (ind S) = 1 for every S ∈ minPartSet R w
  have hcoeff : ∀ S ∈ minPartSet R w, P.coeff (ind S) = 1 := by
    intro S hS
    have hev := heval S hS
    rw [eval_eq'] at hev
    have hterm : ∀ u ∈ P.support,
        P.coeff u * (∏ β : ↥R.posRoots, (if β ∈ S then (1 : K) else 0) ^ u β) =
        if u = ind S then P.coeff (ind S) else 0 := by
      intro u hu
      obtain ⟨S', hS', rfl⟩ := hsupp_mem u hu
      by_cases hEq : S' = S
      · subst hEq
        rw [ite_eq_left rfl]
        have hp1 : (∏ β : ↥R.posRoots, (if β ∈ S' then (1 : K) else 0) ^ ind S' β) = 1 := by
          refine Finset.prod_eq_one fun β _ => ?_
          rw [hind_apply]
          by_cases hβS : β ∈ S' <;> simp [hβS]
        rw [hp1, mul_one]
      · have hne_ind : ind S' ≠ ind S := by
          intro h; apply hEq; ext β
          have := congrArg (fun f => f β) h
          rw [hind_apply, hind_apply] at this
          by_cases h1 : β ∈ S' <;> by_cases h2 : β ∈ S <;> simp [h1, h2] at this ⊢
        rw [ite_eq_right hne_ind]
        have hcard_eq : S'.card = S.card := by
          rw [(simplyLaced_part_props hsl hmin hS').1, (simplyLaced_part_props hsl hmin hS).1]
        have hnot_sub : ¬ S' ⊆ S := fun hsub => hEq (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
        obtain ⟨γ, hγS', hγnS⟩ := Finset.not_subset.mp hnot_sub
        have hp0 : (∏ β : ↥R.posRoots, (if β ∈ S then (1 : K) else 0) ^ ind S' β) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ γ) ?_
          rw [ite_eq_right hγnS, hind_apply, ite_eq_left hγS', pow_one]
        rw [hp0, mul_zero]
    rw [Finset.sum_congr rfl hterm] at hev
    by_cases hmem : ind S ∈ P.support
    · rw [Finset.sum_ite_eq' _ _ (fun _ => P.coeff (ind S)), ite_eq_left hmem] at hev
      exact hev
    · rw [Finset.sum_ite_eq' _ _ (fun _ => P.coeff (ind S)), ite_eq_right hmem] at hev
      exact (zero_ne_one hev).elim
  ext u
  rw [partPolyQB, coeff_sum]
  simp_rw [hprod_mon, coeff_monomial]
  by_cases hu : u ∈ P.support
  · obtain ⟨S, hS, rfl⟩ := hsupp_mem u hu
    rw [hcoeff S hS, Finset.sum_eq_single S]
    · simp
    · intro S' _ hne
      rw [ite_eq_right]
      intro h; apply hne; ext β
      have := congrArg (fun f => f β) h
      rw [hind_apply, hind_apply] at this
      by_cases h1 : β ∈ S' <;> by_cases h2 : β ∈ S <;> simp [h1, h2] at this ⊢
    · intro h; exact (h hS).elim
  · rw [Finsupp.notMem_support_iff.mp hu]
    symm
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [ite_eq_right]
    rintro rfl
    have hc := hcoeff S hS
    rw [Finsupp.notMem_support_iff.mp hu] at hc
    exact zero_ne_one hc

end SimplyLacedMinuscule

/-! ### Group-level `a_λ` bridge on `AffineGroup` (`degrees.tex` L398–408) -/

/-- In a 1-dimensional submodule, every vector is a scalar multiple of any nonzero vector. -/
private theorem exists_smul_of_finrank_eq_one {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {S : Submodule K M} (h1 : Module.finrank K ↥S = 1)
    {v₀ v₁ : M} (hv₀S : v₀ ∈ S) (hv₁S : v₁ ∈ S) (hv₀ : v₀ ≠ 0) :
    ∃ c : K, v₁ = c • v₀ := by
  have hfin : Module.Finite K ↥S := Module.finite_of_finrank_pos (by omega)
  let x₀ : ↥S := ⟨v₀, hv₀S⟩
  have hx₀ : x₀ ≠ 0 := fun h => hv₀ (congrArg Subtype.val h)
  have hli : LinearIndependent K (fun _ : Unit => x₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Finset.univ_unique, Finset.sum_singleton] at hc
    exact (smul_eq_zero.mp hc).resolve_right hx₀
  have hcard : Fintype.card Unit = Module.finrank K ↥S := by simp [h1]
  let hb := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hmem : (⟨v₁, hv₁S⟩ : ↥S) ∈ Submodule.span K ({x₀} : Set ↥S) := by
    have hsp : Submodule.span K ({x₀} : Set ↥S) = ⊤ := by
      rw [← hb.span_eq]
      congr 1
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro rfl; exact ⟨(), by simp [hb]⟩
      · rintro ⟨_, rfl⟩; simp [hb]
    rw [hsp]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

section GroupBridge

open CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

/-- Shifting a right-highest function of weight `lam` by `B.n` (with `w₀ lam = -lam`)
lands in `d.inducedSpace lam`. -/
private theorem regularR_bn_mem_inducedSpace (red : G.Reductive) (B : BigCell d.weights)
    (hB_opp : ∀ u ∈ F.Uminus, B.n * u * B.n ∈ F.U)
    {lam : F.P} {w₀ : Module.End ℤ F.P}
    (hw₀_imp : F.Implements B.n w₀) (hw₀_neg : w₀ lam = -lam)
    {a : A} (hr : d.weights.Highest G.regularR lam a) :
    G.regularR B.n a ∈ d.inducedSpace lam := by
  rw [d.mem_inducedSpace]
  refine ⟨⟨G.regularR B.n a, rfl⟩, fun g u hu => ?_, fun g t ht => ?_⟩
  · have huinv : u⁻¹ ∈ F.Uminus := by
      have hu' : u ∈ F.T.rising (-d.twiceRho) := (Set.ext_iff.mp (d.radicals red).2 u).mp hu
      exact (Set.ext_iff.mp (d.radicals red).2 u⁻¹).mpr ((F.T.rising (-d.twiceRho)).inv_mem hu')
    have hconj : B.n * u⁻¹ * B.n ∈ F.U := hB_opp u⁻¹ huinv
    change G.regular (G.regularR B.n a) (g * u⁻¹) = G.regular (G.regularR B.n a) g
    rw [G.regular_right, G.regular_right]
    have hmul : g * u⁻¹ * B.n = g * B.n * (B.n * u⁻¹ * B.n) := by
      calc g * u⁻¹ * B.n = g * (1 * (u⁻¹ * B.n)) := by rw [one_mul, mul_assoc]
        _ = g * ((B.n * B.n) * (u⁻¹ * B.n)) := by rw [B.square_one]
        _ = g * B.n * (B.n * u⁻¹ * B.n) := by simp only [mul_assoc]
    rw [hmul, ← G.regular_right, hr.2 _ hconj]
  · obtain ⟨s, rfl⟩ := ht
    obtain ⟨u, hu, heq⟩ := hw₀_imp s⁻¹
    have hmul : g * (F.T.τ s)⁻¹ * B.n = g * B.n * F.T.τ u := by
      rw [← map_inv, ← hu]
      group
    change G.regular (G.regularR B.n a) (g * (F.T.τ s)⁻¹) =
      d.weights.χ lam (F.T.τ s) * G.regular (G.regularR B.n a) g
    rw [G.regular_right, G.regular_right, hmul, ← G.regular_right,
      (d.weights.mem_eig _).mp hr.1 _ ⟨u, rfl⟩, map_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    change F.T.χ lam (F.T.τ u) = F.T.χ lam (F.T.τ s)
    rw [F.T.χ_apply, F.T.χ_apply, ← heq lam, hw₀_neg, character_neg, character_inv, inv_inv]

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Any Weyl representative `g` sending `lam ↦ -lam` maps a `lam`-weight vector of `d.nabla lam`
into the `-lam`-weight space. -/
private theorem inducedAct_mem_weightSpace_neg {lam : F.P}
    {f : ↥(d.nabla lam)} (hf_wt : f ∈ weightSpace d lam lam)
    {g : G.Point K} {w : Module.End ℤ F.P} (himp : F.Implements g w) (hw : w lam = -lam) :
    inducedAct d.weights lam g f ∈ weightSpace d lam (-lam) := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨u, hu, heq⟩ := himp t
  have hm : F.T.τ t * g = g * F.T.τ u := by
    rw [← hu]; group
  change inducedAct d.weights lam (F.T.τ t) (inducedAct d.weights lam g f) =
    F.T.χ (-lam) (F.T.τ t) • inducedAct d.weights lam g f
  rw [← mul_apply_eq_comp, ← map_mul, hm, map_mul, mul_apply_eq_comp,
    (d.weights.mem_eig _).mp hf_wt _ ⟨u, rfl⟩, map_smul, F.T.χ_apply]
  rw [show d.weights.χ lam (F.T.τ u) = (character lam u : K) from F.T.χ_apply _ u]
  rw [← hw, heq lam]

/-- Abstract nonvanishing at `nL * n₀` for any `lam`-highest element `f ∈ d.nabla lam` with
`f 1 = 1` when `n₀, nL` send `lam ↦ -lam` and `d.nabla lam` has no strictly smaller dominant weight. -/
private theorem inducedAct_eval_nonzero_of_minuscule (red : G.Reductive)
    {lam : F.P} (hnsd : NoSmallerDominant d lam)
    {w₀ wL : Module.End ℤ F.P} (hw₀_mem : w₀ ∈ d.reflections)
    {n₀ nL : G.Point K} (hnL_inv : nL⁻¹ = nL)
    (hw₀_imp : F.Implements n₀ w₀) (hw₀_neg : w₀ lam = -lam)
    (hwL_imp : F.Implements nL wL) (hwL_neg : wL lam = -lam)
    (f : ↥(d.nabla lam)) (hf_wt : f ∈ weightSpace d lam lam) (hf1 : f.val 1 = 1) :
    f.val (nL * n₀) ≠ 0 := by
  have hf_ne : f ≠ 0 := by
    intro hz
    have h1 : f.val 1 = 0 := congrFun (congrArg Subtype.val hz) 1
    rw [hf1] at h1; exact one_ne_zero h1
  have hnabla_ne : d.nabla lam ≠ ⊥ := by
    intro hbot
    have hmem : f.val ∈ (⊥ : Submodule K _) := hbot ▸ f.property
    exact hf_ne (Subtype.ext ((Submodule.mem_bot K).mp hmem))
  obtain ⟨_, hmult, _⟩ := minuscule_finrank_nabla d red hnsd hnabla_ne
  have hneg_orb : -lam ∈ weylOrbit d lam :=
    (mem_weylOrbit_iff d).mpr ⟨w₀, hw₀_mem, hw₀_neg⟩
  have hdim_neg : Module.finrank K ↥(weightSpace d lam (-lam)) = 1 := hmult (-lam) hneg_orb
  have hv₀S : inducedAct d.weights lam n₀ f ∈ weightSpace d lam (-lam) :=
    inducedAct_mem_weightSpace_neg d hf_wt hw₀_imp hw₀_neg
  have hv₁S : inducedAct d.weights lam nL f ∈ weightSpace d lam (-lam) :=
    inducedAct_mem_weightSpace_neg d hf_wt hwL_imp hwL_neg
  have hv₀_ne : inducedAct d.weights lam n₀ f ≠ 0 := by
    intro hz
    have h1 : (inducedAct d.weights lam n₀ f).val n₀ = 0 := congrFun (congrArg Subtype.val hz) n₀
    rw [inducedAct_apply, inv_mul_cancel, hf1] at h1
    exact one_ne_zero h1
  have hv₁_ne : inducedAct d.weights lam nL f ≠ 0 := by
    intro hz
    have hback := congrArg (inducedAct d.weights lam nL⁻¹) hz
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_zero] at hback
    exact hf_ne hback
  obtain ⟨c, hc⟩ := exists_smul_of_finrank_eq_one hdim_neg hv₀S hv₁S hv₀_ne
  have hc_ne : c ≠ 0 := by
    intro hz; rw [hz, zero_smul] at hc; exact hv₁_ne hc
  have hval2 : (inducedAct d.weights lam nL f).val = c • (inducedAct d.weights lam n₀ f).val :=
    congrArg Subtype.val hc
  have hev1 : (inducedAct d.weights lam nL f).val n₀ = c * (inducedAct d.weights lam n₀ f).val n₀ := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hval2 n₀
  rw [inducedAct_apply, inducedAct_apply, hnL_inv, inv_mul_cancel, hf1, mul_one] at hev1
  rw [hev1]; exact hc_ne

/-- Nonvanishing of `G.regular a nL` at any involutive Weyl representative `nL` sending `lam ↦ -lam`. -/
private theorem group_regular_nonzero_of_minuscule (red : G.Reductive) (B : BigCell d.weights)
    (hB_opp : ∀ u ∈ F.Uminus, B.n * u * B.n ∈ F.U)
    {lam : F.P} (hnsd : NoSmallerDominant d lam)
    {w₀ wL : Module.End ℤ F.P} (hw₀_mem : w₀ ∈ d.reflections)
    (hw₀_imp : F.Implements B.n w₀) (hw₀_neg : w₀ lam = -lam)
    {nL : G.Point K} (hnL_inv : nL⁻¹ = nL)
    (hwL_imp : F.Implements nL wL) (hwL_neg : wL lam = -lam)
    {a : A} (ha : B.weights.Highest G.biaction (lam, lam) a) (ha1 : B.n.eval a = 1) :
    G.regular a nL ≠ 0 := by
  obtain ⟨hl, hr⟩ := B.highest_iff.mp ha
  let f : ↥(d.nabla lam) :=
    ⟨G.regular (G.regularR B.n a),
      d.mem_inducedSpace.mp (regularR_bn_mem_inducedSpace d red B hB_opp hw₀_imp hw₀_neg hr)⟩
  have hf_wt : f ∈ weightSpace d lam lam := by
    intro t ht
    apply Subtype.ext
    funext g
    rw [inducedAct_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    show G.regular (G.regularR B.n a) (t⁻¹ * g) = d.weights.χ lam t * G.regular (G.regularR B.n a) g
    rw [G.regular_right, mul_assoc, ← G.regular_left, (d.weights.mem_eig _).mp hl.1 t ht,
      map_smul, Pi.smul_apply, smul_eq_mul, G.regular_right]
  have hf1 : f.val 1 = 1 := by
    show G.regular (G.regularR B.n a) 1 = 1
    rw [G.regular_right, one_mul]
    exact ha1
  have hne := inducedAct_eval_nonzero_of_minuscule d red hnsd hw₀_mem hnL_inv hw₀_imp hw₀_neg
    hwL_imp hwL_neg f hf_wt hf1
  change G.regular (G.regularR B.n a) (nL * B.n) ≠ 0 at hne
  rwa [G.regular_right, mul_assoc, B.square_one, mul_one] at hne

/-- **Group-Level `a_λ` Evaluation on Orthogonal Root Products (`degrees.tex` L398–408):**
Let `lam : F.P` satisfy `NoSmallerDominant d lam` (e.g., minuscule), let `B : BigCell d.weights`
with `B.n` implementing a Weyl element `w₀ ∈ d.reflections` sending `lam ↦ -lam`, and let `a : A`
be a two-sided highest function of weight `(lam, lam)` normalized by `B.n.eval a = 1`.
For ANY duplicate-free list `L` of roots in `d.roots` with pairwise commuting orthogonal rank-one
subgroups `rt` such that `∀ β ∈ L, ⟨lam, β^∨⟩ = 1` and `L.sum = 2 • lam`:
1. The Weyl element `n_L = ∏_{β ∈ L} n_β` sends `lam ↦ -lam` and satisfies `G.regular a n_L ≠ 0`.
2. For every `z : Kˣ`:
   `G.regular a (∏_{β ∈ L} x_{-β}(z)) = (z : K) ^ L.length * G.regular a n_L`. -/
theorem group_eval_minus_prod (red : G.Reductive) (B : BigCell d.weights)
    (hB_opp : ∀ u ∈ F.Uminus, B.n * u * B.n ∈ F.U)
    {lam : F.P} (hnsd : NoSmallerDominant d lam)
    {w₀ : Module.End ℤ F.P} (hw₀_mem : w₀ ∈ d.reflections)
    (hw₀_imp : F.Implements B.n w₀) (hw₀_neg : w₀ lam = -lam)
    {a : A} (ha : B.weights.Highest G.biaction (lam, lam) a) (ha1 : B.n.eval a = 1)
    (L : List F.P) (hL_nd : L.Nodup) (hL_roots : ∀ β ∈ L, β ∈ d.roots)
    (rt : ∀ β ∈ L, d.Root β)
    (hpp : ∀ β (hβ : β ∈ L) γ (hγ : γ ∈ L), β ≠ γ → ∀ x y,
      Commute ((rt β hβ).plus.u x) ((rt γ hγ).plus.u y))
    (hmm : ∀ β (hβ : β ∈ L) γ (hγ : γ ∈ L), β ≠ γ → ∀ x y,
      Commute ((rt β hβ).minus.u x) ((rt γ hγ).minus.u y))
    (hpm : ∀ β (hβ : β ∈ L) γ (hγ : γ ∈ L), β ≠ γ → ∀ x y,
      Commute ((rt β hβ).plus.u x) ((rt γ hγ).minus.u y))
    (horth : ∀ β ∈ L, ∀ γ ∈ L, β ≠ γ → Lattice.pair β (d.coroot γ) = 0)
    (hpair1 : ∀ β ∈ L, Lattice.pair lam (d.coroot β) = 1)
    (hsum : L.sum = (2 : ℤ) • lam) :
    let nL : G.Point K := (L.attach.map fun β => (rt β.val β.property).n).prod
    let minusL : K → G.Point K := fun z => (L.attach.map fun β => (rt β.val β.property).minus.u z).prod
    G.regular a nL ≠ 0 ∧
    ∀ z : Kˣ, G.regular a (minusL (z : K)) = (z : K) ^ L.length * G.regular a nL := by
  dsimp only
  let L' := L.attach
  have hL'_nd : L'.Nodup := List.nodup_attach.mpr hL_nd
  let uP : K → G.Point K := fun x => (L'.map fun β => (rt β.val β.property).plus.u x).prod
  let nL : G.Point K := (L'.map fun β => (rt β.val β.property).n).prod
  let tL : Kˣ → G.Point K := fun z => (L'.map fun β => F.T.τ (cocharacter (d.coroot β.val) z)).prod
  have hnp : ∀ i j : {β // β ∈ L}, i ≠ j → ∀ x,
      Commute (rt i.val i.property).n ((rt j.val j.property).plus.u x) := by
    intro i j hij x
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    rw [(rt i.val i.property).representative]
    exact ((hpp _ _ _ _ hne _ _).mul_left (hpm _ _ _ _ hne.symm _ _).symm).mul_left
      (hpp _ _ _ _ hne _ _)
  have hnm : ∀ i j : {β // β ∈ L}, i ≠ j → ∀ x,
      Commute (rt i.val i.property).n ((rt j.val j.property).minus.u x) := by
    intro i j hij x
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    rw [(rt i.val i.property).representative]
    exact ((hpm _ _ _ _ hne _ _).mul_left (hmm _ _ _ _ hne _ _)).mul_left
      (hpm _ _ _ _ hne _ _)
  have hnn : ∀ i j : {β // β ∈ L}, i ≠ j →
      Commute (rt i.val i.property).n (rt j.val j.property).n := by
    intro i j hij
    rw [(rt j.val j.property).representative]
    exact ((hnp i j hij _).mul_right (hnm i j hij _)).mul_right (hnp i j hij _)
  have htp : ∀ i j : {β // β ∈ L}, i ≠ j → ∀ (z : Kˣ) (x : K),
      Commute (F.T.τ (cocharacter (d.coroot i.val) z)) ((rt j.val j.property).plus.u x) := by
    intro i j hij z x
    have hne : j.val ≠ i.val := fun h => hij (Subtype.ext h.symm)
    have hsc := (rt j.val j.property).plus.scales (cocharacter (d.coroot i.val) z) x
    rw [character_pair, horth j.val j.property i.val i.property hne, zpow_zero,
      Units.val_one, one_mul] at hsc
    unfold Commute SemiconjBy
    have h1 := congrArg (fun g => g * F.T.τ (cocharacter (d.coroot i.val) z)) hsc
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h1
  have htn : ∀ i j : {β // β ∈ L}, i ≠ j → ∀ z : Kˣ,
      Commute (F.T.τ (cocharacter (d.coroot i.val) z)) (rt j.val j.property).n := by
    intro i j hij z
    have hne : j.val ≠ i.val := fun h => hij (Subtype.ext h.symm)
    have hsc := (rt j.val j.property).conjugate_n (cocharacter (d.coroot i.val) z)
    rw [character_pair, horth j.val j.property i.val i.property hne, zpow_zero,
      inv_one] at hsc
    have hc1 : cocharacter (d.coroot j.val) (1 : Kˣ) = 1 := funext fun _ => one_zpow _
    rw [hc1, map_one, mul_one] at hsc
    unfold Commute SemiconjBy
    have h1 := congrArg (fun g => g * F.T.τ (cocharacter (d.coroot i.val) z)) hsc
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h1
  let wL : Module.End ℤ F.P := (L'.map fun β => d.rootReflection β.val).prod
  have hwL_imp : F.Implements nL wL := by
    have aux : ∀ M : List {β // β ∈ L},
        F.Implements (M.map fun β => (rt β.val β.property).n).prod
          (M.map fun β => d.rootReflection β.val).prod := by
      intro M
      induction M with
      | nil => exact Implements.one
      | cons β M ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
        exact (rt β.val β.property).implements.mul ih
    exact aux L'
  have hwL_lam : wL lam = -lam := by
    have aux : ∀ M : List {β // β ∈ L}, M.Nodup →
        (M.map fun β => d.rootReflection β.val).prod lam =
          lam - (M.map Subtype.val).sum := by
      intro M hMnd
      induction M with
      | nil => simp
      | cons β M ih =>
        obtain ⟨hβnM, hMnd'⟩ := List.nodup_cons.mp hMnd
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
        change d.rootReflection β.val ((M.map fun γ => d.rootReflection γ.val).prod lam) = _
        rw [ih hMnd', d.reflection_apply, Lattice.sub_pair, hpair1 β.val β.property]
        have hsum_pair : Lattice.pair (M.map Subtype.val).sum (d.coroot β.val) = 0 := by
          have auxP : ∀ N : List {β // β ∈ L}, β ∉ N →
              Lattice.pair (N.map Subtype.val).sum (d.coroot β.val) = 0 := by
            intro N
            induction N with
            | nil => intro _; exact Lattice.zero_pair _
            | cons γ N' ihN =>
              intro hβnN
              rw [List.map_cons, List.sum_cons, Lattice.add_pair,
                horth γ.val γ.property β.val β.property
                  (fun he => hβnN (Subtype.ext he.symm ▸ List.mem_cons_self ..)),
                zero_add]
              exact ihN (fun h => hβnN (List.mem_cons_of_mem _ h))
          exact auxP M hβnM
        rw [hsum_pair, sub_zero, one_smul]
        abel
    rw [aux L' hL'_nd]
    have hL'_sum : (L'.map Subtype.val).sum = L.sum := by simp [L']
    rw [hL'_sum, hsum, two_smul]
    abel
  have hnL_inv : nL⁻¹ = nL :=
    OrderedProduct.inverse hL'_nd hnn (fun i => (rt i.val i.property).inv)
  have hreg_nL_ne : G.regular a nL ≠ 0 :=
    group_regular_nonzero_of_minuscule d red B hB_opp hnsd hw₀_mem hw₀_imp hw₀_neg hnL_inv hwL_imp hwL_lam ha ha1
  have _ := hL_roots
  refine ⟨hreg_nL_ne, fun z => ?_⟩
  -- 3. Rank-one Gauss factorization of minusL z = uP z⁻¹ * nL * tL z * uP z⁻¹
  have hgauss_prod :
      (L'.map fun β => (rt β.val β.property).minus.u (z : K)).prod =
        uP (↑(z⁻¹) : K) * nL * tL z * uP (↑(z⁻¹) : K) := by
    have hstep1 : (L'.map fun β => (rt β.val β.property).minus.u (z : K)).prod =
        (L'.map fun β => ((rt β.val β.property).plus.u (↑(z⁻¹) : K) * (rt β.val β.property).n *
          F.T.τ (cocharacter (d.coroot β.val) z)) * (rt β.val β.property).plus.u (↑(z⁻¹) : K)).prod := by
      congr 1; refine List.map_congr_left fun β _ => (rt β.val β.property).gauss z
    rw [hstep1]
    have hm1 := OrderedProduct.mul hL'_nd
      (f := fun β : {β // β ∈ L} => (rt β.val β.property).plus.u (↑(z⁻¹) : K) * (rt β.val β.property).n *
        F.T.τ (cocharacter (d.coroot β.val) z))
      (g := fun β : {β // β ∈ L} => (rt β.val β.property).plus.u (↑(z⁻¹) : K))
      (fun i j hij =>
        (((hpp _ _ _ _ (fun h => hij (Subtype.ext h)) _ _).mul_right (hnp j i hij.symm _).symm).mul_right
          (htp j i hij.symm _ _).symm))
    rw [hm1]
    have hm2 := OrderedProduct.mul hL'_nd
      (f := fun β : {β // β ∈ L} => (rt β.val β.property).plus.u (↑(z⁻¹) : K) * (rt β.val β.property).n)
      (g := fun β : {β // β ∈ L} => F.T.τ (cocharacter (d.coroot β.val) z))
      (fun i j hij => (htp i j hij _ _).mul_right (htn i j hij _))
    rw [hm2]
    have hm3 := OrderedProduct.mul hL'_nd
      (f := fun β : {β // β ∈ L} => (rt β.val β.property).plus.u (↑(z⁻¹) : K))
      (g := fun β : {β // β ∈ L} => (rt β.val β.property).n)
      (fun i j hij => hnp i j hij _)
    rw [hm3]
  obtain ⟨hl, hr⟩ := B.highest_iff.mp ha
  have hu_mem : uP (↑(z⁻¹) : K) ∈ F.U := by
    rw [Set.ext_iff.mp (d.radicals red).1]
    refine (F.T.rising d.twiceRho).list_prod_mem fun g hg => ?_
    obtain ⟨β, _, rfl⟩ := List.mem_map.mp hg
    exact (Set.ext_iff.mp (d.radicals red).1 _).mp ((rt β.val β.property).positive _)
  have hu_inv : (uP (↑(z⁻¹) : K))⁻¹ = uP (↑(z⁻¹) : K) :=
    OrderedProduct.inverse (G := G.Point K) hL'_nd
      (fun i j hij => hpp _ _ _ _ (fun h => hij (Subtype.ext h)) _ _)
      (fun i => (rt i.val i.property).plus.involution _)
  have ht_eq : tL z = F.T.τ (L'.map fun β => cocharacter (d.coroot β.val) z).prod := by
    simp only [tL, map_list_prod, List.map_map]; rfl
  have hχ_t : d.weights.χ lam (tL z) = (z : K) ^ L.length := by
    rw [ht_eq]
    change F.T.χ lam (F.T.τ _) = _
    rw [F.T.χ_apply]
    have aux : ∀ M : List {β // β ∈ L},
        (character lam (M.map fun β => cocharacter (d.coroot β.val) z).prod : K) =
          (z : K) ^ M.length := by
      intro M
      induction M with
      | nil => simp [character]
      | cons β M ih =>
        rw [List.map_cons, List.prod_cons, character_mul, Units.val_mul, ih,
          character_pair, hpair1 β.val β.property, zpow_one, List.length_cons, pow_succ']
    simpa [L'] using aux L'
  rw [hgauss_prod]
  rw [← G.regular_right, hr.2 _ hu_mem]
  rw [← G.regular_right, (d.weights.mem_eig _).mp hr.1 _ (ht_eq ▸ ⟨_, rfl⟩), map_smul, Pi.smul_apply,
    smul_eq_mul, hχ_t]
  congr 1
  rw [← hu_inv, ← G.regular_left, hl.2 _ hu_mem]

end GroupBridge

end
end CharTwo.Spin
