import CharTwo.RootData
import Mathlib.Tactic.Ring

/-!
# Abstract Cartan root systems and Kostant cascade invariants

A finite reduced crystallographic root system of rank `n` is given in
simple-root coordinates `Fin n → ℤ`, together with its Cartan matrix
`C i j = ⟨α_i, α_j^∨⟩`, positive symmetrizer, positive roots, positive
coroots (in simple-coroot coordinates), Kostant cascade, and opposition.
-/
namespace CharTwo.DegreeTable
open CharTwo
set_option autoImplicit false

/-- Standard basis vector in simple-root or simple-coroot coordinates. -/
def unitVec {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  fun j => if j = i then 1 else 0

theorem unitVec_self {n : ℕ} (i : Fin n) : unitVec i i = 1 := by
  simp [unitVec]

theorem unitVec_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : unitVec i j = 0 := by
  simp [unitVec, h]

theorem unitVec_inj {n : ℕ} {i j : Fin n} (h : unitVec i = unitVec j) : i = j := by
  by_contra hne
  have := congrFun h i
  simp [unitVec, hne] at this

theorem unitVec_ne_zero {n : ℕ} (i : Fin n) : unitVec i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [unitVec] at this

/-- Sum of simple-root coordinates (ordinary root height). -/
def coordSum {n : ℕ} (x : Fin n → ℤ) : ℤ := ∑ i, x i

theorem coordSum_add {n : ℕ} (x y : Fin n → ℤ) :
    coordSum (x + y) = coordSum x + coordSum y := by
  simp only [coordSum, Pi.add_apply, Finset.sum_add_distrib]

theorem coordSum_sub {n : ℕ} (x y : Fin n → ℤ) :
    coordSum (x - y) = coordSum x - coordSum y := by
  simp only [coordSum, Pi.sub_apply, Finset.sum_sub_distrib]

theorem coordSum_smul {n : ℕ} (k : ℤ) (x : Fin n → ℤ) :
    coordSum (k • x) = k * coordSum x := by
  simp only [coordSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem coordSum_unitVec {n : ℕ} (i : Fin n) : coordSum (unitVec i) = 1 := by
  unfold coordSum unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem coordSum_pos_of_nonneg {n : ℕ} {x : Fin n → ℤ}
    (hnn : ∀ i, 0 ≤ x i) (hne : x ≠ 0) : 0 < coordSum x := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact hne (funext hz)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < x i := lt_of_le_of_ne (hnn i) (Ne.symm hi)
  exact Finset.sum_pos' (fun j _ => hnn j) ⟨i, Finset.mem_univ i, hpos⟩

/-- Cartan pairing `⟨x, y⟩` for `x` in simple-root coordinates and `y` in simple-coroot coordinates. -/
def cartanPair {n : ℕ} (C : Fin n → Fin n → ℤ) (x y : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, x i * C i j * y j

theorem cartanPair_add_left {n : ℕ} (C : Fin n → Fin n → ℤ) (x₁ x₂ y : Fin n → ℤ) :
    cartanPair C (x₁ + x₂) y = cartanPair C x₁ y + cartanPair C x₂ y := by
  simp only [cartanPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem cartanPair_sub_left {n : ℕ} (C : Fin n → Fin n → ℤ) (x₁ x₂ y : Fin n → ℤ) :
    cartanPair C (x₁ - x₂) y = cartanPair C x₁ y - cartanPair C x₂ y := by
  simp only [cartanPair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem cartanPair_neg_left {n : ℕ} (C : Fin n → Fin n → ℤ) (x y : Fin n → ℤ) :
    cartanPair C (-x) y = -cartanPair C x y := by
  simp only [cartanPair, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem cartanPair_smul_left {n : ℕ} (C : Fin n → Fin n → ℤ) (k : ℤ) (x y : Fin n → ℤ) :
    cartanPair C (k • x) y = k * cartanPair C x y := by
  simp only [cartanPair, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem cartanPair_add_right {n : ℕ} (C : Fin n → Fin n → ℤ) (x y₁ y₂ : Fin n → ℤ) :
    cartanPair C x (y₁ + y₂) = cartanPair C x y₁ + cartanPair C x y₂ := by
  simp only [cartanPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cartanPair_sub_right {n : ℕ} (C : Fin n → Fin n → ℤ) (x y₁ y₂ : Fin n → ℤ) :
    cartanPair C x (y₁ - y₂) = cartanPair C x y₁ - cartanPair C x y₂ := by
  simp only [cartanPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem cartanPair_smul_right {n : ℕ} (C : Fin n → Fin n → ℤ) (k : ℤ) (x y : Fin n → ℤ) :
    cartanPair C x (k • y) = k * cartanPair C x y := by
  simp only [cartanPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cartanPair_sum_left {n : ℕ} {ι : Type} (C : Fin n → Fin n → ℤ)
    (S : Finset ι) (f : ι → Fin n → ℤ) (y : Fin n → ℤ) :
    cartanPair C (∑ a ∈ S, f a) y = ∑ a ∈ S, cartanPair C (f a) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cartanPair]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, cartanPair_add_left, ih, Finset.sum_insert ha]

theorem cartanPair_unitVec_right {n : ℕ} (C : Fin n → Fin n → ℤ) (x : Fin n → ℤ) (j : Fin n) :
    cartanPair C x (unitVec j) = ∑ i, x i * C i j := by
  unfold cartanPair unitVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem cartanPair_unitVec_left {n : ℕ} (C : Fin n → Fin n → ℤ) (i : Fin n) (y : Fin n → ℤ) :
    cartanPair C (unitVec i) y = ∑ j, C i j * y j := by
  unfold cartanPair unitVec
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => by simp
  · intro k _ hk
    exact Finset.sum_eq_zero fun j _ => by simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem cartanPair_unitVec_unitVec {n : ℕ} (C : Fin n → Fin n → ℤ) (i j : Fin n) :
    cartanPair C (unitVec i) (unitVec j) = C i j := by
  rw [cartanPair_unitVec_right]
  rw [Finset.sum_eq_single i]
  · simp [unitVec]
  · intro k _ hk; simp [unitVec, hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Simple reflection `s_i` on simple-root coordinates. -/
def simpleRefl {n : ℕ} (C : Fin n → Fin n → ℤ) (i : Fin n) (x : Fin n → ℤ) : Fin n → ℤ :=
  x - cartanPair C x (unitVec i) • unitVec i

/-- Simple reflection `s_i^∨` on simple-coroot coordinates. -/
def simpleCorootRefl {n : ℕ} (C : Fin n → Fin n → ℤ) (i : Fin n) (y : Fin n → ℤ) : Fin n → ℤ :=
  y - cartanPair C (unitVec i) y • unitVec i

theorem simpleRefl_neg {n : ℕ} (C : Fin n → Fin n → ℤ) (i : Fin n) (x : Fin n → ℤ) :
    simpleRefl C i (-x) = -simpleRefl C i x := by
  unfold simpleRefl
  rw [cartanPair_neg_left, neg_smul, sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]

theorem simpleRefl_self {n : ℕ} {C : Fin n → Fin n → ℤ} (hdiag : ∀ i, C i i = 2) (i : Fin n) :
    simpleRefl C i (unitVec i) = -unitVec i := by
  unfold simpleRefl
  rw [cartanPair_unitVec_unitVec, hdiag i]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem simpleRefl_involutive {n : ℕ} {C : Fin n → Fin n → ℤ} (hdiag : ∀ i, C i i = 2)
    (i : Fin n) (x : Fin n → ℤ) :
    simpleRefl C i (simpleRefl C i x) = x := by
  unfold simpleRefl
  rw [cartanPair_sub_left, cartanPair_smul_left, cartanPair_unitVec_unitVec, hdiag i]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem cartanPair_simpleRefl {n : ℕ} (C : Fin n → Fin n → ℤ) (i : Fin n) (x y : Fin n → ℤ) :
    cartanPair C (simpleRefl C i x) y = cartanPair C x (simpleCorootRefl C i y) := by
  unfold simpleRefl simpleCorootRefl
  rw [cartanPair_sub_left, cartanPair_smul_left, cartanPair_sub_right, cartanPair_smul_right]
  ring

theorem coordSum_simpleRefl {n : ℕ} (C : Fin n → Fin n → ℤ) (i : Fin n) (x : Fin n → ℤ) :
    coordSum (simpleRefl C i x) = coordSum x - cartanPair C x (unitVec i) := by
  unfold simpleRefl
  rw [coordSum_sub, coordSum_smul, coordSum_unitVec, mul_one]

/-- Maximal root in the positive-root order of a subset `S`. -/
def Highest {n : ℕ} (S : Finset (Fin n → ℤ)) (a : Fin n → ℤ) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, b - a ∈ AddSubmonoid.closure (S : Set (Fin n → ℤ)) → b = a

/-- Sequential Kostant cascade recursion in simple-root coordinates, matching `CharTwo.Lattice.Cascade`. -/
inductive Cascade {n : ℕ} (C : Fin n → Fin n → ℤ) (coroot : (Fin n → ℤ) → (Fin n → ℤ)) :
    Finset (Fin n → ℤ) → Finset (Fin n → ℤ) → Prop
  | empty : Cascade C coroot ∅ ∅
  | step {S K : Finset (Fin n → ℤ)} {a : Fin n → ℤ}
      (high : Highest S a)
      (rest : Cascade C coroot (S.filter (fun b => cartanPair C b (coroot a) = 0)) K) :
      Cascade C coroot S (insert a K)

theorem Cascade.subset {n : ℕ} {C : Fin n → Fin n → ℤ} {coroot : (Fin n → ℤ) → (Fin n → ℤ)}
    {S K : Finset (Fin n → ℤ)} (h : Cascade C coroot S K) : K ⊆ S := by
  induction h with
  | empty => exact Finset.Subset.refl _
  | step high _ ih => exact Finset.insert_subset high.1 (ih.trans (Finset.filter_subset _ _))

/-- Reflection product along a pairwise orthogonal subset `K`, written as a sum. -/
def reflectSum {n : ℕ} (C : Fin n → Fin n → ℤ) (coroot : (Fin n → ℤ) → (Fin n → ℤ))
    (K : Finset (Fin n → ℤ)) (x : Fin n → ℤ) : Fin n → ℤ :=
  x - ∑ b ∈ K, cartanPair C x (coroot b) • b

/-- Coordinatewise maximality implies `Highest` whenever all roots in `S` have nonnegative coordinates. -/
theorem highest_of_coord_max {n : ℕ} {S : Finset (Fin n → ℤ)} {a : Fin n → ℤ}
    (hnn : ∀ x ∈ S, ∀ i, 0 ≤ x i) (ha : a ∈ S)
    (hmax : ∀ b ∈ S, (∀ i, a i ≤ b i) → b = a) : Highest S a := by
  refine ⟨ha, fun b hb hba => hmax b hb fun i => ?_⟩
  have hcl : ∀ z ∈ AddSubmonoid.closure (S : Set (Fin n → ℤ)), 0 ≤ z i := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem x hx => exact hnn x hx i
    | zero => exact le_refl 0
    | add x y _ _ hx hy => exact add_nonneg hx hy
  have := hcl (b - a) hba
  change 0 ≤ b i - a i at this
  omega

/-- Symmetrized Gram bilinear form attached to `C` and symmetrizer `sym`. -/
def gramForm {n : ℕ} (C : Fin n → Fin n → ℤ) (sym : Fin n → ℤ) (x y : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, x i * (C i j * sym j) * y j

/-- Helper: positive definiteness of `gramForm` from a linear embedding into `ℤ^m`. -/
theorem posDef_of_embed {n m : ℕ} {C : Fin n → Fin n → ℤ} {sym : Fin n → ℤ}
    (embed : Fin n → Fin m → ℤ) (scale : ℤ) (hscale : 0 < scale)
    (hdot : ∀ i j, ∑ k, embed i k * embed j k = scale * (C i j * sym j))
    (hinj : ∀ x : Fin n → ℤ, (∀ k : Fin m, ∑ i, x i * embed i k = 0) → x = 0) :
    ∀ x : Fin n → ℤ, x ≠ 0 → 0 < gramForm C sym x x := by
  intro x hx
  have hsq : scale * gramForm C sym x x = ∑ k : Fin m, (∑ i, x i * embed i k) ^ 2 := by
    unfold gramForm
    rw [Finset.mul_sum]
    calc
      ∑ i, scale * ∑ j, x i * (C i j * sym j) * x j
        = ∑ i, ∑ j, x i * (scale * (C i j * sym j)) * x j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, ∑ k, (x i * embed i k) * (x j * embed j k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← hdot i j, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, (∑ i, x i * embed i k) ^ 2 := by
          trans (∑ i, ∑ k, ∑ j, (x i * embed i k) * (x j * embed j k))
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hne : ∃ k : Fin m, ∑ i, x i * embed i k ≠ 0 := by
    by_contra! hz
    exact hx (hinj x hz)
  obtain ⟨k, hk⟩ := hne
  have hpos : 0 < ∑ k : Fin m, (∑ i, x i * embed i k) ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
  rw [← hsq] at hpos
  exact pos_of_mul_pos_right hpos hscale.le

/-- Finite reduced crystallographic root system of rank `n` with verified Cartan data,
positive roots/coroots, Kostant cascade, and opposition involution. -/
structure CartanSystem (n : ℕ) where
  C : Fin n → Fin n → ℤ
  diag : ∀ i, C i i = 2
  sym : Fin n → ℤ
  sym_pos : ∀ i, 0 < sym i
  sym_eq : ∀ i j, C i j * sym j = C j i * sym i
  pos_def : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < gramForm C sym x x
  posRoots : Finset (Fin n → ℤ)
  coroot : (Fin n → ℤ) → (Fin n → ℤ)
  simple_mem : ∀ i, unitVec i ∈ posRoots
  simple_coroot : ∀ i, coroot (unitVec i) = unitVec i
  pos_nonneg : ∀ x ∈ posRoots, ∀ i, 0 ≤ x i
  pos_nonzero : ∀ x ∈ posRoots, x ≠ 0
  simple_refl_closed : ∀ i, ∀ x ∈ posRoots, x ≠ unitVec i → simpleRefl C i x ∈ posRoots
  coroot_simple_refl : ∀ i, ∀ x ∈ posRoots, x ≠ unitVec i →
    coroot (simpleRefl C i x) = simpleCorootRefl C i (coroot x)
  cascade : Finset (Fin n → ℤ)
  cascade_valid : Cascade C coroot posRoots cascade
  opp : Equiv.Perm (Fin n)
  opp_involutive : ∀ i, opp (opp i) = i
  w₀_simple : ∀ i, reflectSum C coroot cascade (unitVec i) = -unitVec (opp i)

namespace CartanSystem
variable {n : ℕ} (R : CartanSystem n)

/-- Symmetrized positive-definite bilinear form on simple-root coordinates. -/
def B (x y : Fin n → ℤ) : ℤ := gramForm R.C R.sym x y

/-- Pairing `⟨x, y^∨⟩` of two vectors in simple-root coordinates. -/
def pair (x y : Fin n → ℤ) : ℤ := cartanPair R.C x (R.coroot y)

/-- Reflection across a root `a ∈ R.posRoots`. -/
def rootRefl (a x : Fin n → ℤ) : Fin n → ℤ := x - R.pair x a • a

theorem B_symm (x y : Fin n → ℤ) : R.B x y = R.B y x := by
  unfold B gramForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h := R.sym_eq i j
  calc
    x i * (R.C i j * R.sym j) * y j = y j * (R.C i j * R.sym j) * x i := by ring
    _ = y j * (R.C j i * R.sym i) * x i := by rw [h]

theorem B_add_left (x₁ x₂ y : Fin n → ℤ) : R.B (x₁ + x₂) y = R.B x₁ y + R.B x₂ y := by
  simp only [B, gramForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem B_sub_left (x₁ x₂ y : Fin n → ℤ) : R.B (x₁ - x₂) y = R.B x₁ y - R.B x₂ y := by
  simp only [B, gramForm, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem B_smul_left (k : ℤ) (x y : Fin n → ℤ) : R.B (k • x) y = k * R.B x y := by
  simp only [B, gramForm, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem B_sub_right (x y₁ y₂ : Fin n → ℤ) : R.B x (y₁ - y₂) = R.B x y₁ - R.B x y₂ := by
  rw [R.B_symm, R.B_sub_left, R.B_symm y₁ x, R.B_symm y₂ x]

theorem B_smul_right (k : ℤ) (x y : Fin n → ℤ) : R.B x (k • y) = k * R.B x y := by
  rw [R.B_symm, R.B_smul_left, R.B_symm]

theorem B_nonneg (x : Fin n → ℤ) : 0 ≤ R.B x x := by
  by_cases hx : x = 0
  · subst hx; simp [B, gramForm]
  · exact (R.pos_def x hx).le

theorem B_unitVec_right (x : Fin n → ℤ) (j : Fin n) :
    R.B x (unitVec j) = cartanPair R.C x (unitVec j) * R.sym j := by
  unfold B gramForm
  rw [cartanPair_unitVec_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [unitVec]; ring
  · intro k _ hk; simp [unitVec, hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem B_unitVec_self (j : Fin n) : R.B (unitVec j) (unitVec j) = 2 * R.sym j := by
  rw [R.B_unitVec_right, cartanPair_unitVec_unitVec, R.diag j]

theorem B_simpleRefl_inv (i : Fin n) (x y : Fin n → ℤ) :
    R.B (simpleRefl R.C i x) (simpleRefl R.C i y) = R.B x y := by
  unfold simpleRefl
  rw [R.B_sub_left, R.B_smul_left, R.B_sub_right, R.B_smul_right, R.B_sub_right, R.B_smul_right]
  rw [R.B_unitVec_right x i, R.B_symm (unitVec i) y, R.B_unitVec_right y i, R.B_unitVec_self i]
  ring

theorem C_left_nondeg {x : Fin n → ℤ} (h : ∀ j, cartanPair R.C x (unitVec j) = 0) : x = 0 := by
  by_contra hx
  have hpos : 0 < R.B x x := R.pos_def x hx
  have hzero : R.B x x = 0 := by
    unfold B gramForm
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := h j
    rw [cartanPair_unitVec_right] at hj
    calc
      ∑ i, x i * (R.C i j * R.sym j) * x j = (∑ i, x i * R.C i j) * (R.sym j * x j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hj, zero_mul]
  omega

theorem C_right_nondeg {y : Fin n → ℤ} (h : ∀ i, cartanPair R.C (unitVec i) y = 0) : y = 0 := by
  let p : Fin n → ℤ := fun j => ∏ k ∈ Finset.univ.erase j, R.sym k
  have hp_pos : ∀ j, 0 < p j := fun j => Finset.prod_pos fun k _ => R.sym_pos k
  have hp_mul : ∀ j, p j * R.sym j = ∏ k : Fin n, R.sym k := fun j => by
    unfold p
    rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  let x : Fin n → ℤ := fun j => p j * y j
  have hx : x = 0 := by
    apply R.C_left_nondeg
    intro i
    rw [cartanPair_unitVec_right]
    have hi := h i
    rw [cartanPair_unitVec_left] at hi
    have hmul : R.sym i * ∑ j, x j * R.C j i = (∏ k : Fin n, R.sym k) * ∑ j, R.C i j * y j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs := R.sym_eq i j
      have hpm := hp_mul j
      calc
        R.sym i * (x j * R.C j i) = p j * y j * (R.C j i * R.sym i) := by unfold x; ring
        _ = p j * y j * (R.C i j * R.sym j) := by rw [← hs]
        _ = (p j * R.sym j) * (R.C i j * y j) := by ring
        _ = (∏ k : Fin n, R.sym k) * (R.C i j * y j) := by rw [hpm]
    rw [hi, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (R.sym_pos i).ne'
  funext j
  have hxj : p j * y j = 0 := congrFun hx j
  exact (mul_eq_zero.mp hxj).resolve_left (hp_pos j).ne'

/-- Every non-simple positive root admits a simple reflection strictly reducing `coordSum`. -/
theorem pos_descent {x : Fin n → ℤ} (hx : x ∈ R.posRoots) :
    (∃ i, x = unitVec i) ∨
    ∃ i, x ≠ unitVec i ∧ 0 < cartanPair R.C x (unitVec i) ∧
      simpleRefl R.C i x ∈ R.posRoots ∧ coordSum (simpleRefl R.C i x) < coordSum x := by
  by_cases hs : ∃ i, x = unitVec i
  · exact Or.inl hs
  push Not at hs
  right
  have hpos : 0 < R.B x x := R.pos_def x (R.pos_nonzero x hx)
  have hsum : R.B x x = ∑ j, x j * (cartanPair R.C x (unitVec j) * R.sym j) := by
    unfold B gramForm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cartanPair_unitVec_right, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at hpos
  have hex : ∃ i, 0 < cartanPair R.C x (unitVec i) := by
    by_contra! hle
    have hle0 : ∑ j, x j * (cartanPair R.C x (unitVec j) * R.sym j) ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (R.pos_nonneg x hx j)
          (mul_nonpos_of_nonpos_of_nonneg (hle j) (R.sym_pos j).le)
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hs i, hi, R.simple_refl_closed i x hx (hs i), ?_⟩
  rw [coordSum_simpleRefl]
  omega

/-- Strong induction principle on `R.posRoots` along simple reflections. -/
theorem posRoots_induction {P : (Fin n → ℤ) → Prop}
    (hsimple : ∀ i, P (unitVec i))
    (hstep : ∀ i x, x ∈ R.posRoots → x ≠ unitVec i → P x → P (simpleRefl R.C i x)) :
    ∀ x ∈ R.posRoots, P x := by
  intro x hx
  have aux : ∀ k : ℕ, ∀ y ∈ R.posRoots, (coordSum y).toNat ≤ k → P y := by
    intro k
    induction k with
    | zero =>
      intro y hy hk
      have hp := coordSum_pos_of_nonneg (R.pos_nonneg y hy) (R.pos_nonzero y hy)
      omega
    | succ k ih =>
      intro y hy hk
      rcases R.pos_descent hy with ⟨i, rfl⟩ | ⟨i, hne, hpair, hy', hlt⟩
      · exact hsimple i
      · have hne' : simpleRefl R.C i y ≠ unitVec i := by
          intro he
          have := congrArg (simpleRefl R.C i) he
          rw [simpleRefl_involutive R.diag, simpleRefl_self R.diag] at this
          have h0 := R.pos_nonneg y hy i
          have h1 := congrFun this i
          simp [unitVec] at h1
          omega
        have hpy' : P (simpleRefl R.C i y) := ih _ hy' (by
          have hp := coordSum_pos_of_nonneg (R.pos_nonneg _ hy') (R.pos_nonzero _ hy')
          omega)
        have hback := hstep i (simpleRefl R.C i y) hy' hne' hpy'
        rwa [simpleRefl_involutive R.diag] at hback
  exact aux (coordSum x).toNat x hx le_rfl

/-- Relation between the invariant Gram form and the coroot pairing for every positive root. -/
theorem B_pair {a : Fin n → ℤ} (ha : a ∈ R.posRoots) (x : Fin n → ℤ) :
    R.pair x a * R.B a a = 2 * R.B x a := by
  revert x
  refine R.posRoots_induction (P := fun a => ∀ x, R.pair x a * R.B a a = 2 * R.B x a) ?_ ?_ a ha
  · intro i x
    unfold pair
    rw [R.simple_coroot i, R.B_unitVec_self, R.B_unitVec_right]
    ring
  · intro i y hy hne ih x
    unfold pair
    rw [R.coroot_simple_refl i y hy hne, ← cartanPair_simpleRefl, R.B_simpleRefl_inv]
    have h1 := ih (simpleRefl R.C i x)
    unfold pair at h1
    rw [h1, ← R.B_simpleRefl_inv i (simpleRefl R.C i x) y, simpleRefl_involutive R.diag]

theorem pair_self_two {a : Fin n → ℤ} (ha : a ∈ R.posRoots) : R.pair a a = 2 := by
  have h := R.B_pair ha a
  have hpos := R.pos_def a (R.pos_nonzero a ha)
  change 0 < R.B a a at hpos
  nlinarith

theorem pair_zero_iff {a b : Fin n → ℤ} (ha : a ∈ R.posRoots) (hb : b ∈ R.posRoots) :
    R.pair a b = 0 ↔ R.pair b a = 0 := by
  have h1 := (R.pos_def a (R.pos_nonzero a ha)).ne'
  have h2 := (R.pos_def b (R.pos_nonzero b hb)).ne'
  change R.B a a ≠ 0 at h1
  change R.B b b ≠ 0 at h2
  have hb' := R.B_pair hb a
  have ha' := R.B_pair ha b
  rw [R.B_symm b a] at ha'
  constructor <;> intro h
  · rw [h, zero_mul] at hb'
    have hB : R.B a b = 0 := by omega
    rw [hB, mul_zero] at ha'
    exact (mul_eq_zero.mp ha').resolve_right h1
  · rw [h, zero_mul] at ha'
    have hB : R.B a b = 0 := by omega
    rw [hB, mul_zero] at hb'
    exact (mul_eq_zero.mp hb').resolve_right h2

theorem pair_pos_iff {a b : Fin n → ℤ} (ha : a ∈ R.posRoots) (hb : b ∈ R.posRoots) :
    0 < R.pair a b ↔ 0 < R.pair b a := by
  have h1 := R.pos_def a (R.pos_nonzero a ha)
  have h2 := R.pos_def b (R.pos_nonzero b hb)
  change 0 < R.B a a at h1
  change 0 < R.B b b at h2
  have hb' := R.B_pair hb a
  have ha' := R.B_pair ha b
  rw [R.B_symm b a] at ha'
  constructor <;> intro h
  · have : 0 < R.B a b := by nlinarith
    nlinarith
  · have : 0 < R.B a b := by nlinarith
    nlinarith

theorem rootRefl_simpleRefl {i : Fin n} {a : Fin n → ℤ} (ha : a ∈ R.posRoots)
    (hne : a ≠ unitVec i) (x : Fin n → ℤ) :
    R.rootRefl (simpleRefl R.C i a) x = simpleRefl R.C i (R.rootRefl a (simpleRefl R.C i x)) := by
  unfold rootRefl pair
  rw [R.coroot_simple_refl i a ha hne, ← cartanPair_simpleRefl]
  unfold simpleRefl
  simp only [cartanPair_sub_left, cartanPair_smul_left, cartanPair_unitVec_unitVec, R.diag i]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem rootRefl_neg {a : Fin n → ℤ} (x : Fin n → ℤ) :
    R.rootRefl a (-x) = -R.rootRefl a x := by
  unfold rootRefl pair
  rw [cartanPair_neg_left, neg_smul, sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]

theorem rootRefl_self {a : Fin n → ℤ} (ha : a ∈ R.posRoots) :
    R.rootRefl a a = -a := by
  unfold rootRefl
  rw [R.pair_self_two ha]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem rootRefl_involutive {a : Fin n → ℤ} (ha : a ∈ R.posRoots) (x : Fin n → ℤ) :
    R.rootRefl a (R.rootRefl a x) = x := by
  unfold rootRefl pair
  rw [cartanPair_sub_left, cartanPair_smul_left]
  have h2 : cartanPair R.C a (R.coroot a) = 2 := R.pair_self_two ha
  rw [h2]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The positive root system is closed (up to sign) under every root reflection `s_α`. -/
theorem rootRefl_closed {a : Fin n → ℤ} (ha : a ∈ R.posRoots) :
    ∀ b ∈ R.posRoots, R.rootRefl a b ∈ R.posRoots ∨ -R.rootRefl a b ∈ R.posRoots := by
  have hs_pm : ∀ (i : Fin n) (x : Fin n → ℤ),
      (x ∈ R.posRoots ∨ -x ∈ R.posRoots) →
      (simpleRefl R.C i x ∈ R.posRoots ∨ -simpleRefl R.C i x ∈ R.posRoots) := by
    intro i x hx
    rcases hx with hp | hn
    · by_cases he : x = unitVec i
      · subst he; right; rw [simpleRefl_self R.diag, neg_neg]; exact R.simple_mem i
      · left; exact R.simple_refl_closed i x hp he
    · by_cases he : -x = unitVec i
      · left
        have hx' : x = -unitVec i := neg_eq_iff_eq_neg.mp he
        rw [hx', simpleRefl_neg, simpleRefl_self R.diag, neg_neg]
        exact R.simple_mem i
      · right
        rw [← simpleRefl_neg]
        exact R.simple_refl_closed i (-x) hn he
  have hall : ∀ x ∈ R.posRoots, ∀ y : Fin n → ℤ,
      (y ∈ R.posRoots ∨ -y ∈ R.posRoots) →
      R.rootRefl x y ∈ R.posRoots ∨ -R.rootRefl x y ∈ R.posRoots := by
    intro x hx
    refine R.posRoots_induction
      (P := fun x => ∀ y, (y ∈ R.posRoots ∨ -y ∈ R.posRoots) →
        R.rootRefl x y ∈ R.posRoots ∨ -R.rootRefl x y ∈ R.posRoots) ?_ ?_ x hx
    · intro i y hy
      have hEq : R.rootRefl (unitVec i) y = simpleRefl R.C i y := by
        unfold rootRefl pair simpleRefl
        rw [R.simple_coroot i]
      rw [hEq]
      exact hs_pm i y hy
    · intro i x' hx' hne ih y hy
      rw [R.rootRefl_simpleRefl hx' hne]
      exact hs_pm i _ (ih _ (hs_pm i y hy))
  intro b hb
  exact hall a ha b (Or.inl hb)

/-- Sum of cascade coroots `η = ∑_{β ∈ cascade} β^∨` in simple-coroot coordinates. -/
def η : Fin n → ℤ := ∑ b ∈ R.cascade, R.coroot b

/-- Sum of all positive coroots `2ρ^∨ = ∑_{α ∈ Φ⁺} α^∨` in simple-coroot coordinates. -/
def twiceRho : Fin n → ℤ := ∑ b ∈ R.posRoots, R.coroot b

/-- Cohomological degree `d(ω_i) = ⟨ω_i, η⟩` of the `i`-th fundamental weight. -/
def fundDegree (i : Fin n) : ℤ := R.η i

/-- Height `h(ω_i) = ⟨ω_i, 2ρ^∨⟩` of the `i`-th fundamental weight. -/
def fundHeight (i : Fin n) : ℤ := R.twiceRho i

/-- Degree of a weight given in fundamental-weight coordinates. -/
def weightDegree (c : Fin n → ℤ) : ℤ := ∑ i, c i * R.fundDegree i

/-- Height of a weight given in fundamental-weight coordinates. -/
def weightHeight (c : Fin n → ℤ) : ℤ := ∑ i, c i * R.fundHeight i

/-- Opposition-invariant (self-dual) weights in fundamental-weight coordinates. -/
def SelfDual (c : Fin n → ℤ) : Prop := ∀ i, c (R.opp i) = c i

/-- Dominant self-dual weights in fundamental-weight coordinates `ℕ^n`. -/
def DomSelfDual (c : Fin n → ℕ) : Prop := ∀ i, c (R.opp i) = c i

/-- Canonical representatives of the opposition orbits on `Fin n`. -/
def repSet : Finset (Fin n) := Finset.univ.filter (fun i => i ≤ R.opp i)

/-- Number of opposition orbits `r = rk_ℤ Γ`. -/
def orbitCount : ℕ := R.repSet.card

/-- Number of positive roots `N = |Φ⁺|`. -/
def N : ℕ := R.posRoots.card

/-- Krull dimension invariant `D = N + r`. -/
def D : ℕ := R.N + R.orbitCount

/-- Longest Weyl element action on simple-root coordinates, given by the cascade reflection sum. -/
def w₀ (x : Fin n → ℤ) : Fin n → ℤ := reflectSum R.C R.coroot R.cascade x

end CartanSystem
end CharTwo.DegreeTable
