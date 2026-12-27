import CharTwo.ExampleSpinPfaffian
import CharTwo.DegreeTableB

/-!
# Example 10.8, Case 3: Simply Connected `B_n` (`n ≥ 3`, Spin Weight `λ = ω_n`)

For EVERY `n ≥ 3` in type `B_n` with spin fundamental weight `λ = ω_n` (`index n - 1`),
let `m = halfB n = (n + 1) / 2` (so `2 * m = n + n % 2`):
* `typeB_spin_multiset_characterization`: EVERY multiset of `⌈n/2⌉` positive roots of `B_n`
  summing to `2ω_n = e_0 + … + e_{n-1}` is duplicate-free, consists of pairwise orthogonal
  disjoint pairs `e_i + e_j` plus (for odd `n`) one singleton `e_i`, and every coroot pairs
  to `1` with `ω_n`.
* `matchingToPartB`: canonical bijection `PerfectMatching (halfB n) ≃ ↥(minPartSet (typeB n) ω_n)`,
  giving cardinality `(2 * ⌈n/2⌉ - 1)!!`.
* `typeB_partPoly_eq_pfaffian`: equality of `partPoly`, `partPolyQB`, `partPolyBorel` with
  `pfaffian` of the `(n + n % 2) × (n + n % 2)` alternating matrix `(c_{e_i + e_j})_{i ≠ j}`
  (with appended last column/row `(c_{e_i})` and zero last diagonal entry when `n` is odd).
* `typeB_pfaffian_cocycle`: direct proof for ALL `n ≥ 3` that this Pfaffian is a `dQ`-cocycle
  on full `so_{2n+1}` (`chevDer = 0`) and on `B₁⁻` (`borelDer = 0`), is `U`-invariant under
  every positive root subgroup `x_α(t)`, and evaluates to `1` on the Kostant cascade element.
* `typeB_4j1_spin_cocycle`: specialization to `B_{4j+1}` (`j ≥ 1`), giving an explicit nonzero
  cocycle of weight `2ω_{4j+1}` in the first nonzero odd degree `2j + 1`, paired with
  `DegreeTable.typeB_4j1_first_odd_cohomology`.
* `typeB3_spin_explicit`, `typeB4_spin_explicit`: explicit `B₃` and `B₄` degree-2, 3-term
  Pfaffian classes on `B₁⁻` and on full `so_7`, `so_9`.
-/
namespace CharTwo.Spin
open CharTwo CharTwo.DegreeTable MvPolynomial
noncomputable section
set_option autoImplicit false

/-! ### Augmented Euclidean coordinates and unified edge roots for `B_n` -/

/-- Half-size `⌈n/2⌉ = (n + 1) / 2` so `2 * halfB n = n + n % 2`. -/
abbrev halfB (n : ℕ) : ℕ := (n + 1) / 2

/-- The spin fundamental weight `ω_n` (`index n - 1`) in `typeB n` (`n ≥ 3`). -/
def spinWeightB (n : ℕ) (hn : 3 ≤ n) : Fin n → ℤ :=
  unitVec ⟨n - 1, by omega⟩

/-- The augmented Euclidean vector `epsB n i`: `e_i` for `i < n`, and `0` for the dummy
vertex `i = n` (which exists precisely when `n` is odd). -/
def epsB (n : ℕ) (i : Fin (2 * halfB n)) (k : Fin n) : ℤ :=
  if k.val = i.val then 1 else 0

/-- Linearity of `vecB` over finite sums, addition, negation, and scalar multiplication. -/
private theorem vecB_add (n : ℕ) (x y : Fin n → ℤ) (k : Fin n) :
    vecB n (x + y) k = vecB n x k + vecB n y k := by
  simp only [vecB, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem vecB_sub (n : ℕ) (x y : Fin n → ℤ) (k : Fin n) :
    vecB n (x - y) k = vecB n x k - vecB n y k := by
  simp only [vecB, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem vecB_neg (n : ℕ) (x : Fin n → ℤ) (k : Fin n) :
    vecB n (-x) k = -vecB n x k := by
  simp only [vecB, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem vecB_smul (n : ℕ) (c : ℤ) (x : Fin n → ℤ) (k : Fin n) :
    vecB n (c • x) k = c * vecB n x k := by
  simp only [vecB, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem vecB_sum (n : ℕ) {ι : Type} (S : Finset ι) (f : ι → Fin n → ℤ) (k : Fin n) :
    vecB n (∑ x ∈ S, f x) k = ∑ x ∈ S, vecB n (f x) k := by
  unfold vecB
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem vecB_multiset_sum (n : ℕ) (M : Multiset (Fin n → ℤ)) (k : Fin n) :
    vecB n M.sum k = (M.map (fun x => vecB n x k)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [vecB]
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, vecB_add, ih]

/-- Ambient `e`-coordinate sum `∑ k, vecB n x k`. -/
private def eSumB (n : ℕ) (x : Fin n → ℤ) : ℤ :=
  ∑ k : Fin n, vecB n x k

private theorem eSumB_rootMinusB (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) :
    eSumB n (rootMinusB n a b) = 0 := by
  unfold eSumB
  simp_rw [vecB_rootMinusB n hab hbn, Finset.sum_sub_distrib]
  have hs : ∀ u : ℕ, u < n → ∑ k : Fin n, (if k.val = u then (1 : ℤ) else 0) = 1 := fun u hu => by
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp
    · intro k _ hk; exact ite_eq_right (fun h => hk (Fin.ext h))
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs a (by omega), hs b hbn, sub_self]

private theorem eSumB_rootOneB (n : ℕ) {a : ℕ} (han : a < n) :
    eSumB n (rootOneB n a) = 1 := by
  unfold eSumB
  simp_rw [vecB_rootOneB n han]
  rw [Finset.sum_eq_single ⟨a, han⟩]
  · simp
  · intro k _ hk; exact ite_eq_right (fun h => hk (Fin.ext h))
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem eSumB_rootPlusB (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) :
    eSumB n (rootPlusB n a b) = 2 := by
  unfold eSumB
  simp_rw [vecB_rootPlusB n hab hbn, Finset.sum_add_distrib]
  have hs : ∀ u : ℕ, u < n → ∑ k : Fin n, (if k.val = u then (1 : ℤ) else 0) = 1 := fun u hu => by
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp
    · intro k _ hk; exact ite_eq_right (fun h => hk (Fin.ext h))
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs a (by omega), hs b hbn]; norm_num

private theorem vecB_bounds_of_isSignedRoot {n : ℕ} {x : Fin n → ℤ}
    (hx : IsSignedRoot (typeB n) x) :
    (∀ k : Fin n, -1 ≤ vecB n x k ∧ vecB n x k ≤ 1) ∧
    (∑ k : Fin n, vecB n x k ^ 2) ≤ 2 := by
  have hpos : ∀ y ∈ posRootsB n,
      (∀ k : Fin n, -1 ≤ vecB n y k ∧ vecB n y k ≤ 1) ∧
      (∑ k : Fin n, vecB n y k ^ 2) ≤ 2 := by
    intro y hy
    rcases (mem_posRootsB n y).mp hy with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
    · refine ⟨fun k => ?_, by rw [vecB_normSq_rootMinusB n hab hbn]⟩
      rw [vecB_rootMinusB n hab hbn]; split_ifs <;> omega
    · refine ⟨fun k => ?_, by rw [vecB_normSq_rootPlusB n hab hbn]⟩
      rw [vecB_rootPlusB n hab hbn]; split_ifs <;> omega
    · refine ⟨fun k => ?_, by rw [vecB_normSq_rootOneB n han]; omega⟩
      rw [vecB_rootOneB n han]; split_ifs <;> omega
  rcases hx with hx | hx
  · exact hpos x hx
  · obtain ⟨h1, h2⟩ := hpos (-x) hx
    refine ⟨fun k => ?_, ?_⟩
    · have hk := h1 k; rw [vecB_neg] at hk; omega
    · have heq : (∑ k : Fin n, vecB n x k ^ 2) = ∑ k : Fin n, vecB n (-x) k ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [vecB_neg]; ring
      rw [heq]; exact h2

private theorem eSumB_le_two_of_posRoot {n : ℕ} {x : Fin n → ℤ} (hx : x ∈ posRootsB n) :
    0 ≤ eSumB n x ∧ eSumB n x ≤ 2 := by
  rcases (mem_posRootsB n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
  · rw [eSumB_rootMinusB n hab hbn]; omega
  · rw [eSumB_rootPlusB n hab hbn]; omega
  · rw [eSumB_rootOneB n han]; omega

/-- The positive root `edgeRootB n i j hij` of `B_n` with `vecB = epsB n i + epsB n j`:
`e_i + e_j` if `i, j < n`, or `e_i` (resp. `e_j`) if `j = n` (resp. `i = n`) for odd `n`. -/
def edgeRootB (n : ℕ) (i j : Fin (2 * halfB n)) (hij : i ≠ j) : ↥(typeB n).posRoots :=
  if hmax : max i.val j.val < n then
    ⟨rootPlusB n (min i.val j.val) (max i.val j.val),
      (mem_posRootsB n _).mpr (Or.inr (Or.inl ⟨min i.val j.val, max i.val j.val, by
        have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega, hmax, rfl⟩))⟩
  else
    ⟨rootOneB n (min i.val j.val),
      (mem_posRootsB n _).mpr (Or.inr (Or.inr ⟨min i.val j.val, by
        have h1 := i.isLt; have h2 := j.isLt
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        unfold halfB at h1 h2; omega, rfl⟩))⟩

theorem vecB_edgeRootB (n : ℕ) {i j : Fin (2 * halfB n)} (hij : i ≠ j) (k : Fin n) :
    vecB n (edgeRootB n i j hij).val k = epsB n i k + epsB n j k := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
  unfold edgeRootB epsB
  by_cases hmax : max i.val j.val < n
  · rw [dite_eq_left hmax]
    rw [vecB_rootPlusB n (by omega) hmax k]
    by_cases hlt : i.val < j.val
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    · have hgt : j.val < i.val := by omega
      rw [min_eq_right hgt.le, max_eq_left hgt.le, add_comm]
  · rw [dite_eq_right hmax]
    unfold halfB at hi hj
    rw [vecB_rootOneB n (by omega) k]
    by_cases hlt : i.val < j.val
    · rw [min_eq_left hlt.le]
      have hjn : j.val = n := by omega
      have hkn : k.val ≠ n := by omega
      rw [hjn, ite_eq_right hkn, add_zero]
    · have hgt : j.val < i.val := by omega
      rw [min_eq_right hgt.le]
      have hin : i.val = n := by omega
      have hkn : k.val ≠ n := by omega
      rw [hin, ite_eq_right hkn, zero_add]

theorem edgeRootB_symm (n : ℕ) {i j : Fin (2 * halfB n)} (hij : i ≠ j) :
    edgeRootB n i j hij = edgeRootB n j i hij.symm := by
  apply Subtype.ext
  apply vecB_injective n
  funext k
  rw [vecB_edgeRootB, vecB_edgeRootB, add_comm]

theorem edgeRootB_eq_iff (n : ℕ) {i₁ j₁ i₂ j₂ : Fin (2 * halfB n)}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    edgeRootB n i₁ j₁ h₁ = edgeRootB n i₂ j₂ h₂ ↔
      (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  constructor
  · intro h
    have hv := fun k => congrFun (congrArg (fun β : ↥(typeB n).posRoots => vecB n β.val) h) k
    have hi1 := i₁.isLt; have hj1 := j₁.isLt; have hi2 := i₂.isLt; have hj2 := j₂.isLt
    have hne1 : i₁.val ≠ j₁.val := fun he => h₁ (Fin.ext he)
    have hne2 : i₂.val ≠ j₂.val := fun he => h₂ (Fin.ext he)
    unfold halfB at hi1 hj1 hi2 hj2
    by_cases h1lt : i₁.val < n
    · have hki := hv ⟨i₁.val, h1lt⟩
      rw [vecB_edgeRootB, vecB_edgeRootB] at hki
      unfold epsB at hki; dsimp only at hki
      have hi1_eq : i₁ = i₂ ∨ i₁ = j₂ := by
        split_ifs at hki <;> first | exact Or.inl (Fin.ext (by omega)) | exact Or.inr (Fin.ext (by omega))
      rcases hi1_eq with rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        by_cases hj1lt : j₁.val < n
        · have hkj := hv ⟨j₁.val, hj1lt⟩
          rw [vecB_edgeRootB, vecB_edgeRootB] at hkj
          unfold epsB at hkj; dsimp only at hkj
          split_ifs at hkj <;> exact Fin.ext (by omega)
        · by_cases hj2lt : j₂.val < n
          · have hkj := hv ⟨j₂.val, hj2lt⟩
            rw [vecB_edgeRootB, vecB_edgeRootB] at hkj
            unfold epsB at hkj; dsimp only at hkj
            split_ifs at hkj <;> omega
          · exact Fin.ext (by omega)
      · right; refine ⟨rfl, ?_⟩
        by_cases hj1lt : j₁.val < n
        · have hkj := hv ⟨j₁.val, hj1lt⟩
          rw [vecB_edgeRootB, vecB_edgeRootB] at hkj
          unfold epsB at hkj; dsimp only at hkj
          split_ifs at hkj <;> exact Fin.ext (by omega)
        · by_cases hi2lt : i₂.val < n
          · have hkj := hv ⟨i₂.val, hi2lt⟩
            rw [vecB_edgeRootB, vecB_edgeRootB] at hkj
            unfold epsB at hkj; dsimp only at hkj
            split_ifs at hkj <;> omega
          · exact Fin.ext (by omega)
    · have hj1lt : j₁.val < n := by omega
      have hkj := hv ⟨j₁.val, hj1lt⟩
      rw [vecB_edgeRootB, vecB_edgeRootB] at hkj
      unfold epsB at hkj; dsimp only at hkj
      have hj1_eq : j₁ = i₂ ∨ j₁ = j₂ := by
        split_ifs at hkj <;> first | exact Or.inl (Fin.ext (by omega)) | exact Or.inr (Fin.ext (by omega))
      rcases hj1_eq with rfl | rfl
      · right; refine ⟨?_, rfl⟩
        by_cases hj2lt : j₂.val < n
        · have hkj2 := hv ⟨j₂.val, hj2lt⟩
          rw [vecB_edgeRootB, vecB_edgeRootB] at hkj2
          unfold epsB at hkj2; dsimp only at hkj2
          split_ifs at hkj2 <;> omega
        · exact Fin.ext (by omega)
      · left; refine ⟨?_, rfl⟩
        by_cases hi2lt : i₂.val < n
        · have hki2 := hv ⟨i₂.val, hi2lt⟩
          rw [vecB_edgeRootB, vecB_edgeRootB] at hki2
          unfold epsB at hki2; dsimp only at hki2
          split_ifs at hki2 <;> omega
        · exact Fin.ext (by omega)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact edgeRootB_symm n h₁

/-! ### `cascadeSupport`, `twoLamVec`, and multiset partition characterization for `B_n` -/

/-- `twoSpinB n = ∑ i, rootOneB n i` represents `2ω_n = e_0 + … + e_{n-1}`. -/
def twoSpinB (n : ℕ) : Fin n → ℤ :=
  ∑ i : Fin n, rootOneB n i.val

theorem vecB_twoSpinB (n : ℕ) (k : Fin n) : vecB n (twoSpinB n) k = 1 := by
  unfold twoSpinB
  rw [vecB_sum]
  rw [Finset.sum_eq_single k]
  · rw [vecB_rootOneB n k.isLt, ite_eq_left rfl]
  · intro i _ hi
    rw [vecB_rootOneB n i.isLt, ite_eq_right (fun h => hi (Fin.ext h.symm))]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem cartanPair_twoSpinB (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    cartanPair (cartanB n) (twoSpinB n) (unitVec i) =
      if i.val + 1 < n then 0 else 2 := by
  rw [cartanPair_eq_dotB]
  simp_rw [vecB_twoSpinB, one_mul, covecB_unitVec]
  unfold corootEmbedB
  by_cases hi : i.val + 1 < n
  · rw [ite_eq_left hi]
    simp_rw [ite_eq_left hi, Finset.sum_sub_distrib]
    have hs : ∀ u : ℕ, u < n → ∑ k : Fin n, (if k.val = u then (1 : ℤ) else 0) = 1 := fun u hu => by
      rw [Finset.sum_eq_single ⟨u, hu⟩]; · simp
      · intro k _ hk; exact ite_eq_right (fun h => hk (Fin.ext h))
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hs i.val i.isLt, hs (i.val + 1) hi, sub_self]
  · rw [ite_eq_right hi]
    simp_rw [ite_eq_right hi]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp
    · intro k _ hk; exact ite_eq_right (fun h => hk (Fin.ext h))
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem wtPair_unitVec_leftB {n : ℕ} (i : Fin n) (y : Fin n → ℤ) :
    wtPair (unitVec i) y = y i := by
  unfold wtPair unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact description of `cascadeSupport (typeB n) (spinWeightB n hn)`:
the `⌈n/2⌉` roots `e_{2j} + e_{2j+1}` (`0 ≤ j < n / 2`) plus `e_{n-1}` when `n` is odd. -/
private theorem typeB_spin_cascadeSupport_eq (n : ℕ) (hn : 3 ≤ n) :
    cascadeSupport (typeB n) (spinWeightB n hn) =
      (Finset.univ : Finset (Fin (halfB n))).image (fun j =>
        (edgeRootB n ⟨2 * j.val, by have := j.isLt; omega⟩ ⟨2 * j.val + 1, by have := j.isLt; omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).val) := by
  ext x
  simp only [cascadeSupport, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hcas, hpair⟩
    have hcas' : x ∈ cascadeB n := hcas
    unfold cascadeB at hcas'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hcas'
    rcases hcas' with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | hodd
    · refine ⟨⟨j, by unfold halfB; omega⟩, ?_⟩
      apply vecB_injective n; funext k
      rw [vecB_edgeRootB, vecB_rootPlusB n (by omega) (by omega)]
      rfl
    · exfalso
      change wtPair (spinWeightB n hn) (corootB n (rootMinusB n (2 * j) (2 * j + 1))) = 1 at hpair
      rw [spinWeightB, wtPair_unitVec_leftB, corootB_rootMinusB n (by omega) (by omega)] at hpair
      unfold rootMinusB at hpair; dsimp only at hpair
      rw [ite_eq_right (by omega)] at hpair; omega
    · by_cases ho : n % 2 = 1
      · rw [ite_eq_left ho, Finset.mem_singleton] at hodd
        subst hodd
        refine ⟨⟨n / 2, by unfold halfB; omega⟩, ?_⟩
        apply vecB_injective n; funext k
        rw [vecB_edgeRootB, vecB_rootOneB n (by omega)]
        unfold epsB; dsimp only
        have hk := k.isLt; split_ifs <;> omega
      · rw [ite_eq_right ho] at hodd; exact (Finset.notMem_empty _ hodd).elim
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    unfold halfB at hj
    by_cases hlt : 2 * j.val + 1 < n
    · have heq : (edgeRootB n ⟨2 * j.val, by have := j.isLt; omega⟩ ⟨2 * j.val + 1, by have := j.isLt; omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).val =
          rootPlusB n (2 * j.val) (2 * j.val + 1) := by
        apply vecB_injective n; funext k
        rw [vecB_edgeRootB, vecB_rootPlusB n (by omega) hlt]; rfl
      rw [heq]
      refine ⟨?_, ?_⟩
      · show rootPlusB n (2 * j.val) (2 * j.val + 1) ∈ cascadeB n
        unfold cascadeB
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr (by omega), rfl⟩))
      · change wtPair (spinWeightB n hn) (corootB n (rootPlusB n (2 * j.val) (2 * j.val + 1))) = 1
        rw [spinWeightB, wtPair_unitVec_leftB, corootB_rootPlusB n (by omega) hlt]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · have ho : n % 2 = 1 := by omega
      have h2j : 2 * j.val = n - 1 := by omega
      have h2j1 : 2 * j.val + 1 = n := by omega
      have heq : (edgeRootB n ⟨2 * j.val, by have := j.isLt; omega⟩ ⟨2 * j.val + 1, by have := j.isLt; omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).val =
          rootOneB n (n - 1) := by
        apply vecB_injective n; funext k
        rw [vecB_edgeRootB, vecB_rootOneB n (by omega)]
        unfold epsB; dsimp only
        have hk := k.isLt; split_ifs <;> omega
      rw [heq]
      refine ⟨?_, ?_⟩
      · show rootOneB n (n - 1) ∈ cascadeB n
        unfold cascadeB
        exact Finset.mem_union_right _ (by rw [ite_eq_left ho]; exact Finset.mem_singleton_self _)
      · change wtPair (spinWeightB n hn) (corootB n (rootOneB n (n - 1))) = 1
        rw [spinWeightB, wtPair_unitVec_leftB, corootB_rootOneB n (by omega)]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem typeB_spin_cascadeSupport_card (n : ℕ) (hn : 3 ≤ n) :
    (cascadeSupport (typeB n) (spinWeightB n hn)).card = halfB n := by
  rw [typeB_spin_cascadeSupport_eq n hn, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro j₁ j₂ h
  rcases (edgeRootB_eq_iff n _ _).mp (Subtype.ext h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    (have := congrArg Fin.val h1; dsimp at this; exact Fin.ext (by omega))

theorem typeB_spin_twoLamVec (n : ℕ) (hn : 3 ≤ n) :
    twoLamVec (typeB n) (spinWeightB n hn) = twoSpinB n := by
  have htwo_eq : twoLamVec (typeB n) (spinWeightB n hn) =
      ∑ b ∈ cascadeSupport (typeB n) (spinWeightB n hn), b := by
    unfold twoLamVec cascadeSupport
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbP : b ∈ posRootsB n := (typeB n).cascade_valid.subset hb
    rcases (mem_posRootsB n b).mp hbP with ⟨a, c, hac, hcn, rfl⟩ | ⟨a, c, hac, hcn, rfl⟩ | ⟨a, han, rfl⟩
    · have hp : wtPair (spinWeightB n hn) ((typeB n).coroot (rootMinusB n a c)) = 0 := by
        change wtPair (spinWeightB n hn) (corootB n (rootMinusB n a c)) = 0
        rw [spinWeightB, wtPair_unitVec_leftB, corootB_rootMinusB n hac hcn]
        unfold rootMinusB; exact ite_eq_right (by dsimp; omega)
      rw [hp, zero_smul, ite_eq_right (by omega)]
    · have hp : wtPair (spinWeightB n hn) ((typeB n).coroot (rootPlusB n a c)) = 1 := by
        change wtPair (spinWeightB n hn) (corootB n (rootPlusB n a c)) = 1
        rw [spinWeightB, wtPair_unitVec_leftB, corootB_rootPlusB n hac hcn]
        dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hp, one_smul, ite_eq_left rfl]
    · have hp : wtPair (spinWeightB n hn) ((typeB n).coroot (rootOneB n a)) = 1 := by
        change wtPair (spinWeightB n hn) (corootB n (rootOneB n a)) = 1
        rw [spinWeightB, wtPair_unitVec_leftB, corootB_rootOneB n han]
        dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hp, one_smul, ite_eq_left rfl]
  have hinj : Function.Injective (fun j : Fin (halfB n) =>
      (edgeRootB n ⟨2 * j.val, by have := j.isLt; omega⟩ ⟨2 * j.val + 1, by have := j.isLt; omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).val) := by
    intro j₁ j₂ h
    rcases (edgeRootB_eq_iff n _ _).mp (Subtype.ext h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      (have := congrArg Fin.val h1; dsimp at this; exact Fin.ext (by omega))
  apply vecB_injective n
  funext k
  rw [htwo_eq, vecB_sum, vecB_twoSpinB, typeB_spin_cascadeSupport_eq n hn,
    Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hk := k.isLt
  rw [Finset.sum_eq_single (⟨k.val / 2, by unfold halfB; omega⟩ : Fin (halfB n))]
  · rw [vecB_edgeRootB]; unfold epsB; dsimp only; split_ifs <;> omega
  · intro j _ hne
    have hne' : j.val ≠ k.val / 2 := fun h => hne (Fin.ext h)
    rw [vecB_edgeRootB]; unfold epsB; dsimp only; split_ifs <;> omega
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Multiset Characterization for `B_n` (`degrees.tex` L421–426):**
For every `n ≥ 3` and every multiset `M` of `⌈n/2⌉` positive roots of `B_n` summing to
`2ω_n = e_0 + … + e_{n-1}`:
1. `M` is duplicate-free (`M.Nodup`).
2. Every `β ∈ M` pairs to `1` with `ω_n` (`⟨ω_n, β^∨⟩ = 1`) and has `vecB β ∈ {e_a + e_b, e_a}`
   (with at most one `e_a`, occurring only when `n` is odd).
3. Distinct elements of `M` have disjoint `vecB`-supports and are pairwise orthogonal
   (`⟨β, γ^∨⟩ = 0`). -/
theorem typeB_spin_multiset_characterization (n : ℕ) (hn : 3 ≤ n)
    (M : Multiset ↥(typeB n).posRoots) (hcard : M.card = halfB n)
    (hsum : (M.map Subtype.val).sum = twoSpinB n) :
    M.Nodup ∧
    (∀ β ∈ M, wtPair (spinWeightB n hn) (corootB n β.val) = 1 ∧
      ∀ k : Fin n, vecB n β.val k = 0 ∨ vecB n β.val k = 1) ∧
    (∀ β ∈ M, ∀ γ ∈ M, β ≠ γ →
      (∀ k : Fin n, vecB n β.val k * vecB n γ.val k = 0) ∧
      cartanPair (cartanB n) β.val (corootB n γ.val) = 0) ∧
    (∀ β ∈ M, (∃ a b, a < b ∧ b < n ∧ β.val = rootPlusB n a b) ∨
      (n % 2 = 1 ∧ ∃ a, a < n ∧ β.val = rootOneB n a)) := by
  -- 1. eSum of M equals n
  have heSum_M : (M.map (fun β => eSumB n β.val)).sum = (n : ℤ) := by
    have h1 : ∀ N : Multiset ↥(typeB n).posRoots,
        (N.map (fun β => eSumB n β.val)).sum = eSumB n (N.map Subtype.val).sum := by
      intro N
      induction N using Multiset.induction_on with
      | empty => simp [eSumB, vecB]
      | cons β N' ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih]
        unfold eSumB
        simp_rw [vecB_add, Finset.sum_add_distrib]
    rw [h1 M, hsum]
    unfold eSumB
    simp_rw [vecB_twoSpinB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- 2. Every β ∈ M has eSum ≥ 1 (and if n even, eSum = 2)
  have hge1 : ∀ β ∈ M, 1 ≤ eSumB n β.val ∧ (n % 2 = 0 → eSumB n β.val = 2) := by
    intro β hβ
    obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hβ
    rw [Multiset.card_cons] at hcard
    rw [Multiset.map_cons, Multiset.sum_cons] at heSum_M
    have hleN : (N.map (fun γ => eSumB n γ.val)).sum ≤ 2 * (N.card : ℤ) := by
      have aux : ∀ L : Multiset ↥(typeB n).posRoots,
          (L.map (fun γ => eSumB n γ.val)).sum ≤ 2 * (L.card : ℤ) := by
        intro L
        induction L using Multiset.induction_on with
        | empty => simp
        | cons γ L' ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
          have hle2 := (eSumB_le_two_of_posRoot γ.property).2
          push_cast; omega
      exact aux N
    have hle2 := (eSumB_le_two_of_posRoot β.property).2
    unfold halfB at hcard
    constructor <;> omega
  -- 3. Every β ∈ M is rootPlusB or (n odd) rootOneB
  have hclass : ∀ β ∈ M, (∃ a b, a < b ∧ b < n ∧ β.val = rootPlusB n a b) ∨
      (n % 2 = 1 ∧ ∃ a, a < n ∧ β.val = rootOneB n a) := by
    intro β hβ
    obtain ⟨h1, hev⟩ := hge1 β hβ
    rcases (mem_posRootsB n β.val).mp β.property with ⟨a, b, hab, hbn, hv⟩ | ⟨a, b, hab, hbn, hv⟩ | ⟨a, han, hv⟩
    · rw [hv, eSumB_rootMinusB n hab hbn] at h1; omega
    · exact Or.inl ⟨a, b, hab, hbn, hv⟩
    · rw [hv, eSumB_rootOneB n han] at hev
      have ho : n % 2 = 1 := by by_contra h; exact absurd (hev (by omega)) (by omega)
      exact Or.inr ⟨ho, a, han, hv⟩
  -- 4. Hence every β ∈ M has wtPair = 1 and vecB β k ∈ {0, 1}
  have hprops : ∀ β ∈ M, wtPair (spinWeightB n hn) (corootB n β.val) = 1 ∧
      ∀ k : Fin n, vecB n β.val k = 0 ∨ vecB n β.val k = 1 := by
    intro β hβ
    rcases hclass β hβ with ⟨a, b, hab, hbn, hv⟩ | ⟨_, a, han, hv⟩
    · refine ⟨?_, fun k => ?_⟩
      · rw [hv, spinWeightB, wtPair_unitVec_leftB, corootB_rootPlusB n hab hbn]
        dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [hv, vecB_rootPlusB n hab hbn]; split_ifs <;> omega
    · refine ⟨?_, fun k => ?_⟩
      · rw [hv, spinWeightB, wtPair_unitVec_leftB, corootB_rootOneB n han]
        dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [hv, vecB_rootOneB n han]; split_ifs <;> omega
  -- 5. Since vecB β k ≥ 0 and sum over M is 1 for every k, no two copies (even of the same β!) can both have vecB = 1
  have hsum_k : ∀ k : Fin n, (M.map (fun β => vecB n β.val k)).sum = 1 := by
    intro k
    have := congrFun (congrArg (vecB n) hsum) k
    rw [vecB_multiset_sum, Multiset.map_map, vecB_twoSpinB] at this
    exact this
  have hpair_disj : ∀ (N : Multiset ↥(typeB n).posRoots) (β γ : ↥(typeB n).posRoots),
      M = β ::ₘ γ ::ₘ N → ∀ k : Fin n, vecB n β.val k * vecB n γ.val k = 0 := by
    intro N β γ hEq k
    have hk := hsum_k k
    rw [hEq, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons] at hk
    have hnn : 0 ≤ (N.map (fun δ => vecB n δ.val k)).sum := by
      refine Multiset.sum_nonneg fun z hz => ?_
      obtain ⟨δ, hδN, rfl⟩ := Multiset.mem_map.mp hz
      have hδM : δ ∈ M := hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hδN)
      rcases (hprops δ hδM).2 k with h0 | h1 <;> omega
    have hβM : β ∈ M := hEq ▸ Multiset.mem_cons_self _ _
    have hγM : γ ∈ M := hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    rcases (hprops β hβM).2 k with h1 | h1 <;> rcases (hprops γ hγM).2 k with h2 | h2
    · rw [h1, h2]; ring
    · rw [h1, h2]; ring
    · rw [h1, h2]; ring
    · rw [h1, h2] at hk; linarith
  -- 6. Deduce M.Nodup (since every β ∈ M has some k with vecB β k = 1)
  have hnd : M.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro β
    by_contra hgt
    have h2 : 2 ≤ M.count β := by omega
    obtain ⟨N, hEq⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp h2)
    have hEq' : M = β ::ₘ β ::ₘ N := by
      rw [hEq]; simp [Multiset.replicate_succ]
    have hβM : β ∈ M := hEq' ▸ Multiset.mem_cons_self _ _
    have he1 := (hge1 β hβM).1
    have hexk : ∃ k : Fin n, vecB n β.val k = 1 := by
      by_contra hnone
      push Not at hnone
      have h0 : eSumB n β.val = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        exact (hprops β hβM).2 k |>.resolve_right (hnone k)
      omega
    obtain ⟨k, hk1⟩ := hexk
    have h0 := hpair_disj N β β hEq' k
    rw [hk1] at h0; omega
  -- 7. Deduce pairwise orthogonality
  refine ⟨hnd, hprops, fun β hβ γ hγ hne => ?_, hclass⟩
  have h2le : ({β, γ} : Multiset ↥(typeB n).posRoots) ≤ M := by
    have hpair_nd : ({β, γ} : Multiset ↥(typeB n).posRoots).Nodup := by simp [hne]
    rw [Multiset.le_iff_subset hpair_nd]
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨N, hEq⟩ := Multiset.le_iff_exists_add.mp h2le
  have hEq' : M = β ::ₘ γ ::ₘ N := by rw [hEq]; simp
  have hdisj := hpair_disj N β γ hEq'
  refine ⟨hdisj, ?_⟩
  rw [cartanPair_eq_dotB]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hcov : covecB n (corootB n γ.val) k = vecB n γ.val k ∨
      covecB n (corootB n γ.val) k = 2 * vecB n γ.val k := by
    rcases (mem_posRootsB n γ.val).mp γ.property with ⟨a, b, hab, hbn, hv⟩ | ⟨a, b, hab, hbn, hv⟩ | ⟨a, han, hv⟩
    · left; rw [hv]
      have h2 : 2 * covecB n (corootB n (rootMinusB n a b)) k = 2 * vecB n (rootMinusB n a b) k := by
        unfold covecB vecB; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [corootB_rootMinusB n hab hbn i]
        have h := two_mul_embedB n i k
        unfold symB at h; unfold rootMinusB; split_ifs at h ⊢ <;> linarith
      omega
    · left; rw [hv]
      have h2 : 2 * covecB n (corootB n (rootPlusB n a b)) k = 2 * vecB n (rootPlusB n a b) k := by
        unfold covecB vecB; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [corootB_rootPlusB n hab hbn i]
        have h := two_mul_embedB n i k
        unfold symB at h; unfold rootPlusB; split_ifs at h ⊢ <;> linarith
      omega
    · right; rw [hv]
      unfold covecB vecB; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [corootB_rootOneB n han i]
      have h := two_mul_embedB n i k
      unfold symB at h; unfold rootOneB; split_ifs at h ⊢ <;> linarith
  rcases hcov with h | h
  · rw [h, hdisj k]
  · rw [h]; have := hdisj k; ring_nf; linarith

/-! ### Canonical bijection `PerfectMatching (halfB n) ≃ minPartSet (typeB n) ω_n` and Pfaffian -/

/-- The `⌈n/2⌉`-element root set in `B_n` corresponding to a perfect matching `f`. -/
def matchingSetB (n : ℕ) (f : PerfectMatching (halfB n)) : Finset ↥(typeB n).posRoots :=
  (matchingEdges f).attach.image (fun e =>
    edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1))

theorem matchingSetB_inj_edges (n : ℕ) (f : PerfectMatching (halfB n)) :
    Function.Injective (fun e : ↥(matchingEdges f) =>
      edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)) := by
  intro e₁ e₂ h
  have h1 := ((mem_matchingEdges f e₁.val).mp e₁.property).1
  have h2 := ((mem_matchingEdges f e₂.val).mp e₂.property).1
  rcases (edgeRootB_eq_iff n _ _).mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Subtype.ext (Prod.ext ha hb)
  · exfalso; rw [ha, hb] at h1; exact lt_asymm h1 h2

theorem matchingSetB_mem (n : ℕ) (hn : 3 ≤ n) (f : PerfectMatching (halfB n)) :
    matchingSetB n f ∈ minPartSet (typeB n) (spinWeightB n hn) := by
  rw [minPartSet, partSet, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [matchingSetB, Finset.card_image_of_injective _ (matchingSetB_inj_edges n f),
      Finset.card_attach, matchingEdges_card f, typeB_spin_cascadeSupport_card n hn]
  · rw [typeB_spin_twoLamVec n hn]
    apply vecB_injective n
    funext k
    rw [vecB_sum, vecB_twoSpinB, matchingSetB,
      Finset.sum_image (fun _ _ _ _ h => matchingSetB_inj_edges n f h)]
    let k' : Fin (2 * halfB n) := ⟨k.val, by have := k.isLt; unfold halfB; omega⟩
    obtain ⟨e₀, ⟨he₀, hk₀⟩, huniq⟩ := matchingEdges_vertex_unique f k'
    rw [Finset.sum_eq_single ⟨e₀, he₀⟩]
    · rw [vecB_edgeRootB]; unfold epsB
      have hne : e₀.1.val ≠ e₀.2.val := fun h =>
        ne_of_lt ((mem_matchingEdges f e₀).mp he₀).1 (Fin.ext h)
      rcases hk₀ with h1 | h2
      · have h1' : k.val = e₀.1.val := congrArg Fin.val h1.symm
        rw [h1', ite_eq_left rfl, ite_eq_right hne, add_zero]
      · have h2' : k.val = e₀.2.val := congrArg Fin.val h2.symm
        rw [h2', ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
    · intro e _ hne
      rw [vecB_edgeRootB]; unfold epsB
      have hnot : ¬ (e.val.1 = k' ∨ e.val.2 = k') := fun hk => hne (Subtype.ext (huniq e.val ⟨e.property, hk⟩))
      have h1 : k.val ≠ e.val.1.val := fun h => hnot (Or.inl (Fin.ext h.symm))
      have h2 : k.val ≠ e.val.2.val := fun h => hnot (Or.inr (Fin.ext h.symm))
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    · intro h; exact (h (Finset.mem_attach _ _)).elim

/-- **Canonical Bijection for Simply Connected `B_n` (`degrees.tex` L421–428):**
For every `n ≥ 3`, the spin partition sets biject canonically with `PerfectMatching (halfB n)`. -/
def matchingToPartB (n : ℕ) (hn : 3 ≤ n) :
    PerfectMatching (halfB n) ≃ ↥(minPartSet (typeB n) (spinWeightB n hn)) :=
  Equiv.ofBijective (fun f => ⟨matchingSetB n f, matchingSetB_mem n hn f⟩) ⟨
    by
      intro f₁ f₂ h
      have hS : matchingSetB n f₁ = matchingSetB n f₂ := congrArg Subtype.val h
      apply matchingEdges_inj
      ext e
      constructor
      · intro he
        have hm : edgeRootB n e.1 e.2 (ne_of_lt ((mem_matchingEdges f₁ e).mp he).1) ∈ matchingSetB n f₂ := by
          rw [← hS]; exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e, he⟩)
        obtain ⟨⟨e', he'⟩, _, hEq⟩ := Finset.mem_image.mp hm
        have h1 := ((mem_matchingEdges f₁ e).mp he).1
        have h2 := ((mem_matchingEdges f₂ e').mp he').1
        rcases (edgeRootB_eq_iff n _ _).mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have : e' = e := Prod.ext ha hb; exact this ▸ he'
        · exfalso; rw [ha, hb] at h2; exact lt_asymm h2 h1
      · intro he
        have hm : edgeRootB n e.1 e.2 (ne_of_lt ((mem_matchingEdges f₂ e).mp he).1) ∈ matchingSetB n f₁ := by
          rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e, he⟩)
        obtain ⟨⟨e', he'⟩, _, hEq⟩ := Finset.mem_image.mp hm
        have h1 := ((mem_matchingEdges f₁ e').mp he').1
        have h2 := ((mem_matchingEdges f₂ e).mp he).1
        rcases (edgeRootB_eq_iff n _ _).mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have : e' = e := Prod.ext ha hb; exact this ▸ he'
        · exfalso; rw [ha, hb] at h1; exact lt_asymm h1 h2,
    by
      rintro ⟨S, hS⟩
      rw [minPartSet, partSet, Finset.mem_filter] at hS
      obtain ⟨_, hScard, hSsum⟩ := hS
      rw [typeB_spin_cascadeSupport_card n hn] at hScard
      rw [typeB_spin_twoLamVec n hn] at hSsum
      have hMcard : S.val.card = halfB n := hScard
      have hMsum : (S.val.map Subtype.val).sum = twoSpinB n := hSsum
      obtain ⟨_, hprops, _, hclass⟩ := typeB_spin_multiset_characterization n hn S.val hMcard hMsum
      -- Every β ∈ S is edgeRootB n i j for some i < j in Fin (2 * halfB n)
      have hedge : ∀ β ∈ S, ∃ i j : Fin (2 * halfB n), ∃ hij : i < j,
          β = edgeRootB n i j (ne_of_lt hij) := by
        intro β hβ
        rcases hclass β hβ with ⟨a, b, hab, hbn, hval⟩ | ⟨ho, a, han, hval⟩
        · refine ⟨⟨a, by unfold halfB; omega⟩, ⟨b, by unfold halfB; omega⟩, hab, Subtype.ext ?_⟩
          apply vecB_injective n; funext k
          rw [hval, vecB_rootPlusB n hab hbn, vecB_edgeRootB]; rfl
        · refine ⟨⟨a, by unfold halfB; omega⟩, ⟨n, by unfold halfB; omega⟩, han, Subtype.ext ?_⟩
          apply vecB_injective n; funext k
          rw [hval, vecB_rootOneB n han, vecB_edgeRootB]
          unfold epsB; dsimp only
          have hk_ne : k.val ≠ n := by have := k.isLt; omega
          rw [ite_eq_right hk_ne, add_zero]
      -- Each k < n belongs to a unique β ∈ S
      have huniq_lt : ∀ k : Fin n, ∃! j : Fin (2 * halfB n),
          ∃ hkj : (⟨k.val, by have := k.isLt; unfold halfB; omega⟩ : Fin (2 * halfB n)) ≠ j,
            edgeRootB n ⟨k.val, by have := k.isLt; unfold halfB; omega⟩ j hkj ∈ S := by
        intro k
        let k' : Fin (2 * halfB n) := ⟨k.val, by have := k.isLt; unfold halfB; omega⟩
        have hvec := congrFun (congrArg (vecB n) hSsum) k
        rw [vecB_sum, vecB_twoSpinB] at hvec
        have hterm : ∀ β ∈ S, vecB n β.val k = if vecB n β.val k = 1 then 1 else 0 := by
          intro β hβ
          rcases (hprops β hβ).2 k with h | h <;> simp [h]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole] at hvec
        have hcard1 : (S.filter (fun β => vecB n β.val k = 1)).card = 1 := by omega
        obtain ⟨β₀, hβ₀eq⟩ := Finset.card_eq_one.mp hcard1
        have hβ₀f : β₀ ∈ S.filter (fun β => vecB n β.val k = 1) := by
          rw [hβ₀eq]; exact Finset.mem_singleton_self β₀
        obtain ⟨hβ₀S, hβ₀v⟩ := Finset.mem_filter.mp hβ₀f
        obtain ⟨i, j, hij, hβ₀p⟩ := hedge β₀ hβ₀S
        rw [hβ₀p, vecB_edgeRootB] at hβ₀v
        unfold epsB at hβ₀v
        have hki_or_kj : k' = i ∨ k' = j := by
          by_cases h1 : k.val = i.val
          · exact Or.inl (Fin.ext h1)
          · by_cases h2 : k.val = j.val
            · exact Or.inr (Fin.ext h2)
            · rw [ite_eq_right h1, ite_eq_right h2] at hβ₀v; omega
        obtain ⟨partner, hkp, hmem_p⟩ : ∃ p : Fin (2 * halfB n), ∃ hkp : k' ≠ p,
            edgeRootB n k' p hkp ∈ S := by
          rcases hki_or_kj with rfl | rfl
          · exact ⟨j, ne_of_lt hij, hβ₀p ▸ hβ₀S⟩
          · exact ⟨i, (ne_of_lt hij).symm, (edgeRootB_symm n (ne_of_lt hij).symm ▸ hβ₀p) ▸ hβ₀S⟩
        refine ⟨partner, ⟨hkp, hmem_p⟩, fun p' ⟨hkp', hmem_p'⟩ => ?_⟩
        have hf1 : edgeRootB n k' partner hkp ∈ S.filter (fun β => vecB n β.val k = 1) := by
          refine Finset.mem_filter.mpr ⟨hmem_p, ?_⟩
          rw [vecB_edgeRootB]; unfold epsB
          rw [ite_eq_left rfl, ite_eq_right (fun h => hkp (Fin.ext h)), add_zero]
        have hf2 : edgeRootB n k' p' hkp' ∈ S.filter (fun β => vecB n β.val k = 1) := by
          refine Finset.mem_filter.mpr ⟨hmem_p', ?_⟩
          rw [vecB_edgeRootB]; unfold epsB
          rw [ite_eq_left rfl, ite_eq_right (fun h => hkp' (Fin.ext h)), add_zero]
        rw [hβ₀eq, Finset.mem_singleton] at hf1 hf2
        rcases (edgeRootB_eq_iff n _ _).mp (hf2.trans hf1.symm) with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact (hkp' h.symm).elim
      -- If n is odd, the dummy vertex n also belongs to a unique β ∈ S (the unique rootOneB in S)
      have huniq_all : ∀ k : Fin (2 * halfB n), ∃! j : Fin (2 * halfB n),
          ∃ hkj : k ≠ j, edgeRootB n k j hkj ∈ S := by
        intro k
        by_cases hk : k.val < n
        · exact huniq_lt ⟨k.val, hk⟩
        · have hkn : k.val = n := by have := k.isLt; unfold halfB at this; omega
          have ho : n % 2 = 1 := by have := k.isLt; unfold halfB at this; omega
          -- Exactly one β ∈ S has eSum = 1 (the unique rootOneB)
          have hsum_e : ∑ β ∈ S, eSumB n β.val = (n : ℤ) := by
            have h1 : ∑ β ∈ S, eSumB n β.val = eSumB n (∑ β ∈ S, β.val) := by
              unfold eSumB; simp_rw [vecB_sum]; exact Finset.sum_comm
            rw [h1, hSsum]; unfold eSumB
            simp_rw [vecB_twoSpinB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
          have h2sub : ∀ β ∈ S, eSumB n β.val = if eSumB n β.val = 1 then 1 else 2 := by
            intro β hβ
            rcases hclass β hβ with ⟨a, b, hab, hbn, hv⟩ | ⟨_, a, han, hv⟩
            · rw [hv, eSumB_rootPlusB n hab hbn]; simp
            · rw [hv, eSumB_rootOneB n han]; simp
          rw [Finset.sum_congr rfl h2sub] at hsum_e
          have hsplit : ∑ β ∈ S, (if eSumB n β.val = 1 then (1 : ℤ) else 2) =
              2 * (S.card : ℤ) - ((S.filter (fun β => eSumB n β.val = 1)).card : ℤ) := by
            have : ∀ β ∈ S, (if eSumB n β.val = 1 then (1 : ℤ) else 2) =
                2 - (if eSumB n β.val = 1 then 1 else 0) := fun _ _ => by split_ifs <;> omega
            rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const,
              nsmul_eq_mul, mul_comm, Finset.sum_boole]
          rw [hsplit, hScard] at hsum_e
          have hcard1 : (S.filter (fun β => eSumB n β.val = 1)).card = 1 := by unfold halfB at hsum_e; omega
          obtain ⟨β₀, hβ₀eq⟩ := Finset.card_eq_one.mp hcard1
          have hβ₀f : β₀ ∈ S.filter (fun β => eSumB n β.val = 1) := by
            rw [hβ₀eq]; exact Finset.mem_singleton_self β₀
          obtain ⟨hβ₀S, hβ₀e⟩ := Finset.mem_filter.mp hβ₀f
          rcases hclass β₀ hβ₀S with ⟨a, b, hab, hbn, hv⟩ | ⟨_, a, han, hv⟩
          · rw [hv, eSumB_rootPlusB n hab hbn] at hβ₀e; omega
          · let pa : Fin (2 * halfB n) := ⟨a, by unfold halfB; omega⟩
            have hka : k ≠ pa := fun h => by have := congrArg Fin.val h; dsimp [pa] at this; omega
            have hmem_a : edgeRootB n k pa hka ∈ S := by
              have hEq : edgeRootB n k pa hka = β₀ := by
                apply Subtype.ext; apply vecB_injective n; funext m
                rw [hv, vecB_rootOneB n han, vecB_edgeRootB]
                unfold epsB; dsimp only [pa]; rw [hkn, ite_eq_right (by have := m.isLt; omega), zero_add]
              exact hEq ▸ hβ₀S
            refine ⟨pa, ⟨hka, hmem_a⟩, fun p' ⟨hkp', hmem_p'⟩ => ?_⟩
            have hp'_lt : p'.val < n := by
              have := p'.isLt; have hne : k.val ≠ p'.val := fun h => hkp' (Fin.ext h)
              unfold halfB at this; omega
            have he1 : eSumB n (edgeRootB n k p' hkp').val = 1 := by
              have hEq : (edgeRootB n k p' hkp').val = rootOneB n p'.val := by
                apply vecB_injective n; funext m
                rw [vecB_edgeRootB, vecB_rootOneB n hp'_lt]
                unfold epsB; rw [hkn, ite_eq_right (by have := m.isLt; omega), zero_add]
              rw [hEq, eSumB_rootOneB n hp'_lt]
            have hf1 : edgeRootB n k pa hka ∈ S.filter (fun β => eSumB n β.val = 1) := by
              refine Finset.mem_filter.mpr ⟨hmem_a, ?_⟩
              have hEq : edgeRootB n k pa hka = β₀ := by
                apply Subtype.ext; apply vecB_injective n; funext m
                rw [hv, vecB_rootOneB n han, vecB_edgeRootB]
                unfold epsB; dsimp only [pa]; rw [hkn, ite_eq_right (by have := m.isLt; omega), zero_add]
              rw [hEq]; exact hβ₀e
            have hf2 : edgeRootB n k p' hkp' ∈ S.filter (fun β => eSumB n β.val = 1) :=
              Finset.mem_filter.mpr ⟨hmem_p', he1⟩
            rw [hβ₀eq, Finset.mem_singleton] at hf1 hf2
            rcases (edgeRootB_eq_iff n _ _).mp (hf2.trans hf1.symm) with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact (hkp' h.symm).elim
      let fn : Fin (2 * halfB n) → Fin (2 * halfB n) := fun k => (huniq_all k).choose
      have hfn_ne : ∀ k, fn k ≠ k := fun k => (huniq_all k).choose_spec.1.choose.symm
      have hfn_mem : ∀ k, edgeRootB n k (fn k) (hfn_ne k).symm ∈ S :=
        fun k => (huniq_all k).choose_spec.1.choose_spec
      have hfn_inv : ∀ k, fn (fn k) = k := by
        intro k
        have hmem' : edgeRootB n (fn k) k (hfn_ne k) ∈ S :=
          (edgeRootB_symm n (hfn_ne k)).symm ▸ hfn_mem k
        exact ((huniq_all (fn k)).choose_spec.2 k ⟨hfn_ne k, hmem'⟩).symm
      let f : PerfectMatching (halfB n) :=
        ⟨{ toFun := fn, invFun := fn, left_inv := hfn_inv, right_inv := hfn_inv }, hfn_inv, hfn_ne⟩
      refine ⟨f, Subtype.ext ?_⟩
      change matchingSetB n f = S
      have hsub : matchingSetB n f ⊆ S := by
        intro β hβ
        obtain ⟨⟨⟨a, b⟩, hab⟩, _, rfl⟩ := Finset.mem_image.mp hβ
        obtain ⟨_, hfab⟩ := (mem_matchingEdges f (a, b)).mp hab
        change fn a = b at hfab
        subst hfab
        exact hfn_mem a
      have hcard_eq : (matchingSetB n f).card = S.card := by
        rw [matchingSetB, Finset.card_image_of_injective _ (matchingSetB_inj_edges n f),
          Finset.card_attach, matchingEdges_card f, hScard]
      exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge⟩

/-- Cardinality of the spin partition set for `B_n` (`n ≥ 3`) is `(2 * ⌈n/2⌉ - 1)!!`. -/
theorem typeB_spin_partSet_card (n : ℕ) (hn : 3 ≤ n) :
    (minPartSet (typeB n) (spinWeightB n hn)).card = doubleFactorial (2 * halfB n - 1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (matchingToPartB n hn), card_perfectMatching]

/-- The `(n + n % 2) × (n + n % 2)` alternating matrix of coordinates for `B_n` in `Sym(so_{2n+1}^*)`:
entry `(i, j)` (`i ≠ j`) is `c_{e_i + e_j}` for `i, j < n`, and `c_{e_i}` (resp. `c_{e_j}`)
when `j = n` (resp. `i = n`) for odd `n`, with `0` on the diagonal. -/
def pfaffianMatrixB (K : Type) [Field K] (n : ℕ) :
    Matrix (Fin (2 * halfB n)) (Fin (2 * halfB n)) (MvPolynomial (ChevIdx (typeB n)) K) :=
  fun i j => if hij : i ≠ j then negVar (typeB n) K (edgeRootB n i j hij) else 0

/-- The `(n + n % 2) × (n + n % 2)` alternating matrix in `Q_B`. -/
def pfaffianMatrixBQB (K : Type) [Field K] (n : ℕ) :
    Matrix (Fin (2 * halfB n)) (Fin (2 * halfB n)) (MvPolynomial ↥(typeB n).posRoots K) :=
  fun i j => if hij : i ≠ j then X (edgeRootB n i j hij) else 0

/-- The `(n + n % 2) × (n + n % 2)` alternating matrix on `B₁⁻`. -/
def pfaffianMatrixBBorel (K : Type) [Field K] (n : ℕ) :
    Matrix (Fin (2 * halfB n)) (Fin (2 * halfB n)) (MvPolynomial (BorelIdx (typeB n)) K) :=
  fun i j => if hij : i ≠ j then X (Sum.inr (edgeRootB n i j hij)) else 0

private theorem sum_minPartSetB_eq_pfaffian {R : Type} [CommRing R]
    (n : ℕ) (hn : 3 ≤ n) (g : ↥(typeB n).posRoots → R) :
    ∑ S ∈ minPartSet (typeB n) (spinWeightB n hn), ∏ β ∈ S, g β =
      pfaffian (fun i j : Fin (2 * halfB n) => if hij : i ≠ j then g (edgeRootB n i j hij) else 0) := by
  unfold pfaffian
  rw [← Finset.sum_attach (minPartSet (typeB n) (spinWeightB n hn))]
  symm
  refine Fintype.sum_equiv (matchingToPartB n hn) _ _ fun f => ?_
  change (∏ e ∈ matchingEdges f, if hij : e.1 ≠ e.2 then g (edgeRootB n e.1 e.2 hij) else 0) =
    ∏ β ∈ matchingSetB n f, g β
  rw [matchingSetB, Finset.prod_image (fun _ _ _ _ h => matchingSetB_inj_edges n f h),
    ← Finset.prod_attach (matchingEdges f)]
  refine Finset.prod_congr rfl fun e _ => ?_
  exact dite_eq_left (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)

/-- **Pfaffian Formula for Simply Connected `B_n` (`ex:spin`, `degrees.tex` L421–428):**
For every `n ≥ 3`, the spin partition polynomial equals the Pfaffian of the
`(n + n % 2) × (n + n % 2)` alternating matrix in `Sym(so_{2n+1}^*)`, `Q_B`, and `B₁⁻`. -/
theorem typeB_partPoly_eq_pfaffian (K : Type) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    partPoly (typeB n) K (minPartSet (typeB n) (spinWeightB n hn)) =
      pfaffian (pfaffianMatrixB K n) ∧
    partPolyQB (typeB n) K (minPartSet (typeB n) (spinWeightB n hn)) =
      pfaffian (pfaffianMatrixBQB K n) ∧
    partPolyBorel (typeB n) K (minPartSet (typeB n) (spinWeightB n hn)) =
      pfaffian (pfaffianMatrixBBorel K n) :=
  ⟨sum_minPartSetB_eq_pfaffian n hn (negVar (typeB n) K),
   sum_minPartSetB_eq_pfaffian n hn X,
   sum_minPartSetB_eq_pfaffian n hn (fun β => X (Sum.inr β))⟩

/-! ### Direct char-2 cocycle, `U`-invariance, and cascade evaluation for ALL `B_n` (`n ≥ 3`) -/

/-- For any edge root `β = edgeRootB n a b` (`a < b`), every `{x, y} ∈ negSplits (typeB n) β`
is of the form `{rootMinusB n u k, edgeRootB n k v}` with `(u, v) ∈ {(a, b), (b, a)}` and
`u.val < k.val < n` and `k ≠ v`. -/
private theorem typeB_negSplits_edgeRoot (n : ℕ) {a b : Fin (2 * halfB n)} (hab : a < b) :
    negSplits (typeB n) (edgeRootB n a b (ne_of_lt hab)) =
      ((Finset.univ : Finset (Fin (2 * halfB n) × Fin (2 * halfB n))).filter fun q =>
        ((q.1 = a ∧ q.2 ≠ b) ∨ (q.1 = b ∧ q.2 ≠ a)) ∧ q.1.val < q.2.val ∧ q.2.val < n).attach.image
        (fun (q : ↥((Finset.univ : Finset (Fin (2 * halfB n) × Fin (2 * halfB n))).filter fun q =>
            ((q.1 = a ∧ q.2 ≠ b) ∨ (q.1 = b ∧ q.2 ≠ a)) ∧ q.1.val < q.2.val ∧ q.2.val < n)) =>
          have hq := (Finset.mem_filter.mp q.property)
          have hlt : q.val.1.val < q.val.2.val := hq.2.2.1
          have hkn : q.val.2.val < n := hq.2.2.2
          let rM : ↥(typeB n).posRoots := ⟨rootMinusB n q.val.1.val q.val.2.val,
            (mem_posRootsB n _).mpr (Or.inl ⟨q.val.1.val, q.val.2.val, hlt, hkn, rfl⟩)⟩
          let v : Fin (2 * halfB n) := if q.val.1 = a then b else a
          have hkv : q.val.2 ≠ v := by
            dsimp only [v]
            rcases hq.2.1 with ⟨h1, hne⟩ | ⟨h1, hne⟩
            · rw [h1, ite_eq_left rfl]; exact hne
            · rw [h1, ite_eq_right (ne_of_gt hab)]; exact hne
          ({rM, edgeRootB n q.val.2 v hkv} : Finset ↥(typeB n).posRoots)) := by
  classical
  have hne_ab : a ≠ b := ne_of_lt hab
  ext p
  simp only [negSplits, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_image, Finset.mem_attach, Subtype.exists]
  constructor
  · rintro ⟨hcard, hsum, hnodiff⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.sum_pair hxy] at hsum
    have hnd : ¬ IsSignedRoot (typeB n) (x.val - y.val) :=
      hnodiff x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxy
    -- Classify (x, y) by eSumB
    have hsum_e : eSumB n x.val + eSumB n y.val = eSumB n (edgeRootB n a b hne_ab).val := by
      unfold eSumB; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← vecB_add, hsum]
    have h012 : ∀ z : ↥(typeB n).posRoots, eSumB n z.val = 0 ∨ eSumB n z.val = 1 ∨ eSumB n z.val = 2 := by
      intro z
      have := eSumB_le_two_of_posRoot z.property; omega
    -- Helper: extract (u, k) from a rootMinusB + edgeRootB pair
    have hfrom_mk : ∀ (r₁ r₂ : ↥(typeB n).posRoots),
        r₁.val + r₂.val = (edgeRootB n a b hne_ab).val →
        (∃ p q, p < q ∧ q < n ∧ r₁.val = rootMinusB n p q) →
        ∃ (u k : Fin (2 * halfB n))
          (hq : ((u = a ∧ k ≠ b) ∨ (u = b ∧ k ≠ a)) ∧ u.val < k.val ∧ k.val < n),
          r₁ = ⟨rootMinusB n u.val k.val, (mem_posRootsB n _).mpr (Or.inl ⟨u.val, k.val, hq.2.1, hq.2.2, rfl⟩)⟩ ∧
          r₂ = edgeRootB n k (if u = a then b else a) (by
            rcases hq.1 with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
            · rw [ite_eq_left rfl]; exact hne
            · rw [ite_eq_right (ne_of_gt hab)]; exact hne) := by
      rintro r₁ r₂ hrsum ⟨p, q, hpq, hqn, hr₁⟩
      have hvec : ∀ m : Fin n, vecB n r₂.val m =
          epsB n a m + epsB n b m - ((if m.val = p then 1 else 0) - (if m.val = q then 1 else 0)) := by
        intro m
        have h := congrFun (congrArg (vecB n) hrsum) m
        rw [vecB_add, hr₁, vecB_rootMinusB n hpq hqn, vecB_edgeRootB] at h
        omega
      -- Evaluate at m = p: vecB r₂ p = epsB a p + epsB b p - 1 ≥ 0 (since eSum r₂ ≥ 1)
      have hre2 : eSumB n r₂.val = eSumB n (edgeRootB n a b hne_ab).val := by
        have h1 : eSumB n r₁.val + eSumB n r₂.val = eSumB n (edgeRootB n a b hne_ab).val := by
          unfold eSumB; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by rw [← vecB_add, hrsum]
        rw [hr₁, eSumB_rootMinusB n hpq hqn, zero_add] at h1; exact h1
      have hr2_nn : ∀ m : Fin n, 0 ≤ vecB n r₂.val m := by
        rcases (mem_posRootsB n r₂.val).mp r₂.property with ⟨c, d, hcd, hdn, hv⟩ | ⟨c, d, hcd, hdn, hv⟩ | ⟨c, hcn, hv⟩
        · exfalso
          rw [hv, eSumB_rootMinusB n hcd hdn] at hre2
          have ha_lt : a.val < n := by
            have := a.isLt; have := b.isLt; have hlt : a.val < b.val := hab
            unfold halfB at *; omega
          have he_pos : 1 ≤ eSumB n (edgeRootB n a b hne_ab).val := by
            unfold eSumB; simp_rw [vecB_edgeRootB]
            have h1 := Finset.single_le_sum (f := fun m : Fin n => epsB n a m + epsB n b m)
              (fun m _ => by unfold epsB; split_ifs <;> omega) (Finset.mem_univ ⟨a.val, ha_lt⟩)
            have hge : 1 ≤ epsB n a ⟨a.val, ha_lt⟩ + epsB n b ⟨a.val, ha_lt⟩ := by
              unfold epsB; dsimp only; split_ifs <;> omega
            exact hge.trans h1
          omega
        · intro m; rw [hv, vecB_rootPlusB n hcd hdn]; split_ifs <;> omega
        · intro m; rw [hv, vecB_rootOneB n hcn]; split_ifs <;> omega
      have hp_mem : p = a.val ∨ p = b.val := by
        have hv := hvec ⟨p, by omega⟩
        have hnn := hr2_nn ⟨p, by omega⟩
        unfold epsB at hv; dsimp only at hv
        split_ifs at hv <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)
      let u : Fin (2 * halfB n) := ⟨p, by unfold halfB; omega⟩
      let k : Fin (2 * halfB n) := ⟨q, by unfold halfB; omega⟩
      have hu_ab : u = a ∨ u = b := by
        rcases hp_mem with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hkq_ne_other : (u = a ∧ k ≠ b) ∨ (u = b ∧ k ≠ a) := by
        rcases hu_ab with hu_eq | hu_eq
        · left; refine ⟨hu_eq, fun hkb => ?_⟩
          have hpeq : p = a.val := congrArg Fin.val hu_eq
          have hqeq : q = b.val := congrArg Fin.val hkb
          have hvq := hvec ⟨q, hqn⟩
          have hbnd := (vecB_bounds_of_isSignedRoot (Or.inl r₂.property)).1 ⟨q, hqn⟩
          unfold epsB at hvq; dsimp only at hvq
          split_ifs at hvq <;> omega
        · right; refine ⟨hu_eq, fun hka => ?_⟩
          have hpeq : p = b.val := congrArg Fin.val hu_eq
          have hqeq : q = a.val := congrArg Fin.val hka
          have hvq := hvec ⟨q, hqn⟩
          have hbnd := (vecB_bounds_of_isSignedRoot (Or.inl r₂.property)).1 ⟨q, hqn⟩
          unfold epsB at hvq; dsimp only at hvq
          split_ifs at hvq <;> omega
      have hq_cond : ((u = a ∧ k ≠ b) ∨ (u = b ∧ k ≠ a)) ∧ u.val < k.val ∧ k.val < n :=
        ⟨hkq_ne_other, hpq, hqn⟩
      refine ⟨u, k, hq_cond, Subtype.ext hr₁, Subtype.ext (vecB_injective n (funext fun m => ?_))⟩
      rw [hvec m, vecB_edgeRootB]
      unfold epsB
      rcases hu_ab with hu_eq | hu_eq
      · have hpeq : p = a.val := congrArg Fin.val hu_eq
        rw [hu_eq, ite_eq_left rfl]; dsimp only [k]; split_ifs <;> omega
      · have hpeq : p = b.val := congrArg Fin.val hu_eq
        rw [hu_eq, ite_eq_right (ne_of_gt hab)]; dsimp only [k]; split_ifs <;> omega
    -- Now check eSum of x and y
    rcases (mem_posRootsB n x.val).mp x.property with ⟨p, q, hpq, hqn, hx⟩ | ⟨p, q, hpq, hqn, hx⟩ | ⟨p, hpn, hx⟩
    · obtain ⟨u, k, hq, hx_eq, hy_eq⟩ := hfrom_mk x y hsum ⟨p, q, hpq, hqn, hx⟩
      refine ⟨(u, k), ⟨Finset.mem_univ _, hq⟩, by rw [← hx_eq, ← hy_eq]⟩
    · rcases (mem_posRootsB n y.val).mp y.property with ⟨r, s, hrs, hsn, hy⟩ | ⟨r, s, hrs, hsn, hy⟩ | ⟨r, hrn, hy⟩
      · obtain ⟨u, k, hq, hy_eq, hx_eq⟩ := hfrom_mk y x (add_comm x.val y.val ▸ hsum) ⟨r, s, hrs, hsn, hy⟩
        refine ⟨(u, k), ⟨Finset.mem_univ _, hq⟩, ?_⟩
        rw [← hy_eq, ← hx_eq, Finset.pair_comm]
      · exfalso
        rw [hx, eSumB_rootPlusB n hpq hqn, hy, eSumB_rootPlusB n hrs hsn] at hsum_e
        have := (eSumB_le_two_of_posRoot (edgeRootB n a b hne_ab).property).2; omega
      · exfalso
        rw [hx, eSumB_rootPlusB n hpq hqn, hy, eSumB_rootOneB n hrn] at hsum_e
        have := (eSumB_le_two_of_posRoot (edgeRootB n a b hne_ab).property).2; omega
    · rcases (mem_posRootsB n y.val).mp y.property with ⟨r, s, hrs, hsn, hy⟩ | ⟨r, s, hrs, hsn, hy⟩ | ⟨r, hrn, hy⟩
      · obtain ⟨u, k, hq, hy_eq, hx_eq⟩ := hfrom_mk y x (add_comm x.val y.val ▸ hsum) ⟨r, s, hrs, hsn, hy⟩
        refine ⟨(u, k), ⟨Finset.mem_univ _, hq⟩, ?_⟩
        rw [← hy_eq, ← hx_eq, Finset.pair_comm]
      · exfalso
        rw [hx, eSumB_rootOneB n hpn, hy, eSumB_rootPlusB n hrs hsn] at hsum_e
        have := (eSumB_le_two_of_posRoot (edgeRootB n a b hne_ab).property).2; omega
      · -- x = e_p, y = e_r: x - y = e_p - e_r IS a signed root! Contradiction with hnd!
        exfalso; apply hnd
        have hpr : p ≠ r := fun h => hxy (Subtype.ext (by rw [hx, hy, h]))
        by_cases hlt : p < r
        · left
          have hEq : x.val - y.val = rootMinusB n p r := by
            apply vecB_injective n; funext m
            rw [vecB_sub, hx, hy, vecB_rootOneB n hpn, vecB_rootOneB n hrn, vecB_rootMinusB n hlt hrn]
          rw [hEq]; exact (mem_posRootsB n _).mpr (Or.inl ⟨p, r, hlt, hrn, rfl⟩)
        · right
          have hgt : r < p := by omega
          have hEq : -(x.val - y.val) = rootMinusB n r p := by
            apply vecB_injective n; funext m
            rw [vecB_neg, vecB_sub, hx, hy, vecB_rootOneB n hpn, vecB_rootOneB n hrn, vecB_rootMinusB n hgt hpn]
            ring
          rw [hEq]; exact (mem_posRootsB n _).mpr (Or.inl ⟨r, p, hgt, hpn, rfl⟩)
  · rintro ⟨⟨u, k⟩, hq_mem, rfl⟩
    obtain ⟨_, hcond, huk, hkn⟩ := hq_mem
    dsimp only at hcond huk hkn
    let rM : ↥(typeB n).posRoots := ⟨rootMinusB n u.val k.val,
      (mem_posRootsB n _).mpr (Or.inl ⟨u.val, k.val, huk, hkn, rfl⟩)⟩
    let v : Fin (2 * halfB n) := if u = a then b else a
    have hkv : k ≠ v := by
      dsimp only [v]
      rcases hcond with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · rw [ite_eq_left rfl]; exact hne
      · rw [ite_eq_right (ne_of_gt hab)]; exact hne
    let rE : ↥(typeB n).posRoots := edgeRootB n k v hkv
    have hne_pair : rM ≠ rE := by
      intro h
      have he := congrArg (fun r : ↥(typeB n).posRoots => eSumB n r.val) h
      rw [show eSumB n rM.val = 0 from eSumB_rootMinusB n huk hkn] at he
      have hpos : 1 ≤ eSumB n rE.val := by
        unfold eSumB
        have h1 := Finset.single_le_sum (f := fun m : Fin n => vecB n rE.val m)
          (fun m _ => by rw [vecB_edgeRootB]; unfold epsB; split_ifs <;> omega) (Finset.mem_univ ⟨k.val, hkn⟩)
        rw [vecB_edgeRootB] at h1; unfold epsB at h1; dsimp only at h1; split_ifs at h1 <;> omega
      omega
    have hsum_eq : rM.val + rE.val = (edgeRootB n a b hne_ab).val := by
      apply vecB_injective n; funext m
      rw [vecB_add, vecB_rootMinusB n huk hkn, vecB_edgeRootB, vecB_edgeRootB]
      unfold epsB
      rcases hcond with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hv : v = b := by simp only [v, h1, ↓reduceIte]
        simp only [h1, hv]; split_ifs <;> omega
      · have hv : v = a := by simp only [v, h1, ite_eq_right (ne_of_gt hab)]
        simp only [h1, hv]; split_ifs <;> omega
    have hnodiff_pair : ¬ IsSignedRoot (typeB n) (rM.val - rE.val) := by
      intro hsr
      have hb := (vecB_bounds_of_isSignedRoot hsr).1 ⟨k.val, hkn⟩
      rw [vecB_sub, vecB_rootMinusB n huk hkn, vecB_edgeRootB] at hb
      unfold epsB at hb; dsimp only at hb
      have hne_uk : k.val ≠ u.val := by omega
      have hne_kv : k.val ≠ v.val := fun h => hkv (Fin.ext h)
      split_ifs at hb <;> omega
    refine ⟨Finset.card_pair hne_pair, by rw [Finset.sum_pair hne_pair, hsum_eq], ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hnodiff_pair
    · intro hsr; apply hnodiff_pair
      rwa [show rM.val - rE.val = -(rE.val - rM.val) by abel, isSignedRoot_neg_iff]
    · exact (hxy rfl).elim

/-- Characterization of `β + α ∈ posRootsB n` and `stringUp` for `β = edgeRootB n a b` (`a < b`)
and EVERY positive root `α ∈ posRootsB n`. -/
private theorem typeB_edgeRoot_add_posRoot (n : ℕ) {a b : Fin (2 * halfB n)} (hab : a < b)
    (α : ↥(typeB n).posRoots) :
    ¬ IsSignedRoot (typeB n) ((edgeRootB n a b (ne_of_lt hab)).val + (2 : ℤ) • α.val) ∧
    (edgeRootB n a b (ne_of_lt hab)).val + (2 : ℤ) • α.val ∉ (typeB n).posRoots ∧
    (edgeRootB n a b (ne_of_lt hab)).val + (3 : ℤ) • α.val ∉ (typeB n).posRoots ∧
    ((edgeRootB n a b (ne_of_lt hab)).val + α.val ∈ (typeB n).posRoots ↔
      (∃ p q : Fin (2 * halfB n), p < q ∧ q.val < n ∧ α.val = rootMinusB n p.val q.val ∧
        ((q = a ∧ p ≠ b) ∨ (q = b ∧ p ≠ a))) ∨
      (n % 2 = 1 ∧ b.val = n ∧ ∃ p : Fin (2 * halfB n), p.val < n ∧ p ≠ a ∧
        α.val = rootOneB n p.val)) := by
  have hne_ab : a ≠ b := ne_of_lt hab
  let β := edgeRootB n a b hne_ab
  have hβ_nn : ∀ m : Fin n, 0 ≤ vecB n β.val m := fun m => by
    rw [vecB_edgeRootB]; unfold epsB; split_ifs <;> omega
  have hno2 : ¬ IsSignedRoot (typeB n) (β.val + (2 : ℤ) • α.val) := by
    intro hsr
    have hb := (vecB_bounds_of_isSignedRoot hsr).1
    rcases (mem_posRootsB n α.val).mp α.property with ⟨p, q, hpq, hqn, hα⟩ | ⟨p, q, hpq, hqn, hα⟩ | ⟨p, hpn, hα⟩
    · have hp := hb ⟨p, by omega⟩
      rw [vecB_add, vecB_smul, hα, vecB_rootMinusB n hpq hqn] at hp
      have h0 := hβ_nn ⟨p, by omega⟩; dsimp only at hp; split_ifs at hp <;> omega
    · have hp := hb ⟨p, by omega⟩
      rw [vecB_add, vecB_smul, hα, vecB_rootPlusB n hpq hqn] at hp
      have h0 := hβ_nn ⟨p, by omega⟩; dsimp only at hp; split_ifs at hp <;> omega
    · have hp := hb ⟨p, hpn⟩
      rw [vecB_add, vecB_smul, hα, vecB_rootOneB n hpn] at hp
      have h0 := hβ_nn ⟨p, hpn⟩; dsimp only at hp; split_ifs at hp <;> omega
  have hno3 : β.val + (3 : ℤ) • α.val ∉ (typeB n).posRoots := by
    intro hmem
    have hb := (vecB_bounds_of_isSignedRoot (Or.inl hmem)).1
    rcases (mem_posRootsB n α.val).mp α.property with ⟨p, q, hpq, hqn, hα⟩ | ⟨p, q, hpq, hqn, hα⟩ | ⟨p, hpn, hα⟩
    · have hp := hb ⟨p, by omega⟩
      rw [vecB_add, vecB_smul, hα, vecB_rootMinusB n hpq hqn] at hp
      have h0 := hβ_nn ⟨p, by omega⟩; dsimp only at hp; split_ifs at hp <;> omega
    · have hp := hb ⟨p, by omega⟩
      rw [vecB_add, vecB_smul, hα, vecB_rootPlusB n hpq hqn] at hp
      have h0 := hβ_nn ⟨p, by omega⟩; dsimp only at hp; split_ifs at hp <;> omega
    · have hp := hb ⟨p, hpn⟩
      rw [vecB_add, vecB_smul, hα, vecB_rootOneB n hpn] at hp
      have h0 := hβ_nn ⟨p, hpn⟩; dsimp only at hp; split_ifs at hp <;> omega
  refine ⟨hno2, fun h => hno2 (Or.inl h), hno3, ?_⟩
  constructor
  · intro hmem
    have hb := vecB_bounds_of_isSignedRoot (Or.inl hmem)
    have he := (eSumB_le_two_of_posRoot hmem).2
    have hsum_e : eSumB n (β.val + α.val) = eSumB n β.val + eSumB n α.val := by
      unfold eSumB; simp_rw [vecB_add, Finset.sum_add_distrib]
    have ha_lt : a.val < n := by
      have := a.isLt; have := b.isLt; have : a.val < b.val := hab; unfold halfB at *; omega
    rcases (mem_posRootsB n α.val).mp α.property with ⟨p, q, hpq, hqn, hα⟩ | ⟨p, q, hpq, hqn, hα⟩ | ⟨p, hpn, hα⟩
    · left
      let p' : Fin (2 * halfB n) := ⟨p, by unfold halfB; omega⟩
      let q' : Fin (2 * halfB n) := ⟨q, by unfold halfB; omega⟩
      have hp_not : p' ≠ a ∧ p' ≠ b := by
        constructor <;> intro hEq
        · have hp1 := hb.1 ⟨p, by omega⟩
          rw [vecB_add, vecB_edgeRootB, hα, vecB_rootMinusB n hpq hqn] at hp1
          unfold epsB at hp1; dsimp only at hp1
          have : p = a.val := congrArg Fin.val hEq
          split_ifs at hp1 <;> omega
        · have hp1 := hb.1 ⟨p, by omega⟩
          rw [vecB_add, vecB_edgeRootB, hα, vecB_rootMinusB n hpq hqn] at hp1
          unfold epsB at hp1; dsimp only at hp1
          have : p = b.val := congrArg Fin.val hEq
          split_ifs at hp1 <;> omega
      have hq_in : q' = a ∨ q' = b := by
        by_contra hnot
        push Not at hnot
        have hq_na : q ≠ a.val := fun h => hnot.1 (Fin.ext h)
        have hq_nb : q ≠ b.val := fun h => hnot.2 (Fin.ext h)
        have hp_na : p ≠ a.val := fun h => hp_not.1 (Fin.ext h)
        -- Three distinct coordinates a, p, q each have squared entry ≥ 1 → norm² ≥ 3 > 2!
        have hsq : ∀ m ∈ ({⟨a.val, ha_lt⟩, ⟨p, by omega⟩, ⟨q, hqn⟩} : Finset (Fin n)),
            1 ≤ vecB n (β.val + α.val) m ^ 2 := by
          have hab_ne : a.val ≠ b.val := fun h => hne_ab (Fin.ext h)
          intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;>
            (rw [vecB_add, vecB_edgeRootB, hα, vecB_rootMinusB n hpq hqn];
             unfold epsB; dsimp only; split_ifs <;> first | nlinarith | omega)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun m : Fin n => vecB n (β.val + α.val) m ^ 2)
          (Finset.subset_univ ({⟨a.val, ha_lt⟩, ⟨p, by omega⟩, ⟨q, hqn⟩} : Finset (Fin n)))
          (fun m _ _ => sq_nonneg _)
        have hge3 : 3 ≤ ∑ m ∈ ({⟨a.val, ha_lt⟩, ⟨p, by omega⟩, ⟨q, hqn⟩} : Finset (Fin n)),
            vecB n (β.val + α.val) m ^ 2 := by
          have h12 : (⟨a.val, ha_lt⟩ : Fin n) ≠ ⟨p, by omega⟩ := fun h => hp_na (congrArg Fin.val h).symm
          have h13 : (⟨a.val, ha_lt⟩ : Fin n) ≠ ⟨q, hqn⟩ := fun h => hq_na (congrArg Fin.val h).symm
          have h23 : (⟨p, by omega⟩ : Fin n) ≠ ⟨q, hqn⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton]
          have := hsq ⟨a.val, ha_lt⟩ (by simp)
          have := hsq ⟨p, by omega⟩ (by simp)
          have := hsq ⟨q, hqn⟩ (by simp)
          omega
        linarith [hb.2]
      exact ⟨p', q', hpq, hqn, hα, hq_in.elim (fun h => Or.inl ⟨h, hp_not.2⟩) (fun h => Or.inr ⟨h, hp_not.1⟩)⟩
    · exfalso
      rw [hsum_e, hα, eSumB_rootPlusB n hpq hqn] at he
      have heβ : 1 ≤ eSumB n β.val := by
        unfold eSumB
        have h1 := Finset.single_le_sum (f := fun m : Fin n => vecB n β.val m)
          (fun m _ => hβ_nn m) (Finset.mem_univ ⟨a.val, ha_lt⟩)
        rw [vecB_edgeRootB] at h1; unfold epsB at h1; dsimp only at h1; split_ifs at h1 <;> omega
      omega
    · right
      rw [hsum_e, hα, eSumB_rootOneB n hpn] at he
      have hbn : ¬ b.val < n := by
        intro hblt
        have hEq : β.val = rootPlusB n a.val b.val := by
          apply vecB_injective n; funext m
          rw [vecB_edgeRootB, vecB_rootPlusB n hab hblt]; rfl
        rw [hEq, eSumB_rootPlusB n hab hblt] at he; omega
      have hbeq : b.val = n := by have := b.isLt; unfold halfB at this; omega
      have ho : n % 2 = 1 := by have := b.isLt; unfold halfB at this; omega
      have hpa : p ≠ a.val := by
        intro hEq
        have hp1 := hb.1 ⟨p, hpn⟩
        rw [vecB_add, vecB_edgeRootB, hα, vecB_rootOneB n hpn] at hp1
        unfold epsB at hp1; dsimp only at hp1
        split_ifs at hp1 <;> omega
      exact ⟨ho, hbeq, ⟨p, by unfold halfB; omega⟩, hpn, fun h => hpa (congrArg Fin.val h), hα⟩
  · rintro (⟨p, q, hpq, hqn, hα, ⟨rfl, hpb⟩ | ⟨rfl, hpa⟩⟩ | ⟨ho, hbn, p, hpn, hpa, hα⟩)
    · have hEq : β.val + α.val = (edgeRootB n p b hpb).val := by
        apply vecB_injective n; funext m
        rw [vecB_add, vecB_edgeRootB, hα, vecB_rootMinusB n hpq hqn, vecB_edgeRootB]
        unfold epsB; split_ifs <;> omega
      rw [hEq]; exact (edgeRootB n p b hpb).property
    · have hEq : β.val + α.val = (edgeRootB n p a hpa).val := by
        apply vecB_injective n; funext m
        rw [vecB_add, vecB_edgeRootB, hα, vecB_rootMinusB n hpq hqn, vecB_edgeRootB]
        unfold epsB; split_ifs <;> omega
      rw [hEq]; exact (edgeRootB n p a hpa).property
    · have hEq : β.val + α.val = (edgeRootB n p a hpa).val := by
        apply vecB_injective n; funext m
        rw [vecB_add, vecB_edgeRootB, hα, vecB_rootOneB n hpn, vecB_edgeRootB]
        unfold epsB; have hm_ne : m.val ≠ n := by have := m.isLt; omega
        rw [hbn, ite_eq_right hm_ne]; split_ifs <;> omega
      rw [hEq]; exact (edgeRootB n p a hpa).property

/-- Helper: product of `g (edgeRootB e)` over `matchingEdges f` splits out the two edges
containing `u` and `v` when `u ≠ v` and `f u ≠ v`. -/
private theorem prod_matchingEdges_split_two {R : Type} [CommRing R] {n : ℕ}
    (f : PerfectMatching (halfB n)) (g : ↥(typeB n).posRoots → R)
    {u v : Fin (2 * halfB n)} (huv : u ≠ v) (hfuv : f.val u ≠ v) :
    let eU : Fin (2 * halfB n) × Fin (2 * halfB n) :=
      if u < f.val u then (u, f.val u) else (f.val u, u)
    let eV : Fin (2 * halfB n) × Fin (2 * halfB n) :=
      if v < f.val v then (v, f.val v) else (f.val v, v)
    eU ∈ matchingEdges f ∧ eV ∈ matchingEdges f ∧ eU ≠ eV ∧
    (∏ e ∈ matchingEdges f, if h : e.1 ≠ e.2 then g (edgeRootB n e.1 e.2 h) else 0) =
      g (edgeRootB n u (f.val u) (f.property.2 u).symm) *
      g (edgeRootB n v (f.val v) (f.property.2 v).symm) *
      (∏ e ∈ (matchingEdges f).filter (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v),
        if h : e.1 ≠ e.2 then g (edgeRootB n e.1 e.2 h) else 0) := by
  dsimp only
  let eU := if u < f.val u then (u, f.val u) else (f.val u, u)
  let eV := if v < f.val v then (v, f.val v) else (f.val v, v)
  have heU : eU ∈ matchingEdges f := by
    rw [mem_matchingEdges]; dsimp only [eU]
    rcases lt_trichotomy u (f.val u) with h | h | h
    · rw [ite_eq_left h]; exact ⟨h, rfl⟩
    · exact (f.property.2 u h.symm).elim
    · rw [ite_eq_right (lt_asymm h)]; exact ⟨h, f.property.1 u⟩
  have heV : eV ∈ matchingEdges f := by
    rw [mem_matchingEdges]; dsimp only [eV]
    rcases lt_trichotomy v (f.val v) with h | h | h
    · rw [ite_eq_left h]; exact ⟨h, rfl⟩
    · exact (f.property.2 v h.symm).elim
    · rw [ite_eq_right (lt_asymm h)]; exact ⟨h, f.property.1 v⟩
  have hne : eU ≠ eV := by
    intro hEq
    have hv : eU.1 = v ∨ eU.2 = v := by
      rw [hEq]; dsimp only [eV]; split_ifs <;> simp
    dsimp only [eU] at hv
    split_ifs at hv <;> rcases hv with h | h <;> first | exact huv h | exact hfuv h
  have hvalU : (if h : eU.1 ≠ eU.2 then g (edgeRootB n eU.1 eU.2 h) else 0) =
      g (edgeRootB n u (f.val u) (f.property.2 u).symm) := by
    by_cases h : u < f.val u
    · simp only [eU, h, ↓reduceIte, dite_eq_left (ne_of_lt h)]
    · simp only [eU, h, ↓reduceIte, dite_eq_left (f.property.2 u)]; rw [edgeRootB_symm]
  have hvalV : (if h : eV.1 ≠ eV.2 then g (edgeRootB n eV.1 eV.2 h) else 0) =
      g (edgeRootB n v (f.val v) (f.property.2 v).symm) := by
    by_cases h : v < f.val v
    · simp only [eV, h, ↓reduceIte, dite_eq_left (ne_of_lt h)]
    · simp only [eV, h, ↓reduceIte, dite_eq_left (f.property.2 v)]; rw [edgeRootB_symm]
  have hfilt_eq : ((matchingEdges f).erase eU).erase eV =
      (matchingEdges f).filter (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hneV, hneU, hm⟩
      have hlt : a < b := ((mem_matchingEdges f (a, b)).mp hm).1
      have hf : f.val a = b := ((mem_matchingEdges f (a, b)).mp hm).2
      refine ⟨hm, ?_, ?_, ?_, ?_⟩
      · rintro rfl; apply hneU; dsimp only [eU]; rw [ite_eq_left (hf ▸ hlt), hf]
      · rintro rfl; apply hneU
        have h1 : a = f.val b := by rw [← hf, f.property.1]
        dsimp only [eU]; rw [ite_eq_right (lt_asymm (h1 ▸ hlt)), ← h1]
      · rintro rfl; apply hneV; dsimp only [eV]; rw [ite_eq_left (hf ▸ hlt), hf]
      · rintro rfl; apply hneV
        have h1 : a = f.val b := by rw [← hf, f.property.1]
        dsimp only [eV]; rw [ite_eq_right (lt_asymm (h1 ▸ hlt)), ← h1]
    · rintro ⟨hm, h1, h2, h3, h4⟩
      refine ⟨?_, ?_, hm⟩
      · intro hEq
        dsimp only [eV] at hEq
        split_ifs at hEq
        · exact h3 (congrArg Prod.fst hEq)
        · exact h4 (congrArg Prod.snd hEq)
      · intro hEq
        dsimp only [eU] at hEq
        split_ifs at hEq
        · exact h1 (congrArg Prod.fst hEq)
        · exact h2 (congrArg Prod.snd hEq)
  refine ⟨heU, heV, hne, ?_⟩
  rw [← Finset.mul_prod_erase _ _ heU, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, heV⟩),
    hvalU, hvalV, hfilt_eq, mul_assoc]

/-- The remaining edges avoiding `{u, v}` are IDENTICAL in `f` and `conjMatching f u v`. -/
private theorem matchingEdges_filter_conjMatching {n : ℕ}
    (f : PerfectMatching (halfB n)) {u v : Fin (2 * halfB n)} (huv : u ≠ v) (hfuv : f.val u ≠ v) :
    (matchingEdges (conjMatching f u v)).filter (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v) =
    (matchingEdges f).filter (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v) := by
  have hfv_ne_u : f.val v ≠ u := fun h => hfuv (by rw [← h, f.property.1])
  have hother : ∀ (g : PerfectMatching (halfB n)) (e : Fin (2 * halfB n) × Fin (2 * halfB n)),
      g.val u ≠ v →
      e ∈ (matchingEdges g).filter (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v) →
      e.1 ≠ g.val u ∧ e.1 ≠ g.val v := by
    intro g e _ he
    obtain ⟨hm, h1, h2, h3, h4⟩ := Finset.mem_filter.mp he
    have hf := ((mem_matchingEdges g e).mp hm).2
    constructor
    · intro h; apply h2; rw [← hf, h, g.property.1]
    · intro h; apply h4; rw [← hf, h, g.property.1]
  ext e
  simp only [Finset.mem_filter, mem_matchingEdges]
  constructor
  · rintro ⟨⟨hlt, hg⟩, h1, h2, h3, h4⟩
    have hguv : (conjMatching f u v).val u ≠ v := by
      rw [conjMatching_apply_left f huv hfuv]; exact f.property.2 v
    have hmem : e ∈ (matchingEdges (conjMatching f u v)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v) :=
      Finset.mem_filter.mpr ⟨(mem_matchingEdges _ _).mpr ⟨hlt, hg⟩, h1, h2, h3, h4⟩
    obtain ⟨hne1, hne2⟩ := hother (conjMatching f u v) e hguv hmem
    rw [conjMatching_apply_left f huv hfuv] at hne1
    rw [conjMatching_apply_right f huv hfuv] at hne2
    rw [conjMatching_apply_other f h1 h3 hne2 hne1] at hg
    exact ⟨⟨hlt, hg⟩, h1, h2, h3, h4⟩
  · rintro ⟨⟨hlt, hf⟩, h1, h2, h3, h4⟩
    have hmem : e ∈ (matchingEdges f).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v) :=
      Finset.mem_filter.mpr ⟨(mem_matchingEdges _ _).mpr ⟨hlt, hf⟩, h1, h2, h3, h4⟩
    obtain ⟨hne1, hne2⟩ := hother f e hfuv hmem
    refine ⟨⟨hlt, ?_⟩, h1, h2, h3, h4⟩
    rw [conjMatching_apply_other f h1 h3 hne1 hne2, hf]

/-- Helper: splitting out the single edge `eU` containing `u` from `matchingEdges f`. -/
private theorem prod_matchingEdges_erase_edge {R : Type} [CommRing R] {n : ℕ}
    (f : PerfectMatching (halfB n)) (g : ↥(typeB n).posRoots → R)
    {u v : Fin (2 * halfB n)} (huv : u ≠ v) (hfuv : f.val u ≠ v) :
    let eU : Fin (2 * halfB n) × Fin (2 * halfB n) :=
      if u < f.val u then (u, f.val u) else (f.val u, u)
    (∏ e' ∈ (matchingEdges f).erase eU,
      if h : e'.1 ≠ e'.2 then g (edgeRootB n e'.1 e'.2 h) else 0) =
    g (edgeRootB n v (f.val v) (f.property.2 v).symm) *
    (∏ e' ∈ (matchingEdges f).filter (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v),
      if h : e'.1 ≠ e'.2 then g (edgeRootB n e'.1 e'.2 h) else 0) := by
  dsimp only
  let eU := if u < f.val u then (u, f.val u) else (f.val u, u)
  let eV := if v < f.val v then (v, f.val v) else (f.val v, v)
  obtain ⟨heU, heV, hne, _⟩ := prod_matchingEdges_split_two f g huv hfuv
  have hvalV : (if h : eV.1 ≠ eV.2 then g (edgeRootB n eV.1 eV.2 h) else 0) =
      g (edgeRootB n v (f.val v) (f.property.2 v).symm) := by
    by_cases h : v < f.val v
    · simp only [eV, h, ↓reduceIte, dite_eq_left (ne_of_lt h)]
    · simp only [eV, h, ↓reduceIte, dite_eq_left (f.property.2 v)]; rw [edgeRootB_symm]
  have hfilt_eq : ((matchingEdges f).erase eU).erase eV =
      (matchingEdges f).filter (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hneV, hneU, hm⟩
      have hlt : a < b := ((mem_matchingEdges f (a, b)).mp hm).1
      have hf : f.val a = b := ((mem_matchingEdges f (a, b)).mp hm).2
      refine ⟨hm, ?_, ?_, ?_, ?_⟩
      · rintro rfl; apply hneU; dsimp only [eU]; rw [ite_eq_left (hf ▸ hlt), hf]
      · rintro rfl; apply hneU
        have h1 : a = f.val b := by rw [← hf, f.property.1]
        dsimp only [eU]; rw [ite_eq_right (lt_asymm (h1 ▸ hlt)), ← h1]
      · rintro rfl; apply hneV; dsimp only [eV]; rw [ite_eq_left (hf ▸ hlt), hf]
      · rintro rfl; apply hneV
        have h1 : a = f.val b := by rw [← hf, f.property.1]
        dsimp only [eV]; rw [ite_eq_right (lt_asymm (h1 ▸ hlt)), ← h1]
    · rintro ⟨hm, h1, h2, h3, h4⟩
      refine ⟨?_, ?_, hm⟩
      · intro hEq
        dsimp only [eV] at hEq
        split_ifs at hEq
        · exact h3 (congrArg Prod.fst hEq)
        · exact h4 (congrArg Prod.snd hEq)
      · intro hEq
        dsimp only [eU] at hEq
        split_ifs at hEq
        · exact h1 (congrArg Prod.fst hEq)
        · exact h2 (congrArg Prod.snd hEq)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, heV⟩), hvalV, hfilt_eq]

/-- Expansion of `∑ p ∈ negSplits (typeB n) (edgeRootB n a b), ∏ γ ∈ p, c_γ` for any `a < b`. -/
private theorem typeB_negSplits_sum_edgeRoot (K : Type) [Field K] (n : ℕ)
    {a b : Fin (2 * halfB n)} (hab : a < b) :
    (∑ p ∈ negSplits (typeB n) (edgeRootB n a b (ne_of_lt hab)),
      ∏ γ ∈ p, negVar (typeB n) K γ) =
    ∑ q ∈ ((Finset.univ : Finset (Fin (2 * halfB n) × Fin (2 * halfB n))).filter fun q =>
      ((q.1 = a ∧ q.2 ≠ b) ∨ (q.1 = b ∧ q.2 ≠ a)) ∧
        q.1.val < q.2.val ∧ q.2.val < n).attach,
      let hq := (Finset.mem_filter.mp q.property)
      let rM : ↥(typeB n).posRoots := ⟨rootMinusB n q.val.1.val q.val.2.val,
        (mem_posRootsB n _).mpr (Or.inl ⟨q.val.1.val, q.val.2.val, hq.2.2.1, hq.2.2.2, rfl⟩)⟩
      let v : Fin (2 * halfB n) := if q.val.1 = a then b else a
      have hkv : q.val.2 ≠ v := by
        dsimp only [v]
        rcases hq.2.1 with ⟨h1, hne⟩ | ⟨h1, hne⟩
        · rw [h1, ite_eq_left rfl]; exact hne
        · rw [h1, ite_eq_right (ne_of_gt hab)]; exact hne
      negVar (typeB n) K rM * negVar (typeB n) K (edgeRootB n q.val.2 v hkv) := by
  classical
  rw [typeB_negSplits_edgeRoot n hab, Finset.sum_image]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hq := Finset.mem_filter.mp q.property
    have hkv' : q.val.2 ≠ (if q.val.1 = a then b else a) := by
      rcases hq.2.1 with ⟨h1, hne⟩ | ⟨h1, hne⟩
      · rw [h1, ite_eq_left rfl]; exact hne
      · rw [h1, ite_eq_right (ne_of_gt hab)]; exact hne
    have hne_pair : (⟨rootMinusB n q.val.1.val q.val.2.val,
        (mem_posRootsB n _).mpr (Or.inl ⟨q.val.1.val, q.val.2.val, hq.2.2.1, hq.2.2.2, rfl⟩)⟩ :
        ↥(typeB n).posRoots) ≠ edgeRootB n q.val.2 (if q.val.1 = a then b else a) hkv' := by
      intro h
      have he := congrArg (fun r : ↥(typeB n).posRoots => eSumB n r.val) h
      rw [eSumB_rootMinusB n hq.2.2.1 hq.2.2.2] at he
      have hpos : 1 ≤ eSumB n (edgeRootB n q.val.2 _ hkv').val := by
        unfold eSumB
        have h1 := Finset.single_le_sum (f := fun m : Fin n => vecB n (edgeRootB n q.val.2 _ hkv').val m)
          (fun m _ => by rw [vecB_edgeRootB]; unfold epsB; split_ifs <;> omega)
          (Finset.mem_univ ⟨q.val.2.val, hq.2.2.2⟩)
        have hge : 1 ≤ vecB n (edgeRootB n q.val.2 _ hkv').val ⟨q.val.2.val, hq.2.2.2⟩ := by
          rw [vecB_edgeRootB]; unfold epsB; dsimp only; rw [ite_eq_left rfl]; split_ifs <;> omega
        exact hge.trans h1
      omega
    exact Finset.prod_pair hne_pair
  · intro q₁ _ q₂ _ hEq
    dsimp only at hEq
    have h1 := Finset.mem_filter.mp q₁.property
    have h2 := Finset.mem_filter.mp q₂.property
    let rM₁ : ↥(typeB n).posRoots := ⟨rootMinusB n q₁.val.1.val q₁.val.2.val,
      (mem_posRootsB n _).mpr (Or.inl ⟨q₁.val.1.val, q₁.val.2.val, h1.2.2.1, h1.2.2.2, rfl⟩)⟩
    let rM₂ : ↥(typeB n).posRoots := ⟨rootMinusB n q₂.val.1.val q₂.val.2.val,
      (mem_posRootsB n _).mpr (Or.inl ⟨q₂.val.1.val, q₂.val.2.val, h2.2.2.1, h2.2.2.2, rfl⟩)⟩
    have hkv₂ : q₂.val.2 ≠ (if q₂.val.1 = a then b else a) := by
      rcases h2.2.1 with ⟨h', hne⟩ | ⟨h', hne⟩
      · rw [h', ite_eq_left rfl]; exact hne
      · rw [h', ite_eq_right (ne_of_gt hab)]; exact hne
    have hmem : rM₁ ∈ ({rM₂, edgeRootB n q₂.val.2 (if q₂.val.1 = a then b else a) hkv₂} :
        Finset ↥(typeB n).posRoots) := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hrM_eq : rM₁ = rM₂ := hmem.resolve_right fun h => by
      have he := congrArg (fun r : ↥(typeB n).posRoots => eSumB n r.val) h
      rw [show eSumB n rM₁.val = 0 from eSumB_rootMinusB n h1.2.2.1 h1.2.2.2] at he
      have hpos : 1 ≤ eSumB n (edgeRootB n q₂.val.2 _ hkv₂).val := by
        unfold eSumB
        have hk := Finset.single_le_sum (f := fun m : Fin n => vecB n (edgeRootB n q₂.val.2 _ hkv₂).val m)
          (fun m _ => by rw [vecB_edgeRootB]; unfold epsB; split_ifs <;> omega)
          (Finset.mem_univ ⟨q₂.val.2.val, h2.2.2.2⟩)
        have hge : 1 ≤ vecB n (edgeRootB n q₂.val.2 _ hkv₂).val ⟨q₂.val.2.val, h2.2.2.2⟩ := by
          rw [vecB_edgeRootB]; unfold epsB; dsimp only; rw [ite_eq_left rfl]; split_ifs <;> omega
        exact hge.trans hk
      omega
    have hv1 := congrFun (congrArg (fun r : ↥(typeB n).posRoots => vecB n r.val) hrM_eq) ⟨q₁.val.1.val, by omega⟩
    have hv2 := congrFun (congrArg (fun r : ↥(typeB n).posRoots => vecB n r.val) hrM_eq) ⟨q₁.val.2.val, h1.2.2.2⟩
    rw [vecB_rootMinusB n h1.2.2.1 h1.2.2.2, vecB_rootMinusB n h2.2.2.1 h2.2.2.2] at hv1 hv2
    dsimp only at hv1 hv2
    apply Subtype.ext; apply Prod.ext <;> exact Fin.ext (by split_ifs at hv1 hv2 <;> omega)

/-- Type I cancellation for `B_n` (`n ≥ 3`): the negative-root split sum of `dQ(pfaffian)` vanishes. -/
private theorem typeB_typeI_zero (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    ∑ f : PerfectMatching (halfB n),
      ∑ e ∈ (matchingEdges f).attach,
        (∏ e' ∈ (matchingEdges f).erase e.val,
          if h : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h) else 0) *
        (∑ p ∈ negSplits (typeB n)
            (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)),
          ∏ γ ∈ p, negVar (typeB n) K γ) = 0 := by
  classical
  -- Rewrite inner sum for each f as sum over (u, k) with u.val < k.val < n and f u ≠ k
  let T : Finset (PerfectMatching (halfB n) × Fin (2 * halfB n) × Fin (2 * halfB n)) :=
    Finset.univ.filter fun t => t.2.1.val < t.2.2.val ∧ t.2.2.val < n ∧ t.1.val t.2.1 ≠ t.2.2
  let term : PerfectMatching (halfB n) × Fin (2 * halfB n) × Fin (2 * halfB n) →
      MvPolynomial (ChevIdx (typeB n)) K := fun t =>
    if h : t.2.1.val < t.2.2.val ∧ t.2.2.val < n ∧ t.1.val t.2.1 ≠ t.2.2 then
      let f := t.1; let u := t.2.1; let k := t.2.2
      let rM : ↥(typeB n).posRoots := ⟨rootMinusB n u.val k.val,
        (mem_posRootsB n _).mpr (Or.inl ⟨u.val, k.val, h.1, h.2.1, rfl⟩)⟩
      let rE : ↥(typeB n).posRoots := edgeRootB n k (f.val u) h.2.2.symm
      let eU : Fin (2 * halfB n) × Fin (2 * halfB n) :=
        if u < f.val u then (u, f.val u) else (f.val u, u)
      (∏ e' ∈ (matchingEdges f).erase eU,
        if h' : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h') else 0) *
      (negVar (typeB n) K rM * negVar (typeB n) K rE)
    else 0
  have hrewrite :
      (∑ f : PerfectMatching (halfB n),
        ∑ e ∈ (matchingEdges f).attach,
          (∏ e' ∈ (matchingEdges f).erase e.val,
            if h : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h) else 0) *
          (∑ p ∈ negSplits (typeB n)
              (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)),
            ∏ γ ∈ p, negVar (typeB n) K γ)) =
      ∑ t ∈ T, term t := by
    have hper_f : ∀ f : PerfectMatching (halfB n),
        (∑ e ∈ (matchingEdges f).attach,
          (∏ e' ∈ (matchingEdges f).erase e.val,
            if h : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h) else 0) *
          (∑ p ∈ negSplits (typeB n)
              (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)),
            ∏ γ ∈ p, negVar (typeB n) K γ)) =
        ∑ q ∈ (Finset.univ : Finset (Fin (2 * halfB n) × Fin (2 * halfB n))).filter
            (fun q => q.1.val < q.2.val ∧ q.2.val < n ∧ f.val q.1 ≠ q.2),
          term (f, q) := by
      intro f
      refine (Finset.sum_congr rfl fun e _ => by
        rw [typeB_negSplits_sum_edgeRoot K n ((mem_matchingEdges f e.val).mp e.property).1,
          Finset.mul_sum]).trans ?_
      -- Partition the RHS filter by the unique edge containing q.1
      let Q := (Finset.univ : Finset (Fin (2 * halfB n) × Fin (2 * halfB n))).filter
        (fun q => q.1.val < q.2.val ∧ q.2.val < n ∧ f.val q.1 ≠ q.2)
      let eOf : Fin (2 * halfB n) → Fin (2 * halfB n) × Fin (2 * halfB n) := fun u =>
        if u < f.val u then (u, f.val u) else (f.val u, u)
      have heOf_mem : ∀ u, eOf u ∈ matchingEdges f := fun u => by
        rw [mem_matchingEdges]; dsimp only [eOf]
        rcases lt_trichotomy u (f.val u) with h | h | h
        · rw [ite_eq_left h]; exact ⟨h, rfl⟩
        · exact (f.property.2 u h.symm).elim
        · rw [ite_eq_right (lt_asymm h)]; exact ⟨h, f.property.1 u⟩
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun q => eOf q.1) (t := matchingEdges f)
        (fun q _ => heOf_mem q.1)]
      rw [← Finset.sum_attach (matchingEdges f)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hfib_eq : Q.filter (fun q => eOf q.1 = e.val) =
          (Finset.univ : Finset (Fin (2 * halfB n) × Fin (2 * halfB n))).filter fun q =>
            ((q.1 = e.val.1 ∧ q.2 ≠ e.val.2) ∨ (q.1 = e.val.2 ∧ q.2 ≠ e.val.1)) ∧
              q.1.val < q.2.val ∧ q.2.val < n := by
        obtain ⟨helt, hefe⟩ := (mem_matchingEdges f e.val).mp e.property
        ext ⟨u, k⟩
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨huk, hkn, hfuk⟩, heq⟩
          have hu_in : u = e.val.1 ∨ u = e.val.2 := by
            rw [← heq]; dsimp only [eOf]; split_ifs <;> simp
          rcases hu_in with h1 | h1
          · rw [h1] at hfuk
            exact ⟨Or.inl ⟨h1, (hefe ▸ hfuk).symm⟩, huk, hkn⟩
          · have hfu : f.val e.val.2 = e.val.1 := by rw [← hefe, f.property.1]
            rw [h1] at hfuk
            exact ⟨Or.inr ⟨h1, (hfu ▸ hfuk).symm⟩, huk, hkn⟩
        · rintro ⟨⟨h1, hne⟩ | ⟨h1, hne⟩, huk, hkn⟩
          · refine ⟨⟨huk, hkn, by rw [h1, hefe]; exact hne.symm⟩, ?_⟩
            dsimp only [eOf]; rw [h1, hefe, ite_eq_left helt]
          · have hfu : f.val e.val.2 = e.val.1 := by rw [← hefe, f.property.1]
            refine ⟨⟨huk, hkn, by rw [h1, hfu]; exact hne.symm⟩, ?_⟩
            dsimp only [eOf]; rw [h1, hfu, ite_eq_right (lt_asymm helt)]
      rw [hfib_eq, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨helt, hefe⟩ := (mem_matchingEdges f e.val).mp e.property
      have hq := (Finset.mem_filter.mp q.property).2
      have hfu_ne : f.val q.val.1 ≠ q.val.2 := by
        rcases hq.1 with ⟨h1, hne⟩ | ⟨h1, hne⟩
        · rw [h1, hefe]; exact hne.symm
        · have : f.val e.val.2 = e.val.1 := by rw [← hefe, f.property.1]
          rw [h1, this]; exact hne.symm
      have heU_eq : (if q.val.1 < f.val q.val.1 then (q.val.1, f.val q.val.1) else (f.val q.val.1, q.val.1)) = e.val := by
        rcases hq.1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1, hefe, ite_eq_left helt]
        · have hfu : f.val e.val.2 = e.val.1 := by rw [← hefe, f.property.1]
          rw [h1, hfu, ite_eq_right (lt_asymm helt)]
      have hv_eq : (if q.val.1 = e.val.1 then e.val.2 else e.val.1) = f.val q.val.1 := by
        rcases hq.1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1, ite_eq_left rfl, hefe]
        · rw [h1, ite_eq_right (ne_of_gt helt), ← hefe, f.property.1]
      dsimp only [term]
      rw [dite_eq_left ⟨hq.2.1, hq.2.2, hfu_ne⟩]
      congr 1
      · congr 1
        exact congrArg (Finset.erase (matchingEdges f)) heU_eq
      · congr 1
        apply congrArg (negVar (typeB n) K)
        apply Subtype.ext; apply vecB_injective n; funext m
        rw [vecB_edgeRootB, vecB_edgeRootB, hv_eq]
    simp_rw [hper_f]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun t _ => ⟨t.1, t.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨f, u, k⟩ ht
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    · intro ⟨f₁, u₁, k₁⟩ _ ⟨f₂, u₂, k₂⟩ _ h
      have h1 : f₁ = f₂ := congrArg Sigma.fst h
      subst h1
      have h2 := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext rfl h2
    · rintro ⟨f, u, k⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hmem
      exact ⟨(f, u, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
    · intro _ _; rfl
  rw [hrewrite]
  -- Cancel T via the partner-swap involution τ(f, u, k) = (conjMatching f u k, u, k)
  let τ : PerfectMatching (halfB n) × Fin (2 * halfB n) × Fin (2 * halfB n) →
      PerfectMatching (halfB n) × Fin (2 * halfB n) × Fin (2 * halfB n) :=
    fun t => (conjMatching t.1 t.2.1 t.2.2, t.2.1, t.2.2)
  refine sum_eq_zero_of_involution (K := K) term τ ?_ ?_ ?_ ?_
  · intro ⟨f, u, k⟩ ht
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    refine ⟨ht.1, ht.2.1, ?_⟩
    rw [conjMatching_apply_left f (Fin.ne_of_lt ht.1) ht.2.2]
    exact f.property.2 k
  · intro ⟨f, u, k⟩ _
    exact Prod.ext (conjMatching_invol f u k) rfl
  · intro ⟨f, u, k⟩ ht
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    intro h
    exact conjMatching_ne f (Fin.ne_of_lt ht.1) ht.2.2 (congrArg Prod.fst h)
  · intro ⟨f, u, k⟩ ht
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have huk_ne : u ≠ k := Fin.ne_of_lt ht.1
    have hgu : (conjMatching f u k).val u = f.val k := conjMatching_apply_left f huk_ne ht.2.2
    have hgk : (conjMatching f u k).val k = f.val u := conjMatching_apply_right f huk_ne ht.2.2
    have hg_ne : (conjMatching f u k).val u ≠ k := hgu.symm ▸ f.property.2 k
    dsimp only [τ, term]
    rw [dite_eq_left ⟨ht.1, ht.2.1, hg_ne⟩, dite_eq_left ht]
    rw [prod_matchingEdges_erase_edge (conjMatching f u k) (negVar (typeB n) K) huk_ne hg_ne]
    rw [prod_matchingEdges_erase_edge f (negVar (typeB n) K) huk_ne ht.2.2]
    rw [matchingEdges_filter_conjMatching f huk_ne ht.2.2]
    have he1 : edgeRootB n k ((conjMatching f u k).val u) hg_ne.symm =
        edgeRootB n k (f.val k) (f.property.2 k).symm := by
      apply Subtype.ext; apply vecB_injective n; funext m
      rw [vecB_edgeRootB, vecB_edgeRootB, hgu]
    have he2 : edgeRootB n k ((conjMatching f u k).val k) ((conjMatching f u k).property.2 k).symm =
        edgeRootB n k (f.val u) ht.2.2.symm := by
      apply Subtype.ext; apply vecB_injective n; funext m
      rw [vecB_edgeRootB, vecB_edgeRootB, hgk]
    rw [he1, he2]
    ring

/-- Unified involution cancellation for BOTH Type II (`e_α`) and `posRootAction α t` at any
fixed pair `p < q` in `Fin (2 * halfB n)` representing `α = e_p - e_q` (`q < n`) or
`α = e_p` (`q = n`, odd `n`). -/
private theorem typeB_pair_swap_sum_zero {K R : Type} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R] {n : ℕ}
    (g : ↥(typeB n).posRoots → R) (c : R) {p q : Fin (2 * halfB n)} (hpq : p < q) :
    ∑ f : PerfectMatching (halfB n),
      (if h : f.val p ≠ q then
        let eQ : Fin (2 * halfB n) × Fin (2 * halfB n) :=
          if q < f.val q then (q, f.val q) else (f.val q, q)
        (∏ e' ∈ (matchingEdges f).erase eQ,
          if h' : e'.1 ≠ e'.2 then g (edgeRootB n e'.1 e'.2 h') else 0) *
        (c * g (edgeRootB n p (f.val q) (fun heq => h (by rw [heq, f.property.1]))))
      else 0) = 0 := by
  classical
  let S : Finset (PerfectMatching (halfB n)) :=
    Finset.univ.filter (fun f => f.val p ≠ q)
  let term : PerfectMatching (halfB n) → R := fun f =>
    if h : f.val p ≠ q then
      let eQ : Fin (2 * halfB n) × Fin (2 * halfB n) :=
        if q < f.val q then (q, f.val q) else (f.val q, q)
      (∏ e' ∈ (matchingEdges f).erase eQ,
        if h' : e'.1 ≠ e'.2 then g (edgeRootB n e'.1 e'.2 h') else 0) *
      (c * g (edgeRootB n p (f.val q) (fun heq => h (by rw [heq, f.property.1]))))
    else 0
  change ∑ f : PerfectMatching (halfB n), term f = 0
  rw [← Finset.sum_filter_of_ne (f := term) (p := fun f => f.val p ≠ q) (fun f _ h =>
    Classical.byContradiction fun hnot => h (by dsimp only [term]; exact dite_eq_right hnot))]
  refine sum_eq_zero_of_involution (K := K) (S := S) term (fun f => conjMatching f p q) ?_ ?_ ?_ ?_
  · intro f hf
    have hfpq : f.val p ≠ q := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [conjMatching_apply_left f (ne_of_lt hpq) hfpq]; exact f.property.2 q⟩
  · intro f _; exact conjMatching_invol f p q
  · intro f hf
    exact conjMatching_ne f (ne_of_lt hpq) (Finset.mem_filter.mp hf).2
  · intro f hf
    have hfpq : f.val p ≠ q := (Finset.mem_filter.mp hf).2
    have hne : p ≠ q := ne_of_lt hpq
    have hfq : f.val q ≠ p := fun h => hfpq (by rw [← h, f.property.1])
    have hgp : (conjMatching f p q).val p = f.val q := conjMatching_apply_left f hne hfpq
    have hgq : (conjMatching f p q).val q = f.val p := conjMatching_apply_right f hne hfpq
    have hgpq : (conjMatching f p q).val p ≠ q := hgp.symm ▸ f.property.2 q
    have hgqp : (conjMatching f p q).val q ≠ p := hgq.symm ▸ f.property.2 p
    dsimp only [term]
    rw [dite_eq_left hgpq, dite_eq_left hfpq]
    rw [prod_matchingEdges_erase_edge (conjMatching f p q) g hne.symm hgqp]
    rw [prod_matchingEdges_erase_edge f g hne.symm hfq]
    have hfilt : (matchingEdges (conjMatching f p q)).filter (fun e => e.1 ≠ q ∧ e.2 ≠ q ∧ e.1 ≠ p ∧ e.2 ≠ p) =
        (matchingEdges f).filter (fun e => e.1 ≠ q ∧ e.2 ≠ q ∧ e.1 ≠ p ∧ e.2 ≠ p) := by
      have h1 := matchingEdges_filter_conjMatching f hne hfpq
      have hswap : ∀ g : PerfectMatching (halfB n),
          (matchingEdges g).filter (fun e => e.1 ≠ q ∧ e.2 ≠ q ∧ e.1 ≠ p ∧ e.2 ≠ p) =
          (matchingEdges g).filter (fun e => e.1 ≠ p ∧ e.2 ≠ p ∧ e.1 ≠ q ∧ e.2 ≠ q) := by
        intro g; ext e; simp only [Finset.mem_filter]; tauto
      rw [hswap, hswap, h1]
    rw [hfilt]
    have he1 : edgeRootB n p ((conjMatching f p q).val p) ((conjMatching f p q).property.2 p).symm =
        edgeRootB n p (f.val q) hfq.symm := by
      apply Subtype.ext; apply vecB_injective n; funext m; rw [vecB_edgeRootB, vecB_edgeRootB, hgp]
    have he2 : edgeRootB n p ((conjMatching f p q).val q)
        (fun heq => hgpq (by
          have h1 := congrArg (conjMatching f p q).val heq
          rw [(conjMatching f p q).property.1] at h1; exact h1)) =
        edgeRootB n p (f.val p) (f.property.2 p).symm := by
      apply Subtype.ext; apply vecB_injective n; funext m; rw [vecB_edgeRootB, vecB_edgeRootB, hgq]
    rw [he1, he2]
    ring

open Classical in
/-- Type II cancellation for `B_n` (`n ≥ 3`): for every `α ∈ posRootsB n`, the `e_α`-coefficient
of `chevDer (pfaffian (pfaffianMatrixB K n))` vanishes. -/
private theorem typeB_typeII_at_zero (K : Type) [Field K] [CharP K 2] (n : ℕ)
    (α : ↥(typeB n).posRoots) :
    ∑ f : PerfectMatching (halfB n),
      ∑ e ∈ (matchingEdges f).attach,
        (∏ e' ∈ (matchingEdges f).erase e.val,
          if h' : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h') else 0) *
        (∑ γ : ↥(typeB n).posRoots,
          if γ.val = (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + α.val ∧
              ¬ IsSignedRoot (typeB n)
                ((edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + (2 : ℤ) • α.val)
          then posVar (typeB n) K α * negVar (typeB n) K γ else 0) = 0 := by
  classical
  -- Helper for any pair p < q representing α (either rootMinusB p q or rootOneB p with q = n)
  have hof_pq : ∀ (p q : Fin (2 * halfB n)) (hpq : p < q),
      (∀ (a b : Fin (2 * halfB n)) (hab : a < b),
        (edgeRootB n a b (ne_of_lt hab)).val + α.val ∈ (typeB n).posRoots ↔
          (q = a ∧ p ≠ b) ∨ (q = b ∧ p ≠ a)) →
      (∀ (a b : Fin (2 * halfB n)) (hab : a < b),
        ∀ hq : (q = a ∧ p ≠ b) ∨ (q = b ∧ p ≠ a),
          (edgeRootB n a b (ne_of_lt hab)).val + α.val =
            (edgeRootB n p (if q = a then b else a) (by
              rcases hq with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
              · rw [ite_eq_left rfl]; exact hne
              · rw [ite_eq_right (ne_of_gt hab)]; exact hne)).val) →
      ∑ f : PerfectMatching (halfB n),
        ∑ e ∈ (matchingEdges f).attach,
          (∏ e' ∈ (matchingEdges f).erase e.val,
            if h' : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h') else 0) *
          (∑ γ : ↥(typeB n).posRoots,
            if γ.val = (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + α.val ∧
                ¬ IsSignedRoot (typeB n)
                  ((edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + (2 : ℤ) • α.val)
            then posVar (typeB n) K α * negVar (typeB n) K γ else 0) = 0 := by
    intro p q hpq hiff hadd_eq
    have hper_f : ∀ f : PerfectMatching (halfB n),
        (∑ e ∈ (matchingEdges f).attach,
          (∏ e' ∈ (matchingEdges f).erase e.val,
            if h' : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h') else 0) *
          (∑ γ : ↥(typeB n).posRoots,
            if γ.val = (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + α.val ∧
                ¬ IsSignedRoot (typeB n)
                  ((edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + (2 : ℤ) • α.val)
            then posVar (typeB n) K α * negVar (typeB n) K γ else 0)) =
        if h : f.val p ≠ q then
          let eQ := if q < f.val q then (q, f.val q) else (f.val q, q)
          (∏ e' ∈ (matchingEdges f).erase eQ,
            if h' : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h') else 0) *
          (posVar (typeB n) K α * negVar (typeB n) K (edgeRootB n p (f.val q) (fun heq => h (by rw [heq, f.property.1]))))
        else 0 := by
      intro f
      let eQ := if q < f.val q then (q, f.val q) else (f.val q, q)
      have heQ : eQ ∈ matchingEdges f := by
        rw [mem_matchingEdges]; dsimp only [eQ]
        rcases lt_trichotomy q (f.val q) with h | h | h
        · rw [ite_eq_left h]; exact ⟨h, rfl⟩
        · exact (f.property.2 q h.symm).elim
        · rw [ite_eq_right (lt_asymm h)]; exact ⟨h, f.property.1 q⟩
      by_cases hfpq : f.val p ≠ q
      · rw [dite_eq_left hfpq, Finset.sum_eq_single ⟨eQ, heQ⟩]
        · have helt := ((mem_matchingEdges f eQ).mp heQ).1
          have hno2 := (typeB_edgeRoot_add_posRoot n helt α).1
          have hq_cond : (q = eQ.1 ∧ p ≠ eQ.2) ∨ (q = eQ.2 ∧ p ≠ eQ.1) := by
            dsimp only [eQ]
            by_cases hlt : q < f.val q
            · rw [ite_eq_left hlt]; exact Or.inl ⟨rfl, fun heq => hfpq (by rw [heq, f.property.1])⟩
            · rw [ite_eq_right hlt]; exact Or.inr ⟨rfl, fun heq => hfpq (by rw [heq, f.property.1])⟩
          have hres := hadd_eq eQ.1 eQ.2 helt hq_cond
          have hother : (if q = eQ.1 then eQ.2 else eQ.1) = f.val q := by
            by_cases hlt : q < f.val q
            · simp only [eQ, hlt, ↓reduceIte]
            · simp only [eQ, hlt, ↓reduceIte, ite_eq_right (f.property.2 q).symm]
          let γ₀ : ↥(typeB n).posRoots := edgeRootB n p (f.val q) (fun heq => hfpq (by rw [heq, f.property.1]))
          have hγ₀_val : γ₀.val = (edgeRootB n eQ.1 eQ.2 (ne_of_lt helt)).val + α.val := by
            rw [hres]; apply vecB_injective n; funext m; rw [vecB_edgeRootB, vecB_edgeRootB, hother]
          congr 1
          rw [Finset.sum_eq_single γ₀]
          · exact ite_eq_left ⟨hγ₀_val, hno2⟩
          · intro γ _ hne; exact ite_eq_right (fun hc => hne (Subtype.ext (hc.1.trans hγ₀_val.symm)))
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro e _ hne
          have helt := ((mem_matchingEdges f e.val).mp e.property).1
          have hnot_mem : (edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + α.val ∉ (typeB n).posRoots := by
            rw [hiff e.val.1 e.val.2 helt]
            rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
            · apply hne; apply Subtype.ext
              have hf := ((mem_matchingEdges f e.val).mp e.property).2
              dsimp only [eQ]; rw [hf, ite_eq_left helt]
            · apply hne; apply Subtype.ext
              have hf := ((mem_matchingEdges f e.val).mp e.property).2
              have h1 : e.val.1 = f.val e.val.2 := by rw [← hf, f.property.1]
              dsimp only [eQ]; rw [← h1, ite_eq_right (lt_asymm helt)]
          have h0 : (∑ γ : ↥(typeB n).posRoots,
              if γ.val = (edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + α.val ∧
                  ¬ IsSignedRoot (typeB n) ((edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + (2 : ℤ) • α.val)
              then posVar (typeB n) K α * negVar (typeB n) K γ else 0) = 0 := by
            refine Finset.sum_eq_zero fun γ _ => ?_
            rw [ite_eq_right]; intro hc; exact hnot_mem (hc.1 ▸ γ.property)
          rw [h0, mul_zero]
        · intro h; exact (h (Finset.mem_attach _ _)).elim
      · rw [dite_eq_right hfpq]
        push Not at hfpq
        refine Finset.sum_eq_zero fun e _ => ?_
        have helt := ((mem_matchingEdges f e.val).mp e.property).1
        have hefe := ((mem_matchingEdges f e.val).mp e.property).2
        have hnot_mem : (edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + α.val ∉ (typeB n).posRoots := by
          rw [hiff e.val.1 e.val.2 helt]
          rintro (⟨rfl, hpb⟩ | ⟨rfl, hpa⟩)
          · exact hpb (by rw [← hefe, ← hfpq, f.property.1])
          · exact hpa (f.val.injective (hfpq.trans hefe.symm))
        have h0 : (∑ γ : ↥(typeB n).posRoots,
            if γ.val = (edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + α.val ∧
                ¬ IsSignedRoot (typeB n) ((edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + (2 : ℤ) • α.val)
            then posVar (typeB n) K α * negVar (typeB n) K γ else 0) = 0 := by
          refine Finset.sum_eq_zero fun γ _ => ?_
          rw [ite_eq_right]; intro hc; exact hnot_mem (hc.1 ▸ γ.property)
        rw [h0, mul_zero]
    simp_rw [hper_f]
    exact typeB_pair_swap_sum_zero (K := K) (negVar (typeB n) K) (posVar (typeB n) K α) hpq
  -- Dispatch on the three root types of α
  rcases (mem_posRootsB n α.val).mp α.property with ⟨p, q, hpq, hqn, hα⟩ | ⟨p, q, hpq, hqn, hα⟩ | ⟨p, hpn, hα⟩
  · let p' : Fin (2 * halfB n) := ⟨p, by unfold halfB; omega⟩
    let q' : Fin (2 * halfB n) := ⟨q, by unfold halfB; omega⟩
    refine hof_pq p' q' hpq (fun a b hab => ?_) (fun a b hab hq => ?_)
    · rw [(typeB_edgeRoot_add_posRoot n hab α).2.2.2]
      constructor
      · rintro (⟨p₂, q₂, hpq₂, hqn₂, hα₂, hcond⟩ | ⟨_, _, p₂, hp₂n, _, hα₂⟩)
        · have hv1 := congrFun (congrArg (vecB n) (hα.symm.trans hα₂)) ⟨p, by omega⟩
          have hv2 := congrFun (congrArg (vecB n) (hα.symm.trans hα₂)) ⟨q, hqn⟩
          rw [vecB_rootMinusB n hpq hqn, vecB_rootMinusB n hpq₂ hqn₂] at hv1 hv2
          dsimp only at hv1 hv2
          have hp_eq : p' = p₂ := Fin.ext (by split_ifs at hv1 hv2 <;> omega)
          have hq_eq : q' = q₂ := Fin.ext (by split_ifs at hv1 hv2 <;> omega)
          rwa [hp_eq, hq_eq]
        · exfalso
          have he := congrArg (eSumB n) (hα.symm.trans hα₂)
          rw [eSumB_rootMinusB n hpq hqn, eSumB_rootOneB n hp₂n] at he; omega
      · intro hcond; exact Or.inl ⟨p', q', hpq, hqn, hα, hcond⟩
    · apply vecB_injective n; funext m
      rw [vecB_add, vecB_edgeRootB, hα, vecB_rootMinusB n hpq hqn, vecB_edgeRootB]
      unfold epsB
      rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [ite_eq_left rfl]; dsimp only [p', q']; split_ifs <;> omega
      · rw [ite_eq_right (ne_of_gt hab)]; dsimp only [p', q']; split_ifs <;> omega
  · -- α = rootPlusB n p q: NEVER adds to any edgeRootB
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun e _ => ?_
    have helt := ((mem_matchingEdges f e.val).mp e.property).1
    have hnot : (edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + α.val ∉ (typeB n).posRoots := by
      rw [(typeB_edgeRoot_add_posRoot n helt α).2.2.2]
      rintro (⟨p₂, q₂, hpq₂, hqn₂, hα₂, _⟩ | ⟨_, _, p₂, hp₂n, _, hα₂⟩)
      · have he := congrArg (eSumB n) (hα.symm.trans hα₂)
        rw [eSumB_rootPlusB n hpq hqn, eSumB_rootMinusB n hpq₂ hqn₂] at he; omega
      · have he := congrArg (eSumB n) (hα.symm.trans hα₂)
        rw [eSumB_rootPlusB n hpq hqn, eSumB_rootOneB n hp₂n] at he; omega
    have h0 : (∑ γ : ↥(typeB n).posRoots,
        if γ.val = (edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + α.val ∧
            ¬ IsSignedRoot (typeB n) ((edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + (2 : ℤ) • α.val)
        then posVar (typeB n) K α * negVar (typeB n) K γ else 0) = 0 := by
      refine Finset.sum_eq_zero fun γ _ => ?_
      rw [ite_eq_right]; intro hc; exact hnot (hc.1 ▸ γ.property)
    rw [h0, mul_zero]
  · -- α = rootOneB n p
    by_cases ho : n % 2 = 1
    · let p' : Fin (2 * halfB n) := ⟨p, by unfold halfB; omega⟩
      let q' : Fin (2 * halfB n) := ⟨n, by unfold halfB; omega⟩
      refine hof_pq p' q' hpn (fun a b hab => ?_) (fun a b hab hq => ?_)
      · rw [(typeB_edgeRoot_add_posRoot n hab α).2.2.2]
        constructor
        · rintro (⟨p₂, q₂, hpq₂, hqn₂, hα₂, _⟩ | ⟨_, hbn, p₂, hp₂n, hp₂a, hα₂⟩)
          · exfalso
            have he := congrArg (eSumB n) (hα.symm.trans hα₂)
            rw [eSumB_rootOneB n hpn, eSumB_rootMinusB n hpq₂ hqn₂] at he; omega
          · have hv := congrFun (congrArg (vecB n) (hα.symm.trans hα₂)) ⟨p, hpn⟩
            rw [vecB_rootOneB n hpn, vecB_rootOneB n hp₂n] at hv
            dsimp only at hv
            have hp_eq : p' = p₂ := Fin.ext (by split_ifs at hv <;> omega)
            exact Or.inr ⟨Fin.ext hbn.symm, hp_eq ▸ hp₂a⟩
        · rintro (⟨rfl, _⟩ | ⟨rfl, hpa⟩)
          · exfalso; have := b.isLt; have hlt : q'.val < b.val := hab; dsimp [q'] at hlt; unfold halfB at this; omega
          · exact Or.inr ⟨ho, rfl, p', hpn, hpa, hα⟩
      · apply vecB_injective n; funext m
        rw [vecB_add, vecB_edgeRootB, hα, vecB_rootOneB n hpn, vecB_edgeRootB]
        unfold epsB
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exfalso; have := b.isLt; have hlt : q'.val < b.val := hab; dsimp [q'] at hlt; unfold halfB at this; omega
        · rw [ite_eq_right (ne_of_gt hab)]; dsimp only [p', q']
          have hm_ne : m.val ≠ n := by have := m.isLt; omega
          rw [ite_eq_right hm_ne]; split_ifs <;> omega
    · -- Even n: α = rootOneB n p NEVER adds to any edgeRootB
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun e _ => ?_
      have helt := ((mem_matchingEdges f e.val).mp e.property).1
      have hnot : (edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + α.val ∉ (typeB n).posRoots := by
        rw [(typeB_edgeRoot_add_posRoot n helt α).2.2.2]
        rintro (⟨p₂, q₂, hpq₂, hqn₂, hα₂, _⟩ | ⟨ho', _, _, _, _, _⟩)
        · have he := congrArg (eSumB n) (hα.symm.trans hα₂)
          rw [eSumB_rootOneB n hpn, eSumB_rootMinusB n hpq₂ hqn₂] at he; omega
        · exact ho ho'
      have h0 : (∑ γ : ↥(typeB n).posRoots,
          if γ.val = (edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + α.val ∧
              ¬ IsSignedRoot (typeB n) ((edgeRootB n e.val.1 e.val.2 (ne_of_lt helt)).val + (2 : ℤ) • α.val)
          then posVar (typeB n) K α * negVar (typeB n) K γ else 0) = 0 := by
        refine Finset.sum_eq_zero fun γ _ => ?_
        rw [ite_eq_right]; intro hc; exact hnot (hc.1 ▸ γ.property)
      rw [h0, mul_zero]

/-- **Full `B_n` Pfaffian Cocycle Theorem (`degrees.tex` L421–431):**
For every `n ≥ 3` and every characteristic-2 field `K`, the spin Pfaffian is a `dQ`-cocycle
on the full Chevalley restricted Lie algebra `so_{2n+1}` (`chevDer = 0`) and on `B₁⁻`
(`borelDer = 0`). -/
theorem typeB_pfaffian_cocycle (K : Type) [Field K] [CharP K 2] (n : ℕ) (hn : 3 ≤ n) :
    chevDer (typeB n) K (pfaffian (pfaffianMatrixB K n)) = 0 ∧
    borelDer (typeB n) K (pfaffian (pfaffianMatrixBBorel K n)) = 0 := by
  classical
  have hfull : chevDer (typeB n) K (pfaffian (pfaffianMatrixB K n)) = 0 := by
    unfold pfaffian
    rw [map_sum]
    have hexp : ∀ f : PerfectMatching (halfB n),
        chevDer (typeB n) K (∏ e ∈ matchingEdges f, pfaffianMatrixB K n e.1 e.2) =
        (∑ e ∈ (matchingEdges f).attach,
          (∏ e' ∈ (matchingEdges f).erase e.val,
            if h' : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h') else 0) *
          (∑ p ∈ negSplits (typeB n)
              (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)),
            ∏ γ ∈ p, negVar (typeB n) K γ)) +
        (∑ α : ↥(typeB n).posRoots,
          ∑ e ∈ (matchingEdges f).attach,
            (∏ e' ∈ (matchingEdges f).erase e.val,
              if h' : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h') else 0) *
            (∑ γ : ↥(typeB n).posRoots,
              if γ.val = (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + α.val ∧
                  ¬ IsSignedRoot (typeB n)
                    ((edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + (2 : ℤ) • α.val)
              then posVar (typeB n) K α * negVar (typeB n) K γ else 0)) := by
      intro f
      rw [chevDer_prod, ← Finset.sum_attach (matchingEdges f)]
      have hterm : ∀ e : ↥(matchingEdges f),
          (∏ e' ∈ (matchingEdges f).erase e.val, pfaffianMatrixB K n e'.1 e'.2) *
            chevDer (typeB n) K (pfaffianMatrixB K n e.val.1 e.val.2) =
          (∑ i : Fin n, ((cartanPair (cartanB n)
              (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val (unitVec i) : ℤ) : K) •
            (toralVar (typeB n) K i * ∏ e' ∈ matchingEdges f, pfaffianMatrixB K n e'.1 e'.2)) +
          ((∏ e' ∈ (matchingEdges f).erase e.val,
              if h' : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h') else 0) *
            (∑ p ∈ negSplits (typeB n)
              (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)),
              ∏ γ ∈ p, negVar (typeB n) K γ)) +
          ((∏ e' ∈ (matchingEdges f).erase e.val,
              if h' : e'.1 ≠ e'.2 then negVar (typeB n) K (edgeRootB n e'.1 e'.2 h') else 0) *
            (∑ α : ↥(typeB n).posRoots, ∑ γ : ↥(typeB n).posRoots,
              if γ.val = (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + α.val ∧
                  ¬ IsSignedRoot (typeB n)
                    ((edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val + (2 : ℤ) • α.val)
              then posVar (typeB n) K α * negVar (typeB n) K γ else 0)) := by
        intro e
        have hne : e.val.1 ≠ e.val.2 := ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1
        have hM : pfaffianMatrixB K n e.val.1 e.val.2 =
            negVar (typeB n) K (edgeRootB n e.val.1 e.val.2 hne) := dite_eq_left hne
        rw [hM, chevDer_negVar, mul_add, mul_add]
        congr 2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul_comm]
        congr 1
        have hprod : (∏ e' ∈ (matchingEdges f).erase e.val, pfaffianMatrixB K n e'.1 e'.2) *
            negVar (typeB n) K (edgeRootB n e.val.1 e.val.2 hne) =
            ∏ e' ∈ matchingEdges f, pfaffianMatrixB K n e'.1 e'.2 := by
          rw [← hM, mul_comm,
            Finset.mul_prod_erase (matchingEdges f) (fun e' => pfaffianMatrixB K n e'.1 e'.2) e.property]
        rw [← hprod]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      -- Toral sum vanishes for every matching f because ∑ e, edgeRootB e = twoSpinB n pairs evenly with all α_i^∨
      have htoral0 : (∑ e ∈ (matchingEdges f).attach,
          ∑ i : Fin n, ((cartanPair (cartanB n)
              (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val (unitVec i) : ℤ) : K) •
            (toralVar (typeB n) K i * ∏ e' ∈ matchingEdges f, pfaffianMatrixB K n e'.1 e'.2)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_smul]
        have hcoeff0 : (∑ e ∈ (matchingEdges f).attach,
            ((cartanPair (cartanB n)
              (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val (unitVec i) : ℤ) : K)) = 0 := by
          rw [← Int.cast_sum]
          have hsum_e : (∑ e ∈ (matchingEdges f).attach,
              (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val) = twoSpinB n := by
            have hmem := matchingSetB_mem n hn f
            rw [minPartSet, partSet, Finset.mem_filter, typeB_spin_twoLamVec n hn] at hmem
            rw [← hmem.2.2, matchingSetB, Finset.sum_image (fun _ _ _ _ h => matchingSetB_inj_edges n f h)]
          have hcp : (∑ e ∈ (matchingEdges f).attach,
              cartanPair (cartanB n)
                (edgeRootB n e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)).val (unitVec i)) =
              cartanPair (cartanB n) (twoSpinB n) (unitVec i) := by
            rw [← hsum_e, cartanPair_sum_left]
          rw [hcp, cartanPair_twoSpinB n hn i]
          split_ifs
          · simp
          · norm_cast; exact CharTwo.two_eq_zero
        rw [hcoeff0, zero_smul]
      rw [htoral0, zero_add]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl (fun f _ => hexp f), Finset.sum_add_distrib, typeB_typeI_zero K n, zero_add,
      Finset.sum_comm]
    exact Finset.sum_eq_zero fun α _ => typeB_typeII_at_zero K n α
  refine ⟨hfull, borelDer_eq_zero_of_chevDer (typeB n) K ?_⟩
  obtain ⟨h1, _, h3⟩ := typeB_partPoly_eq_pfaffian K n hn
  rw [← h3, ofBorel_partPolyBorel, h1, hfull]

/-- **`U`-Invariance Theorem for `B_n` (`n ≥ 3`):**
For every positive root `α` and every `t : K`, `posRootAction (typeB n) K α t` fixes
the spin Pfaffian in `Q_B`. -/
theorem typeB_pfaffian_U_invariant (K : Type) [Field K] [CharP K 2] (n : ℕ)
    (α : ↥(typeB n).posRoots) (t : K) :
    posRootAction (typeB n) K α t (pfaffian (pfaffianMatrixBQB K n)) =
      pfaffian (pfaffianMatrixBQB K n) := by
  classical
  -- Helper when α corresponds to p < q (rootMinusB p q or rootOneB p with q = n)
  have hof_pq : ∀ (p q : Fin (2 * halfB n)) (hpq : p < q),
      (∀ (a b : Fin (2 * halfB n)) (hab : a < b),
        (edgeRootB n a b (ne_of_lt hab)).val + α.val ∈ (typeB n).posRoots ↔
          (q = a ∧ p ≠ b) ∨ (q = b ∧ p ≠ a)) →
      (∀ (a b : Fin (2 * halfB n)) (hab : a < b),
        ∀ hq : (q = a ∧ p ≠ b) ∨ (q = b ∧ p ≠ a),
          (edgeRootB n a b (ne_of_lt hab)).val + α.val =
            (edgeRootB n p (if q = a then b else a) (by
              rcases hq with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
              · rw [ite_eq_left rfl]; exact hne
              · rw [ite_eq_right (ne_of_gt hab)]; exact hne)).val) →
      posRootAction (typeB n) K α t (pfaffian (pfaffianMatrixBQB K n)) =
        pfaffian (pfaffianMatrixBQB K n) := by
    intro p q hpq hiff hadd_eq
    unfold pfaffian
    rw [map_sum]
    have hper_f : ∀ f : PerfectMatching (halfB n),
        posRootAction (typeB n) K α t (∏ e ∈ matchingEdges f, pfaffianMatrixBQB K n e.1 e.2) =
        (∏ e ∈ matchingEdges f, pfaffianMatrixBQB K n e.1 e.2) +
        if h : f.val p ≠ q then
          let eQ := if q < f.val q then (q, f.val q) else (f.val q, q)
          (∏ e' ∈ (matchingEdges f).erase eQ,
            if h' : e'.1 ≠ e'.2 then (X (edgeRootB n e'.1 e'.2 h') : MvPolynomial ↥(typeB n).posRoots K) else 0) *
          (C t * X (edgeRootB n p (f.val q) (fun heq => h (by rw [heq, f.property.1]))))
        else 0 := by
      intro f
      rw [map_prod]
      have hfix : ∀ e ∈ matchingEdges f,
          (¬ ((q = e.1 ∧ p ≠ e.2) ∨ (q = e.2 ∧ p ≠ e.1))) →
          posRootAction (typeB n) K α t (pfaffianMatrixBQB K n e.1 e.2) =
            pfaffianMatrixBQB K n e.1 e.2 := by
        intro e he hnot
        have helt := ((mem_matchingEdges f e).mp he).1
        have hM : pfaffianMatrixBQB K n e.1 e.2 = X (edgeRootB n e.1 e.2 (ne_of_lt helt)) :=
          dite_eq_left (ne_of_lt helt)
        rw [hM]
        have hno1 : (edgeRootB n e.1 e.2 (ne_of_lt helt)).val + α.val ∉ (typeB n).posRoots := by
          rw [hiff e.1 e.2 helt]; exact hnot
        have h23 := typeB_edgeRoot_add_posRoot n helt α
        exact posRootAction_X_zero (typeB n) K t (stringUp_eq_zero (typeB n) hno1 h23.2.1 h23.2.2.1)
      by_cases hfpq : f.val p ≠ q
      · rw [dite_eq_left hfpq]
        let eQ := if q < f.val q then (q, f.val q) else (f.val q, q)
        have heQ : eQ ∈ matchingEdges f := by
          rw [mem_matchingEdges]; dsimp only [eQ]
          rcases lt_trichotomy q (f.val q) with h | h | h
          · rw [ite_eq_left h]; exact ⟨h, rfl⟩
          · exact (f.property.2 q h.symm).elim
          · rw [ite_eq_right (lt_asymm h)]; exact ⟨h, f.property.1 q⟩
        rw [← Finset.mul_prod_erase _ _ heQ]
        have hrest : (∏ e' ∈ (matchingEdges f).erase eQ,
            posRootAction (typeB n) K α t (pfaffianMatrixBQB K n e'.1 e'.2)) =
            ∏ e' ∈ (matchingEdges f).erase eQ, pfaffianMatrixBQB K n e'.1 e'.2 := by
          refine Finset.prod_congr rfl fun e' he' => hfix e' (Finset.mem_of_mem_erase he') ?_
          have hne := (Finset.mem_erase.mp he').1
          have hm := (Finset.mem_erase.mp he').2
          have helt := ((mem_matchingEdges f e').mp hm).1
          have hefe := ((mem_matchingEdges f e').mp hm).2
          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · apply hne; dsimp only [eQ]; rw [hefe, ite_eq_left helt]
          · apply hne; have h1 : e'.1 = f.val e'.2 := by rw [← hefe, f.property.1]
            dsimp only [eQ]; rw [← h1, ite_eq_right (lt_asymm helt)]
        rw [hrest]
        have helt := ((mem_matchingEdges f eQ).mp heQ).1
        have hM : pfaffianMatrixBQB K n eQ.1 eQ.2 = X (edgeRootB n eQ.1 eQ.2 (ne_of_lt helt)) :=
          dite_eq_left (ne_of_lt helt)
        have hq_cond : (q = eQ.1 ∧ p ≠ eQ.2) ∨ (q = eQ.2 ∧ p ≠ eQ.1) := by
          dsimp only [eQ]
          by_cases hlt : q < f.val q
          · rw [ite_eq_left hlt]; exact Or.inl ⟨rfl, fun heq => hfpq (by rw [heq, f.property.1])⟩
          · rw [ite_eq_right hlt]; exact Or.inr ⟨rfl, fun heq => hfpq (by rw [heq, f.property.1])⟩
        have hmem1 : (edgeRootB n eQ.1 eQ.2 (ne_of_lt helt)).val + α.val ∈ (typeB n).posRoots :=
          (hiff eQ.1 eQ.2 helt).mpr hq_cond
        have h23 := typeB_edgeRoot_add_posRoot n helt α
        have hstr1 : stringUp (typeB n) α (edgeRootB n eQ.1 eQ.2 (ne_of_lt helt)) = 1 :=
          stringUp_eq_one (typeB n) hmem1 h23.2.1 h23.2.2.1
        have hact : posRootAction (typeB n) K α t (pfaffianMatrixBQB K n eQ.1 eQ.2) =
            pfaffianMatrixBQB K n eQ.1 eQ.2 +
            C t * X (edgeRootB n p (f.val q) (fun heq => hfpq (by rw [heq, f.property.1]))) := by
          rw [hM, posRootAction_X_one (typeB n) K t hstr1 hmem1]
          congr 2
          apply congrArg X
          apply Subtype.ext
          dsimp only
          rw [hadd_eq eQ.1 eQ.2 helt hq_cond]
          have hother : (if q = eQ.1 then eQ.2 else eQ.1) = f.val q := by
            by_cases hlt : q < f.val q
            · simp only [eQ, hlt, ↓reduceIte]
            · simp only [eQ, hlt, ↓reduceIte, ite_eq_right (f.property.2 q).symm]
          apply vecB_injective n; funext m; rw [vecB_edgeRootB, vecB_edgeRootB, hother]
        rw [hact, add_mul,
          Finset.mul_prod_erase (matchingEdges f) (fun e' => pfaffianMatrixBQB K n e'.1 e'.2) heQ]
        congr 1; rw [mul_comm]; rfl
      · rw [dite_eq_right hfpq, add_zero]
        push Not at hfpq
        refine Finset.prod_congr rfl fun e he => hfix e he ?_
        have helt := ((mem_matchingEdges f e).mp he).1
        have hefe := ((mem_matchingEdges f e).mp he).2
        rintro (⟨rfl, hpb⟩ | ⟨rfl, hpa⟩)
        · exact hpb (by rw [← hefe, ← hfpq, f.property.1])
        · exact hpa (f.val.injective (hfpq.trans hefe.symm))
    rw [Finset.sum_congr rfl (fun f _ => hper_f f), Finset.sum_add_distrib]
    rw [typeB_pair_swap_sum_zero (K := K) (X : ↥(typeB n).posRoots → MvPolynomial ↥(typeB n).posRoots K) (C t) hpq,
      add_zero]
  -- Dispatch on the three root types of α
  rcases (mem_posRootsB n α.val).mp α.property with ⟨p, q, hpq, hqn, hα⟩ | ⟨p, q, hpq, hqn, hα⟩ | ⟨p, hpn, hα⟩
  · let p' : Fin (2 * halfB n) := ⟨p, by unfold halfB; omega⟩
    let q' : Fin (2 * halfB n) := ⟨q, by unfold halfB; omega⟩
    refine hof_pq p' q' hpq (fun a b hab => ?_) (fun a b hab hq => ?_)
    · rw [(typeB_edgeRoot_add_posRoot n hab α).2.2.2]
      constructor
      · rintro (⟨p₂, q₂, hpq₂, hqn₂, hα₂, hcond⟩ | ⟨_, _, p₂, hp₂n, _, hα₂⟩)
        · have hv1 := congrFun (congrArg (vecB n) (hα.symm.trans hα₂)) ⟨p, by omega⟩
          have hv2 := congrFun (congrArg (vecB n) (hα.symm.trans hα₂)) ⟨q, hqn⟩
          rw [vecB_rootMinusB n hpq hqn, vecB_rootMinusB n hpq₂ hqn₂] at hv1 hv2
          dsimp only at hv1 hv2
          have hp_eq : p' = p₂ := Fin.ext (by split_ifs at hv1 hv2 <;> omega)
          have hq_eq : q' = q₂ := Fin.ext (by split_ifs at hv1 hv2 <;> omega)
          rwa [hp_eq, hq_eq]
        · exfalso
          have he := congrArg (eSumB n) (hα.symm.trans hα₂)
          rw [eSumB_rootMinusB n hpq hqn, eSumB_rootOneB n hp₂n] at he; omega
      · intro hcond; exact Or.inl ⟨p', q', hpq, hqn, hα, hcond⟩
    · apply vecB_injective n; funext m
      rw [vecB_add, vecB_edgeRootB, hα, vecB_rootMinusB n hpq hqn, vecB_edgeRootB]
      unfold epsB
      rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [ite_eq_left rfl]; dsimp only [p', q']; split_ifs <;> omega
      · rw [ite_eq_right (ne_of_gt hab)]; dsimp only [p', q']; split_ifs <;> omega
  · unfold pfaffian; rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_prod]; refine Finset.prod_congr rfl fun e he => ?_
    have helt := ((mem_matchingEdges f e).mp he).1
    have hM : pfaffianMatrixBQB K n e.1 e.2 = X (edgeRootB n e.1 e.2 (ne_of_lt helt)) :=
      dite_eq_left (ne_of_lt helt)
    rw [hM]
    have hnot : (edgeRootB n e.1 e.2 (ne_of_lt helt)).val + α.val ∉ (typeB n).posRoots := by
      rw [(typeB_edgeRoot_add_posRoot n helt α).2.2.2]
      rintro (⟨p₂, q₂, hpq₂, hqn₂, hα₂, _⟩ | ⟨_, _, p₂, hp₂n, _, hα₂⟩)
      · have he := congrArg (eSumB n) (hα.symm.trans hα₂)
        rw [eSumB_rootPlusB n hpq hqn, eSumB_rootMinusB n hpq₂ hqn₂] at he; omega
      · have he := congrArg (eSumB n) (hα.symm.trans hα₂)
        rw [eSumB_rootPlusB n hpq hqn, eSumB_rootOneB n hp₂n] at he; omega
    have h23 := typeB_edgeRoot_add_posRoot n helt α
    exact posRootAction_X_zero (typeB n) K t (stringUp_eq_zero (typeB n) hnot h23.2.1 h23.2.2.1)
  · by_cases ho : n % 2 = 1
    · let p' : Fin (2 * halfB n) := ⟨p, by unfold halfB; omega⟩
      let q' : Fin (2 * halfB n) := ⟨n, by unfold halfB; omega⟩
      refine hof_pq p' q' hpn (fun a b hab => ?_) (fun a b hab hq => ?_)
      · rw [(typeB_edgeRoot_add_posRoot n hab α).2.2.2]
        constructor
        · rintro (⟨p₂, q₂, hpq₂, hqn₂, hα₂, _⟩ | ⟨_, hbn, p₂, hp₂n, hp₂a, hα₂⟩)
          · exfalso
            have he := congrArg (eSumB n) (hα.symm.trans hα₂)
            rw [eSumB_rootOneB n hpn, eSumB_rootMinusB n hpq₂ hqn₂] at he; omega
          · have hv := congrFun (congrArg (vecB n) (hα.symm.trans hα₂)) ⟨p, hpn⟩
            rw [vecB_rootOneB n hpn, vecB_rootOneB n hp₂n] at hv
            dsimp only at hv
            have hp_eq : p' = p₂ := Fin.ext (by split_ifs at hv <;> omega)
            exact Or.inr ⟨Fin.ext hbn.symm, hp_eq ▸ hp₂a⟩
        · rintro (⟨rfl, _⟩ | ⟨rfl, hpa⟩)
          · exfalso; have := b.isLt; have hlt : q'.val < b.val := hab; dsimp [q'] at hlt; unfold halfB at this; omega
          · exact Or.inr ⟨ho, rfl, p', hpn, hpa, hα⟩
      · apply vecB_injective n; funext m
        rw [vecB_add, vecB_edgeRootB, hα, vecB_rootOneB n hpn, vecB_edgeRootB]
        unfold epsB
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exfalso; have := b.isLt; have hlt : q'.val < b.val := hab; dsimp [q'] at hlt; unfold halfB at this; omega
        · rw [ite_eq_right (ne_of_gt hab)]; dsimp only [p', q']
          have hm_ne : m.val ≠ n := by have := m.isLt; omega
          rw [ite_eq_right hm_ne]; split_ifs <;> omega
    · unfold pfaffian; rw [map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_prod]; refine Finset.prod_congr rfl fun e he => ?_
      have helt := ((mem_matchingEdges f e).mp he).1
      have hM : pfaffianMatrixBQB K n e.1 e.2 = X (edgeRootB n e.1 e.2 (ne_of_lt helt)) :=
        dite_eq_left (ne_of_lt helt)
      rw [hM]
      have hnot : (edgeRootB n e.1 e.2 (ne_of_lt helt)).val + α.val ∉ (typeB n).posRoots := by
        rw [(typeB_edgeRoot_add_posRoot n helt α).2.2.2]
        rintro (⟨p₂, q₂, hpq₂, hqn₂, hα₂, _⟩ | ⟨ho', _, _, _, _, _⟩)
        · have he := congrArg (eSumB n) (hα.symm.trans hα₂)
          rw [eSumB_rootOneB n hpn, eSumB_rootMinusB n hpq₂ hqn₂] at he; omega
        · exact ho ho'
      have h23 := typeB_edgeRoot_add_posRoot n helt α
      exact posRootAction_X_zero (typeB n) K t (stringUp_eq_zero (typeB n) hnot h23.2.1 h23.2.2.1)

/-- **Cascade Evaluation Theorem for `B_n` (`n ≥ 3`):**
`cascadeEval (typeB n) K (pfaffian (pfaffianMatrixB K n)) = 1`. -/
theorem typeB_pfaffian_cascadeEval (K : Type) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    cascadeEval (typeB n) K (pfaffian (pfaffianMatrixB K n)) = 1 := by
  classical
  -- The unique cascade matching pairs 2j ↔ 2j + 1
  let fn₀ : Fin (2 * halfB n) → Fin (2 * halfB n) := fun i =>
    if h : i.val % 2 = 0 then ⟨i.val + 1, by have := i.isLt; omega⟩
    else ⟨i.val - 1, by have := i.isLt; omega⟩
  have hfn₀_inv : ∀ i, fn₀ (fn₀ i) = i := fun i => by
    have hi := i.isLt
    dsimp only [fn₀]
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceDIte, show (i.val + 1) % 2 ≠ 0 by omega]; apply Fin.ext; dsimp only; omega
    · simp only [h, ↓reduceDIte, show (i.val - 1) % 2 = 0 by omega]; apply Fin.ext; dsimp only; omega
  have hfn₀_ne : ∀ i, fn₀ i ≠ i := fun i => by
    dsimp only [fn₀]
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceDIte]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    · simp only [h, ↓reduceDIte]; intro he; have := congrArg Fin.val he; dsimp at this; omega
  let f₀ : PerfectMatching (halfB n) :=
    ⟨{ toFun := fn₀, invFun := fn₀, left_inv := hfn₀_inv, right_inv := hfn₀_inv }, hfn₀_inv, hfn₀_ne⟩
  have hcas_eq : (matchingSetB n f₀).image Subtype.val = cascadeSupport (typeB n) (spinWeightB n hn) := by
    have hsub : (matchingSetB n f₀).image Subtype.val ⊆ cascadeSupport (typeB n) (spinWeightB n hn) := by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨⟨a, b⟩, hab⟩, _, rfl⟩ := Finset.mem_image.mp hβ
      obtain ⟨hlt, hfa⟩ := (mem_matchingEdges f₀ (a, b)).mp hab
      rw [typeB_spin_cascadeSupport_eq n hn, Finset.mem_image]
      have ha_ev : a.val % 2 = 0 := by
        change fn₀ a = b at hfa
        by_contra hodd
        dsimp only [fn₀] at hfa; rw [dite_eq_right hodd] at hfa
        have hlt' : a.val < b.val := hlt
        have hval := congrArg Fin.val hfa
        dsimp only at hval
        omega
      have hb_val : b.val = a.val + 1 := by
        change fn₀ a = b at hfa; dsimp only [fn₀] at hfa; rw [dite_eq_left ha_ev] at hfa
        exact (congrArg Fin.val hfa).symm
      refine ⟨⟨a.val / 2, by have := a.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      apply vecB_injective n; funext m
      rw [vecB_edgeRootB, vecB_edgeRootB]; unfold epsB; dsimp only
      split_ifs <;> omega
    have hcard : ((matchingSetB n f₀).image Subtype.val).card =
        (cascadeSupport (typeB n) (spinWeightB n hn)).card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        matchingSetB, Finset.card_image_of_injective _ (matchingSetB_inj_edges n f₀),
        Finset.card_attach, matchingEdges_card f₀, typeB_spin_cascadeSupport_card n hn]
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  obtain ⟨hpoly, _, _⟩ := typeB_partPoly_eq_pfaffian K n hn
  rw [← hpoly, partPoly, map_sum]
  rw [Finset.sum_eq_single (matchingSetB n f₀)]
  · rw [map_prod]
    refine Finset.prod_eq_one fun β hβ => ?_
    have hcas : β.val ∈ (typeB n).cascade := by
      have hm : β.val ∈ cascadeSupport (typeB n) (spinWeightB n hn) := by
        rw [← hcas_eq]; exact Finset.mem_image_of_mem _ hβ
      exact (Finset.mem_filter.mp hm).1
    simp [cascadeEval, negVar, hcas]
  · intro S hS hne
    rw [map_prod]
    have hcard_eq : S.card = (matchingSetB n f₀).card := by
      rw [minPartSet, partSet, Finset.mem_filter] at hS
      have h0 := matchingSetB_mem n hn f₀
      rw [minPartSet, partSet, Finset.mem_filter] at h0
      rw [hS.2.1, h0.2.1]
    have hnot_sub : ¬ S ⊆ matchingSetB n f₀ := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
    obtain ⟨β, hβS, hβnc⟩ := Finset.not_subset.mp hnot_sub
    refine Finset.prod_eq_zero hβS ?_
    have hβ_not_cas : β.val ∉ (typeB n).cascade := by
      intro hcas
      apply hβnc
      have hmem_supp : β.val ∈ cascadeSupport (typeB n) (spinWeightB n hn) := by
        rw [cascadeSupport, Finset.mem_filter]
        refine ⟨hcas, ?_⟩
        rw [minPartSet, partSet, Finset.mem_filter, typeB_spin_cascadeSupport_card n hn,
          typeB_spin_twoLamVec n hn] at hS
        obtain ⟨_, hprops, _, _⟩ := typeB_spin_multiset_characterization n hn S.val hS.2.1 hS.2.2
        exact (hprops β hβS).1
      rw [← hcas_eq, Finset.mem_image] at hmem_supp
      obtain ⟨β', hβ', hEq⟩ := hmem_supp
      exact Subtype.ext hEq ▸ hβ'
    simp [cascadeEval, negVar, hβ_not_cas]
  · intro h; exact (h (matchingSetB_mem n hn f₀)).elim

/-! ### Specialization to `B_{4j+1}` (`j ≥ 1`) and explicit `B₃`, `B₄` degree-2 classes -/

/-- **Specialization to `B_{4j+1}` (`j ≥ 1`, `degrees.tex` L428–429):**
In type `B_{4j+1}` (`j ≥ 1`), `halfB (4*j+1) = 2*j + 1`, so the spin Pfaffian is an explicit
nonzero `dQ`-cocycle of degree `2j + 1` and weight `2ω_{4j+1}` (with `(4j + 1)!!` terms),
matching the first nonzero odd cohomology degree `2j + 1` of any simply connected reductive
group of type `B_{4j+1}` (`typeB_4j1_first_odd_cohomology`). -/
theorem typeB_4j1_spin_cocycle (K : Type) [Field K] [CharP K 2] (j : ℕ) (hj : 1 ≤ j) :
    halfB (4 * j + 1) = 2 * j + 1 ∧
    (minPartSet (typeB (4 * j + 1)) (spinWeightB (4 * j + 1) (by omega))).card =
      doubleFactorial (4 * j + 1) ∧
    partPoly (typeB (4 * j + 1)) K
        (minPartSet (typeB (4 * j + 1)) (spinWeightB (4 * j + 1) (by omega))) =
      pfaffian (pfaffianMatrixB K (4 * j + 1)) ∧
    chevDer (typeB (4 * j + 1)) K (pfaffian (pfaffianMatrixB K (4 * j + 1))) = 0 ∧
    borelDer (typeB (4 * j + 1)) K (pfaffian (pfaffianMatrixBBorel K (4 * j + 1))) = 0 ∧
    (∀ (α : ↥(typeB (4 * j + 1)).posRoots) (t : K),
      posRootAction (typeB (4 * j + 1)) K α t (pfaffian (pfaffianMatrixBQB K (4 * j + 1))) =
        pfaffian (pfaffianMatrixBQB K (4 * j + 1))) ∧
    cascadeEval (typeB (4 * j + 1)) K (pfaffian (pfaffianMatrixB K (4 * j + 1))) = 1 := by
  have hh : halfB (4 * j + 1) = 2 * j + 1 := by unfold halfB; omega
  have hcard := typeB_spin_partSet_card (4 * j + 1) (by omega)
  rw [hh, show 2 * (2 * j + 1) - 1 = 4 * j + 1 by omega] at hcard
  obtain ⟨hc1, hc2⟩ := typeB_pfaffian_cocycle K (4 * j + 1) (by omega)
  exact ⟨hh, hcard, (typeB_partPoly_eq_pfaffian K (4 * j + 1) (by omega)).1, hc1, hc2,
    fun α t => typeB_pfaffian_U_invariant K (4 * j + 1) α t,
    typeB_pfaffian_cascadeEval K (4 * j + 1) (by omega)⟩

/-- **Explicit `B₃` Degree-2, 3-Term Pfaffian (`degrees.tex` L429–431):**
In type `B₃` (`halfB 3 = 2`), the spin Pfaffian is `c_{e_0+e_1} c_{e_2} + c_{e_0+e_2} c_{e_1} +
c_{e_1+e_2} c_{e_0}` (degree 2, weight `2ω₃`), already a nonzero cocycle on `B₁⁻` and on `so₇`. -/
theorem typeB3_spin_explicit (K : Type) [Field K] [CharP K 2] :
    (minPartSet (typeB 3) (spinWeightB 3 le_rfl)).card = 3 ∧
    (cascadeSupport (typeB 3) (spinWeightB 3 le_rfl)).card = 2 ∧
    pfaffian (pfaffianMatrixB K 3) =
      negVar (typeB 3) K (edgeRootB 3 0 1 (by decide)) *
        negVar (typeB 3) K (edgeRootB 3 2 3 (by decide)) +
      negVar (typeB 3) K (edgeRootB 3 0 2 (by decide)) *
        negVar (typeB 3) K (edgeRootB 3 1 3 (by decide)) +
      negVar (typeB 3) K (edgeRootB 3 0 3 (by decide)) *
        negVar (typeB 3) K (edgeRootB 3 1 2 (by decide)) ∧
    chevDer (typeB 3) K (pfaffian (pfaffianMatrixB K 3)) = 0 ∧
    borelDer (typeB 3) K (pfaffian (pfaffianMatrixBBorel K 3)) = 0 ∧
    cascadeEval (typeB 3) K (pfaffian (pfaffianMatrixB K 3)) = 1 := by
  obtain ⟨hc1, hc2⟩ := typeB_pfaffian_cocycle K 3 le_rfl
  refine ⟨by simpa [halfB, doubleFactorial] using typeB_spin_partSet_card 3 le_rfl,
    by simpa [halfB] using typeB_spin_cascadeSupport_card 3 le_rfl, ?_, hc1, hc2,
    typeB_pfaffian_cascadeEval K 3 le_rfl⟩
  rw [pfaffian_four]
  simp only [pfaffianMatrixB, dite_eq_left (show (0 : Fin 4) ≠ 1 by decide),
    dite_eq_left (show (2 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (0 : Fin 4) ≠ 2 by decide),
    dite_eq_left (show (1 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (0 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (1 : Fin 4) ≠ 2 by decide)]

/-- **Explicit `B₄` Degree-2, 3-Term Pfaffian (`degrees.tex` L429–431):**
In type `B₄` (`halfB 4 = 2`), the spin Pfaffian is `c_{e_0+e_1} c_{e_2+e_3} + c_{e_0+e_2} c_{e_1+e_3} +
c_{e_0+e_3} c_{e_1+e_2}` (degree 2, weight `2ω₄`), already a nonzero cocycle on `B₁⁻` and on `so₉`. -/
theorem typeB4_spin_explicit (K : Type) [Field K] [CharP K 2] :
    (minPartSet (typeB 4) (spinWeightB 4 (by omega))).card = 3 ∧
    (cascadeSupport (typeB 4) (spinWeightB 4 (by omega))).card = 2 ∧
    pfaffian (pfaffianMatrixB K 4) =
      negVar (typeB 4) K (edgeRootB 4 0 1 (by decide)) *
        negVar (typeB 4) K (edgeRootB 4 2 3 (by decide)) +
      negVar (typeB 4) K (edgeRootB 4 0 2 (by decide)) *
        negVar (typeB 4) K (edgeRootB 4 1 3 (by decide)) +
      negVar (typeB 4) K (edgeRootB 4 0 3 (by decide)) *
        negVar (typeB 4) K (edgeRootB 4 1 2 (by decide)) ∧
    chevDer (typeB 4) K (pfaffian (pfaffianMatrixB K 4)) = 0 ∧
    borelDer (typeB 4) K (pfaffian (pfaffianMatrixBBorel K 4)) = 0 ∧
    cascadeEval (typeB 4) K (pfaffian (pfaffianMatrixB K 4)) = 1 := by
  obtain ⟨hc1, hc2⟩ := typeB_pfaffian_cocycle K 4 (by omega)
  refine ⟨by simpa [halfB, doubleFactorial] using typeB_spin_partSet_card 4 (by omega),
    by simpa [halfB] using typeB_spin_cascadeSupport_card 4 (by omega), ?_, hc1, hc2,
    typeB_pfaffian_cascadeEval K 4 (by omega)⟩
  rw [pfaffian_four]
  simp only [pfaffianMatrixB, dite_eq_left (show (0 : Fin 4) ≠ 1 by decide),
    dite_eq_left (show (2 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (0 : Fin 4) ≠ 2 by decide),
    dite_eq_left (show (1 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (0 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (1 : Fin 4) ≠ 2 by decide)]

end
end CharTwo.Spin
