import CharTwo.DegreeTableBridge

/-!
# Type `D_n` degree table (`n ≥ 3`)

For every `n ≥ 3`:
* Simple roots in `ℤ^n`: `α_i = e_i - e_{i+1}` (`i < n - 1`), `α_{n-1} = e_{n-2} + e_{n-1}`.
* Positive roots: `e_a - e_b` and `e_a + e_b` (`0 ≤ a < b < n`), total `N = n(n - 1)`.
* Kostant cascade: `{e_{2j} ± e_{2j+1} | 0 ≤ j < n / 2}`.
* Fundamental degrees:
  - Nonspin nodes (`i < n - 2`): `d(ω_i) = 2 * (i / 2 + 1)` (1-indexed: `2 ⌈i/2⌉`).
  - Spin nodes (`i = n - 2, n - 1`): `d(ω_{n-2}) = d(ω_{n-1}) = n / 2` (1-indexed: `⌊n/2⌋`).
* Opposition: fixes all nonspin nodes, fixes the spin pair when `n` is even, and swaps
  the spin pair `(n - 2, n - 1)` when `n` is odd.
-/
namespace CharTwo.DegreeTable
open CharTwo
noncomputable section
set_option autoImplicit false

/-- Simple-root embedding of `D_n` (`n ≥ 3`) into `ℤ^n`. -/
def embedD (n : ℕ) (i k : Fin n) : ℤ :=
  if i.val + 1 < n then
    (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
  else
    (if k.val = n - 2 then 1 else 0) + (if k.val = n - 1 then 1 else 0)

/-- Cartan matrix of `D_n` (simply laced, symmetric). -/
def cartanD (n : ℕ) (i j : Fin n) : ℤ :=
  ∑ k : Fin n, embedD n i k * embedD n j k

/-- Ambient root vector in `ℤ^n`. -/
def vecD (n : ℕ) (x : Fin n → ℤ) (k : Fin n) : ℤ :=
  ∑ i : Fin n, x i * embedD n i k

private def swapNatD (i u : ℕ) : ℕ :=
  if u = i then i + 1 else if u = i + 1 then i else u

private theorem swapNatD_invol (i u : ℕ) : swapNatD i (swapNatD i u) = u := by
  unfold swapNatD; split_ifs <;> omega

private theorem swapNatD_eq_iff (i u v : ℕ) : swapNatD i u = v ↔ u = swapNatD i v := by
  constructor
  · intro h; rw [← h, swapNatD_invol]
  · intro h; rw [h, swapNatD_invol]

private theorem swapNatD_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) (k : Fin n) :
    swapNatD i.val k.val < n := by
  unfold swapNatD; split_ifs <;> omega

theorem cartanD_diag {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cartanD n i i = 2 := by
  unfold cartanD embedD
  have hkr : ∀ a b : ℕ, a < n → b < n →
      ∑ k : Fin n, ((if k.val = a then (1 : ℤ) else 0) * (if k.val = b then (1 : ℤ) else 0)) =
        if a = b then 1 else 0 := by
    intro a b ha hb
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · by_cases h : a = b <;> simp [h]
    · intro k _ hk; simp [show k.val ≠ a from fun h => hk (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  by_cases hi : i.val + 1 < n
  · simp only [hi, ↓reduceIte]
    have hexp : ∀ k : Fin n,
        ((if k.val = i.val then (1 : ℤ) else 0) - (if k.val = i.val + 1 then 1 else 0)) *
        ((if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)) =
        (if k.val = i.val then 1 else 0) * (if k.val = i.val then 1 else 0) -
        (if k.val = i.val then 1 else 0) * (if k.val = i.val + 1 then 1 else 0) -
        (if k.val = i.val + 1 then 1 else 0) * (if k.val = i.val then 1 else 0) +
        (if k.val = i.val + 1 then 1 else 0) * (if k.val = i.val + 1 then 1 else 0) := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hkr i.val i.val i.isLt i.isLt, hkr i.val (i.val + 1) i.isLt hi,
      hkr (i.val + 1) i.val hi i.isLt, hkr (i.val + 1) (i.val + 1) hi hi]
    split_ifs <;> omega
  · simp only [hi, ↓reduceIte]
    have hexp : ∀ k : Fin n,
        ((if k.val = n - 2 then (1 : ℤ) else 0) + (if k.val = n - 1 then 1 else 0)) *
        ((if k.val = n - 2 then 1 else 0) + (if k.val = n - 1 then 1 else 0)) =
        (if k.val = n - 2 then 1 else 0) * (if k.val = n - 2 then 1 else 0) +
        (if k.val = n - 2 then 1 else 0) * (if k.val = n - 1 then 1 else 0) +
        (if k.val = n - 1 then 1 else 0) * (if k.val = n - 2 then 1 else 0) +
        (if k.val = n - 1 then 1 else 0) * (if k.val = n - 1 then 1 else 0) := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [hkr (n - 2) (n - 2) (by omega) (by omega), hkr (n - 2) (n - 1) (by omega) (by omega),
      hkr (n - 1) (n - 2) (by omega) (by omega), hkr (n - 1) (n - 1) (by omega) (by omega)]
    split_ifs <;> omega

theorem vecD_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (vecD n) := by
  have hzero : ∀ x : Fin n → ℤ, (∀ k : Fin n, vecD n x k = 0) → x = 0 := by
    intro x hx
    have hlt : ∀ m : ℕ, (hm : m < n - 2) → x ⟨m, by omega⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 := hx ⟨0, by omega⟩
        unfold vecD embedD at h0
        rw [Finset.sum_eq_single ⟨0, by omega⟩] at h0
        · dsimp only at h0
          rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (by omega)] at h0; omega
        · intro i _ hi
          have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          have hlt := i.isLt
          dsimp only
          by_cases h1 : i.val + 1 < n
          · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero]
          · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ m ih =>
        intro hm
        have h0 := hx ⟨m + 1, by omega⟩
        unfold vecD embedD at h0
        have hprev := ih (by omega)
        rw [Finset.sum_eq_single ⟨m + 1, by omega⟩] at h0
        · dsimp only at h0
          rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (by omega)] at h0; omega
        · intro i _ hi
          by_cases him : i.val = m
          · have hieq : i = ⟨m, by omega⟩ := Fin.ext him
            rw [hieq, hprev, zero_mul]
          · have hi2 : i.val ≠ m + 1 := fun h => hi (Fin.ext h)
            have hlt := i.isLt
            dsimp only
            by_cases h1 : i.val + 1 < n
            · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero]
            · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum1 : x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ = 0 := by
      have h0 := hx ⟨n - 2, by omega⟩
      unfold vecD embedD at h0
      have hpair : ∑ i : Fin n, x i *
          (if i.val + 1 < n then
            (if n - 2 = i.val then (1 : ℤ) else 0) - (if n - 2 = i.val + 1 then 1 else 0)
          else (if n - 2 = n - 2 then 1 else 0) + (if n - 2 = n - 1 then 1 else 0)) =
          x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ := by
        have hsub : ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          simp [show n - 2 + 1 < n by omega, show ¬(n - 1 + 1 < n) by omega,
            show n - 2 ≠ n - 1 by omega]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have hi1 : i.val ≠ n - 2 := fun h => hi.1 (Fin.ext h)
          have hi2 : i.val ≠ n - 1 := fun h => hi.2 (Fin.ext h)
          have hlti : i.val < n - 2 := by have := i.isLt; omega
          have hxi : x i = 0 := by
            have := hlt i.val hlti
            rwa [show (⟨i.val, by omega⟩ : Fin n) = i from Fin.ext rfl] at this
          rw [hxi, zero_mul]
      rw [← hpair]; exact h0
    have hsum2 : -x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ = 0 := by
      have h0 := hx ⟨n - 1, by omega⟩
      unfold vecD embedD at h0
      have hpair : ∑ i : Fin n, x i *
          (if i.val + 1 < n then
            (if n - 1 = i.val then (1 : ℤ) else 0) - (if n - 1 = i.val + 1 then 1 else 0)
          else (if n - 1 = n - 2 then 1 else 0) + (if n - 1 = n - 1 then 1 else 0)) =
          -x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ := by
        have hsub : ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          simp [show n - 2 + 1 < n by omega, show n - 1 = n - 2 + 1 by omega]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have hi1 : i.val ≠ n - 2 := fun h => hi.1 (Fin.ext h)
          have hi2 : i.val ≠ n - 1 := fun h => hi.2 (Fin.ext h)
          have hlti : i.val < n - 2 := by have := i.isLt; omega
          have hxi : x i = 0 := by
            have := hlt i.val hlti
            rwa [show (⟨i.val, by omega⟩ : Fin n) = i from Fin.ext rfl] at this
          rw [hxi, zero_mul]
      rw [← hpair]; exact h0
    funext ⟨m, hm⟩
    by_cases h1 : m < n - 2
    · exact hlt m h1
    · by_cases h2 : m = n - 2
      · subst h2; change x ⟨n - 2, hm⟩ = 0; omega
      · have h3 : m = n - 1 := by omega
        subst h3; change x ⟨n - 1, hm⟩ = 0; omega
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero (x - y)
  intro k
  have hsub : vecD n (x - y) k = vecD n x k - vecD n y k := by
    simp only [vecD, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, hxy, sub_self]

theorem cartanPair_eq_dotD (n : ℕ) (x y : Fin n → ℤ) :
    cartanPair (cartanD n) x y = ∑ k : Fin n, vecD n x k * vecD n y k := by
  unfold cartanPair vecD
  calc
    ∑ i, ∑ j, x i * cartanD n i j * y j
      = ∑ i, ∑ j, ∑ k : Fin n, (x i * embedD n i k) * (y j * embedD n j k) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold cartanD
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, (∑ i, x i * embedD n i k) * (∑ j, y j * embedD n j k) := by
        trans (∑ i, ∑ k : Fin n, ∑ j, (x i * embedD n i k) * (y j * embedD n j k))
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

theorem vecD_unitVec (n : ℕ) (i k : Fin n) : vecD n (unitVec i) k = embedD n i k := by
  unfold vecD unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Positive roots of `D_n` in simple-root coordinates: `e_a - e_b` and `e_a + e_b` (`0 ≤ a < b < n`). -/
def rootMinusD (n a b : ℕ) : Fin n → ℤ :=
  fun k => if a ≤ k.val ∧ k.val < b then 1 else 0

def rootPlusD (n a b : ℕ) : Fin n → ℤ :=
  fun k =>
    if k.val < n - 2 then
      if k.val < a then 0 else if k.val < b then 1 else 2
    else if k.val = n - 2 then
      if b = n - 1 then 0 else 1
    else 1

theorem vecD_rootMinusD (n : ℕ) {a b : ℕ} (hab : a ≤ b) (hbn : b < n) (k : Fin n) :
    vecD n (rootMinusD n a b) k =
      (if k.val = a then 1 else 0) - (if k.val = b then 1 else 0) := by
  unfold vecD rootMinusD embedD
  have hterm : ∀ i : Fin n,
      (if a ≤ i.val ∧ i.val < b then (1 : ℤ) else 0) *
        (if i.val + 1 < n then
          (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
        else (if k.val = n - 2 then 1 else 0) + (if k.val = n - 1 then 1 else 0)) =
      (if a ≤ i.val ∧ i.val < b ∧ k.val = i.val then 1 else 0) -
      (if a ≤ i.val ∧ i.val < b ∧ k.val = i.val + 1 then 1 else 0) := by
    intro i; split_ifs <;> omega
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs1 : ∑ i : Fin n, (if a ≤ i.val ∧ i.val < b ∧ k.val = i.val then (1 : ℤ) else 0) =
      if a ≤ k.val ∧ k.val < b then 1 else 0 := by
    by_cases hk : a ≤ k.val ∧ k.val < b
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · rw [ite_eq_left ⟨hk.1, hk.2, rfl⟩]
      · intro i _ hi
        have : k.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        rw [ite_eq_right (fun h => this h.2.2)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; exact hk ⟨h3 ▸ h1, h3 ▸ h2⟩
  have hs2 : ∑ i : Fin n, (if a ≤ i.val ∧ i.val < b ∧ k.val = i.val + 1 then (1 : ℤ) else 0) =
      if a + 1 ≤ k.val ∧ k.val ≤ b then 1 else 0 := by
    by_cases hk : a + 1 ≤ k.val ∧ k.val ≤ b
    · rw [ite_eq_left hk, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · rw [ite_eq_left ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩]
      · intro i _ hi
        have : k.val ≠ i.val + 1 := fun h => hi (Fin.ext (by dsimp; omega))
        rw [ite_eq_right (fun h => this h.2.2)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; exact hk ⟨by omega, by omega⟩
  rw [hs1, hs2]; split_ifs <;> omega

theorem vecD_rootPlusD {n : ℕ} (hn : 3 ≤ n) {a b : ℕ} (hab : a < b) (hbn : b < n) (k : Fin n) :
    vecD n (rootPlusD n a b) k =
      (if k.val = a then 1 else 0) + (if k.val = b then 1 else 0) := by
  have hadd : ∀ x y : Fin n → ℤ, vecD n (x + y) k = vecD n x k + vecD n y k := by
    intro x y; simp only [vecD, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  by_cases hlast : b = n - 1
  · subst hlast
    have hdecomp : rootPlusD n a (n - 1) = rootMinusD n a (n - 2) + unitVec ⟨n - 1, by omega⟩ := by
      funext i; unfold rootPlusD rootMinusD unitVec; simp only [Pi.add_apply]
      have hi := i.isLt
      by_cases hi1 : i = ⟨n - 1, by omega⟩
      · have hiv : i.val = n - 1 := congrArg Fin.val hi1
        rw [ite_eq_left hi1, hiv]; split_ifs <;> omega
      · have hine : i.val ≠ n - 1 := fun h => hi1 (Fin.ext h)
        simp only [hi1, ↓reduceIte, add_zero]
        split_ifs <;> omega
    rw [hdecomp, hadd, vecD_rootMinusD n (by omega) (by omega) k, vecD_unitVec]
    unfold embedD
    simp only [show ¬(n - 1 + 1 < n) by omega, ↓reduceIte]
    split_ifs <;> omega
  · have hdecomp : rootPlusD n a b =
        rootMinusD n a b + rootMinusD n b (n - 2) + rootMinusD n b (n - 1) +
        unitVec ⟨n - 1, by omega⟩ := by
      funext i; unfold rootPlusD rootMinusD unitVec; simp only [Pi.add_apply]
      have hi := i.isLt
      by_cases hi1 : i = ⟨n - 1, by omega⟩
      · have hiv : i.val = n - 1 := congrArg Fin.val hi1
        rw [ite_eq_left hi1, hiv]; split_ifs <;> omega
      · have hine : i.val ≠ n - 1 := fun h => hi1 (Fin.ext h)
        simp only [hi1, ↓reduceIte, add_zero]
        split_ifs <;> omega
    rw [hdecomp, hadd, hadd, hadd,
      vecD_rootMinusD n hab.le hbn k,
      vecD_rootMinusD n (by omega) (by omega) k,
      vecD_rootMinusD n (by omega) (by omega) k,
      vecD_unitVec]
    unfold embedD
    simp only [show ¬(n - 1 + 1 < n) by omega, ↓reduceIte]
    split_ifs <;> omega

/-- Positive roots of `D_n`. -/
def posRootsD (n : ℕ) : Finset (Fin n → ℤ) :=
  (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val)).image
    (fun p => rootMinusD n p.1.val p.2.val)) ∪
  (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val)).image
    (fun p => rootPlusD n p.1.val p.2.val))

theorem mem_posRootsD (n : ℕ) (x : Fin n → ℤ) :
    x ∈ posRootsD n ↔
      (∃ a b : ℕ, a < b ∧ b < n ∧ x = rootMinusD n a b) ∨
      (∃ a b : ℕ, a < b ∧ b < n ∧ x = rootPlusD n a b) := by
  unfold posRootsD
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨a, b⟩, hab, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩)
    · exact Or.inl ⟨a.val, b.val, hab, b.isLt, rfl⟩
    · exact Or.inr ⟨a.val, b.val, hab, b.isLt, rfl⟩
  · rintro (⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩)
    · exact Or.inl ⟨(⟨a, by omega⟩, ⟨b, hbn⟩), hab, rfl⟩
    · exact Or.inr ⟨(⟨a, by omega⟩, ⟨b, hbn⟩), hab, rfl⟩

/-- Kostant cascade of `D_n`: `{e_{2j} ± e_{2j+1} | 0 ≤ j < n / 2}`. -/
def cascadeD (n : ℕ) : Finset (Fin n → ℤ) :=
  ((Finset.range (n / 2)).image (fun j => rootPlusD n (2 * j) (2 * j + 1))) ∪
  ((Finset.range (n / 2)).image (fun j => rootMinusD n (2 * j) (2 * j + 1)))

/-- Opposition permutation of `D_n`: trivial for even `n`, swaps spin nodes `(n - 2, n - 1)` for odd `n`. -/
def oppD (n : ℕ) (hn : 3 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    if n % 2 = 0 then i
    else if i.val = n - 2 then ⟨n - 1, by omega⟩
    else if i.val = n - 1 then ⟨n - 2, by omega⟩
    else i
  invFun i :=
    if n % 2 = 0 then i
    else if i.val = n - 2 then ⟨n - 1, by omega⟩
    else if i.val = n - 1 then ⟨n - 2, by omega⟩
    else i
  left_inv i := by
    dsimp only
    by_cases hev : n % 2 = 0
    · simp [hev]
    · simp only [hev, ↓reduceIte]
      by_cases h1 : i.val = n - 2
      · simp [h1, show n - 1 ≠ n - 2 by omega]; exact Fin.ext h1.symm
      · by_cases h2 : i.val = n - 1
        · simp [h2, show n - 1 ≠ n - 2 by omega]; exact Fin.ext h2.symm
        · simp [h1, h2]
  right_inv i := by
    dsimp only
    by_cases hev : n % 2 = 0
    · simp [hev]
    · simp only [hev, ↓reduceIte]
      by_cases h1 : i.val = n - 2
      · simp [h1, show n - 1 ≠ n - 2 by omega]; exact Fin.ext h1.symm
      · by_cases h2 : i.val = n - 1
        · simp [h2, show n - 1 ≠ n - 2 by omega]; exact Fin.ext h2.symm
        · simp [h1, h2]

private theorem unitVec_eq_D {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    unitVec i =
      if i.val + 1 < n then rootMinusD n i.val (i.val + 1)
      else rootPlusD n (n - 2) (n - 1) := by
  funext k
  by_cases hi : i.val + 1 < n
  · rw [ite_eq_left hi]
    unfold unitVec rootMinusD
    by_cases hki : k = i
    · subst hki; simp
    · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      rw [ite_eq_right hki, ite_eq_right (by omega)]
  · rw [ite_eq_right hi]
    unfold unitVec rootPlusD
    have hlt := i.isLt; have hkt := k.isLt
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      rw [ite_eq_right hki]
      by_cases hk1 : k.val < n - 2
      · rw [ite_eq_left hk1, ite_eq_left hk1]
      · rw [ite_eq_right hk1, ite_eq_left (by omega), ite_eq_left rfl]

private theorem cascadeD_valid {n : ℕ} (hn : 3 ≤ n) :
    Cascade (cartanD n) id (posRootsD n) (cascadeD n) := by
  let S (k : ℕ) : Finset (Fin n → ℤ) :=
    (posRootsD n).filter (fun x => ∀ j : Fin n, j.val < k → vecD n x j = 0)
  let K (j : ℕ) : Finset (Fin n → ℤ) :=
    (((Finset.range (n / 2)).filter (fun t => j ≤ t)).image
      (fun t => rootPlusD n (2 * t) (2 * t + 1))) ∪
    (((Finset.range (n / 2)).filter (fun t => j ≤ t)).image
      (fun t => rootMinusD n (2 * t) (2 * t + 1)))
  have hS0 : S 0 = posRootsD n := by ext x; simp [S]
  have hK0 : K 0 = cascadeD n := by ext x; simp [K, cascadeD]
  have hnn : ∀ x ∈ posRootsD n, ∀ i : Fin n, 0 ≤ x i := by
    intro x hx i
    rcases (mem_posRootsD n x).mp hx with ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, rfl⟩
    · unfold rootMinusD; split_ifs <;> omega
    · unfold rootPlusD; split_ifs <;> omega
  have aux : ∀ d : ℕ, ∀ j : ℕ, 2 * j + d = n → Cascade (cartanD n) id (S (2 * j)) (K j) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hj
      match d with
      | 0 =>
        have hSe : S (2 * j) = ∅ := by
          ext x; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hx, hz⟩
          have h0 : x = 0 := vecD_injective hn (funext fun k => (hz k (by omega)).trans (by simp [vecD]))
          rcases (mem_posRootsD n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩
          · have := congrFun h0 ⟨a, by omega⟩; simp [rootMinusD, hab] at this
          · have := congrFun h0 ⟨n - 1, by omega⟩; dsimp only [rootPlusD, Pi.zero_apply] at this; split_ifs at this <;> omega
        have hKe : K j = ∅ := by
          ext x; simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro (⟨t, ⟨ht1, ht2⟩, -⟩ | ⟨t, ⟨ht1, ht2⟩, -⟩) <;> omega
        rw [hSe, hKe]; exact .empty
      | 1 =>
        have hSe : S (2 * j) = ∅ := by
          ext x; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hx, hz⟩
          rcases (mem_posRootsD n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩
          · have := hz ⟨a, by omega⟩ (by dsimp only; omega)
            rw [vecD_rootMinusD n hab.le hbn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
          · have := hz ⟨a, by omega⟩ (by dsimp only; omega)
            rw [vecD_rootPlusD hn hab hbn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
        have hKe : K j = ∅ := by
          ext x; simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro (⟨t, ⟨ht1, ht2⟩, -⟩ | ⟨t, ⟨ht1, ht2⟩, -⟩) <;> omega
        rw [hSe, hKe]; exact .empty
      | d' + 2 =>
        have h2j : 2 * j + 1 < n := by omega
        let rp := rootPlusD n (2 * j) (2 * j + 1)
        let rm := rootMinusD n (2 * j) (2 * j + 1)
        have hrpP : rp ∈ posRootsD n :=
          (mem_posRootsD n rp).mpr (Or.inr ⟨2 * j, 2 * j + 1, by omega, h2j, rfl⟩)
        have hrmP : rm ∈ posRootsD n :=
          (mem_posRootsD n rm).mpr (Or.inl ⟨2 * j, 2 * j + 1, by omega, h2j, rfl⟩)
        have hrpS : rp ∈ S (2 * j) := Finset.mem_filter.mpr ⟨hrpP, fun m hm => by
          rw [vecD_rootPlusD hn (by omega) h2j m]; split_ifs <;> omega⟩
        have hhigh_p : Highest (S (2 * j)) rp := by
          apply highest_of_coord_max (fun x hx => hnn x (Finset.mem_filter.mp hx).1) hrpS
          intro b hb hle
          obtain ⟨hbP, hbz⟩ := Finset.mem_filter.mp hb
          rcases (mem_posRootsD n b).mp hbP with ⟨a, c, hac, hcn, rfl⟩ | ⟨a, c, hac, hcn, rfl⟩
          · exfalso
            have hlast := hle ⟨n - 1, by omega⟩
            unfold rp rootPlusD rootMinusD at hlast; dsimp only at hlast; split_ifs at hlast <;> omega
          · have ha_ge : 2 * j ≤ a := by
              by_contra hlt
              have := hbz ⟨a, by omega⟩ (by dsimp only; omega)
              rw [vecD_rootPlusD hn hac hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
            by_cases hlast2 : 2 * j + 1 = n - 1
            · have ha_eq : a = n - 2 := by omega
              have hc_eq : c = n - 1 := by omega
              rw [ha_eq, hc_eq]; unfold rp
              congr 1 <;> omega
            · have ha_le : a ≤ 2 * j := by
                by_contra hlt
                have := hle ⟨2 * j, by omega⟩
                unfold rp rootPlusD at this; dsimp only at this; split_ifs at this <;> omega
              have ha_eq : a = 2 * j := by omega
              have hc_eq : c = 2 * j + 1 := by
                by_contra hne
                by_cases h2j2 : 2 * j + 1 < n - 2
                · have := hle ⟨2 * j + 1, h2j⟩
                  unfold rp rootPlusD at this; dsimp only at this; split_ifs at this <;> omega
                · have hcn1 : c = n - 1 := by omega
                  have := hle ⟨n - 2, by omega⟩
                  unfold rp rootPlusD at this; dsimp only at this; split_ifs at this <;> omega
              subst ha_eq hc_eq; rfl
        have hpair_rp : ∀ x : Fin n → ℤ,
            cartanPair (cartanD n) x rp =
              vecD n x ⟨2 * j, by omega⟩ + vecD n x ⟨2 * j + 1, h2j⟩ := by
          intro x
          rw [cartanPair_eq_dotD]
          have hv : ∀ m : Fin n, vecD n rp m =
              (if m.val = 2 * j then (1 : ℤ) else 0) + (if m.val = 2 * j + 1 then 1 else 0) :=
            fun m => vecD_rootPlusD hn (by omega) h2j m
          simp_rw [hv, mul_add, Finset.sum_add_distrib]
          have hs : ∀ p : Fin n, ∑ m : Fin n, vecD n x m * (if m.val = p.val then (1 : ℤ) else 0) = vecD n x p := by
            intro p; rw [Finset.sum_eq_single p]; · simp
            · intro m _ hm; simp [show m.val ≠ p.val from fun hv => hm (Fin.ext hv)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs ⟨2 * j, by omega⟩, hs ⟨2 * j + 1, h2j⟩]
        have hfilt1 : (S (2 * j)).filter (fun b => cartanPair (cartanD n) b rp = 0) =
            insert rm (S (2 * j + 2)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, S, hpair_rp]
          constructor
          · rintro ⟨⟨hxP, hxz⟩, hsum0⟩
            rcases (mem_posRootsD n x).mp hxP with ⟨a, c, hac, hcn, rfl⟩ | ⟨a, c, hac, hcn, rfl⟩
            · have ha_ge : 2 * j ≤ a := by
                by_contra hlt
                have := hxz ⟨a, by omega⟩ (by dsimp only; omega)
                rw [vecD_rootMinusD n hac.le hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
              rw [vecD_rootMinusD n hac.le hcn ⟨2 * j, by omega⟩,
                vecD_rootMinusD n hac.le hcn ⟨2 * j + 1, h2j⟩] at hsum0
              dsimp only at hsum0
              by_cases ha : a = 2 * j
              · left
                have hc : c = 2 * j + 1 := by split_ifs at hsum0 <;> omega
                subst ha hc; rfl
              · right
                have ha2 : 2 * j + 2 ≤ a := by split_ifs at hsum0 <;> omega
                refine ⟨hxP, fun m hm => ?_⟩
                rw [vecD_rootMinusD n hac.le hcn m]; split_ifs <;> omega
            · right
              have ha_ge : 2 * j ≤ a := by
                by_contra hlt
                have := hxz ⟨a, by omega⟩ (by dsimp only; omega)
                rw [vecD_rootPlusD hn hac hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
              rw [vecD_rootPlusD hn hac hcn ⟨2 * j, by omega⟩,
                vecD_rootPlusD hn hac hcn ⟨2 * j + 1, h2j⟩] at hsum0
              dsimp only at hsum0
              have ha2 : 2 * j + 2 ≤ a := by split_ifs at hsum0 <;> omega
              refine ⟨hxP, fun m hm => ?_⟩
              rw [vecD_rootPlusD hn hac hcn m]; split_ifs <;> omega
          · rintro (rfl | ⟨hxP, hxz⟩)
            · refine ⟨⟨hrmP, fun m hm => ?_⟩, ?_⟩
              · rw [vecD_rootMinusD n (by omega) h2j m]; split_ifs <;> omega
              · rw [vecD_rootMinusD n (by omega) h2j ⟨2 * j, by omega⟩,
                  vecD_rootMinusD n (by omega) h2j ⟨2 * j + 1, h2j⟩]; dsimp only; split_ifs <;> omega
            · exact ⟨⟨hxP, fun m hm => hxz m (by omega)⟩,
                by rw [hxz ⟨2 * j, by omega⟩ (by dsimp only; omega), hxz ⟨2 * j + 1, h2j⟩ (by dsimp only; omega), add_zero]⟩
        have hhigh_m : Highest (insert rm (S (2 * j + 2))) rm := by
          apply highest_of_coord_max
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · exact hnn rm hrmP
            · exact hnn x (Finset.mem_filter.mp hxS).1
          · exact Finset.mem_insert_self _ _
          · intro b hb hle
            rcases Finset.mem_insert.mp hb with rfl | hbS
            · rfl
            · exfalso
              obtain ⟨hbP, hbz⟩ := Finset.mem_filter.mp hbS
              have hbk := hle ⟨2 * j, by omega⟩
              have hrmk : rm ⟨2 * j, by omega⟩ = 1 := by unfold rm rootMinusD; simp
              rw [hrmk] at hbk
              rcases (mem_posRootsD n b).mp hbP with ⟨a, c, hac, hcn, rfl⟩ | ⟨a, c, hac, hcn, rfl⟩
              · have ha2 : 2 * j + 2 ≤ a := by
                  by_contra hlt
                  have := hbz ⟨a, by omega⟩ (by dsimp only; omega)
                  rw [vecD_rootMinusD n hac.le hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
                unfold rootMinusD at hbk; dsimp only at hbk; split_ifs at hbk <;> omega
              · have ha2 : 2 * j + 2 ≤ a := by
                  by_contra hlt
                  have := hbz ⟨a, by omega⟩ (by dsimp only; omega)
                  rw [vecD_rootPlusD hn hac hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
                unfold rootPlusD at hbk; dsimp only at hbk; split_ifs at hbk <;> omega
        have hpair_rm : ∀ x : Fin n → ℤ,
            cartanPair (cartanD n) x rm =
              vecD n x ⟨2 * j, by omega⟩ - vecD n x ⟨2 * j + 1, h2j⟩ := by
          intro x
          rw [cartanPair_eq_dotD]
          have hv : ∀ m : Fin n, vecD n rm m =
              (if m.val = 2 * j then (1 : ℤ) else 0) - (if m.val = 2 * j + 1 then 1 else 0) :=
            fun m => vecD_rootMinusD n (by omega) h2j m
          simp_rw [hv, mul_sub, Finset.sum_sub_distrib]
          have hs : ∀ p : Fin n, ∑ m : Fin n, vecD n x m * (if m.val = p.val then (1 : ℤ) else 0) = vecD n x p := by
            intro p; rw [Finset.sum_eq_single p]; · simp
            · intro m _ hm; simp [show m.val ≠ p.val from fun hv => hm (Fin.ext hv)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs ⟨2 * j, by omega⟩, hs ⟨2 * j + 1, h2j⟩]
        have hfilt2 : (insert rm (S (2 * j + 2))).filter
            (fun b => cartanPair (cartanD n) b rm = 0) = S (2 * j + 2) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, hpair_rm]
          constructor
          · rintro ⟨rfl | hxS, hp⟩
            · exfalso
              rw [vecD_rootMinusD n (by omega) h2j ⟨2 * j, by omega⟩,
                vecD_rootMinusD n (by omega) h2j ⟨2 * j + 1, h2j⟩] at hp
              dsimp only at hp; split_ifs at hp <;> omega
            · exact hxS
          · intro hxS
            have hxz := (Finset.mem_filter.mp hxS).2
            exact ⟨Or.inr hxS, by
              rw [hxz ⟨2 * j, by omega⟩ (by dsimp only; omega), hxz ⟨2 * j + 1, h2j⟩ (by dsimp only; omega), sub_self]⟩
        have hKins : K j = insert rp (insert rm (K (j + 1))) := by
          ext x
          simp only [K, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_range]
          constructor
          · rintro (⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩)
            · by_cases htj : t = j
              · left; subst htj; rfl
              · right; right; exact Or.inl ⟨t, ⟨ht1, by omega⟩, rfl⟩
            · by_cases htj : t = j
              · right; left; subst htj; rfl
              · right; right; exact Or.inr ⟨t, ⟨ht1, by omega⟩, rfl⟩
          · rintro (rfl | rfl | (⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩))
            · exact Or.inl ⟨j, ⟨by omega, le_rfl⟩, rfl⟩
            · exact Or.inr ⟨j, ⟨by omega, le_rfl⟩, rfl⟩
            · exact Or.inl ⟨t, ⟨ht1, by omega⟩, rfl⟩
            · exact Or.inr ⟨t, ⟨ht1, by omega⟩, rfl⟩
        rw [hKins]
        refine Cascade.step hhigh_p ?_
        change Cascade (cartanD n) id ((S (2 * j)).filter (fun b => cartanPair (cartanD n) b rp = 0)) _
        rw [hfilt1]
        refine Cascade.step hhigh_m ?_
        change Cascade (cartanD n) id ((insert rm (S (2 * j + 2))).filter
          (fun b => cartanPair (cartanD n) b rm = 0)) _
        rw [hfilt2]
        have hrec := ih d' (by omega) (j + 1) (by omega)
        rwa [show 2 * (j + 1) = 2 * j + 2 by omega] at hrec
  rw [← hS0, ← hK0]
  exact aux n 0 (by omega)

/-- The `D_n` Cartan root system (`n ≥ 3`). -/
def typeD (n : ℕ) (hn : 3 ≤ n) : CartanSystem n where
  C := cartanD n
  diag := cartanD_diag hn
  sym _ := 1
  sym_pos _ := by omega
  sym_eq i j := by
    simp only [mul_one, cartanD]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  pos_def := by
    refine posDef_of_embed (embedD n) 1 (by omega) ?_ ?_
    · intro i j; simp [cartanD]
    · intro x hx
      exact vecD_injective hn (funext fun k => (hx k).trans (by simp [vecD]))
  posRoots := posRootsD n
  coroot := id
  simple_mem i := by
    rw [unitVec_eq_D hn i, mem_posRootsD]
    split_ifs with h
    · exact Or.inl ⟨i.val, i.val + 1, by omega, h, rfl⟩
    · exact Or.inr ⟨n - 2, n - 1, by omega, by omega, rfl⟩
  simple_coroot _ := rfl
  pos_nonneg x hx i := by
    rcases (mem_posRootsD n x).mp hx with ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, rfl⟩
    · unfold rootMinusD; split_ifs <;> omega
    · unfold rootPlusD; split_ifs <;> omega
  pos_nonzero x hx := by
    rcases (mem_posRootsD n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, -, -, rfl⟩
    · intro h; have := congrFun h ⟨a, by omega⟩; simp [rootMinusD, hab] at this
    · intro h; have := congrFun h ⟨n - 1, by omega⟩; dsimp only [rootPlusD, Pi.zero_apply] at this; split_ifs at this <;> omega
  simple_refl_closed i x hx hne := by
    have hvec : ∀ k : Fin n, vecD n (simpleRefl (cartanD n) i x) k =
        vecD n x k - (∑ m : Fin n, vecD n x m * embedD n i m) * embedD n i k := by
      intro k
      unfold simpleRefl
      rw [cartanPair_eq_dotD]
      simp_rw [vecD_unitVec]
      unfold vecD
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      rw [show (∑ j : Fin n, unitVec i j * embedD n j k) = embedD n i k from vecD_unitVec n i k]
    have hdot_le : ∀ (u : Fin n → ℤ),
        ∑ m : Fin n, u m * embedD n i m =
        if h : i.val + 1 < n then u i - u ⟨i.val + 1, h⟩
        else u ⟨n - 2, by omega⟩ + u ⟨n - 1, by omega⟩ := by
      intro u
      unfold embedD
      have hs : ∀ p : Fin n, ∑ m : Fin n, u m * (if m.val = p.val then (1 : ℤ) else 0) = u p := by
        intro p
        rw [Finset.sum_eq_single p]
        · simp
        · intro m _ hm; simp [show m.val ≠ p.val from fun hv => hm (Fin.ext hv)]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      by_cases hi : i.val + 1 < n
      · rw [dite_eq_left hi]
        simp_rw [ite_eq_left hi, mul_sub, Finset.sum_sub_distrib]
        rw [hs i, hs ⟨i.val + 1, hi⟩]
      · rw [dite_eq_right hi]
        simp_rw [ite_eq_right hi, mul_add, Finset.sum_add_distrib]
        rw [hs ⟨n - 2, by omega⟩, hs ⟨n - 1, by omega⟩]
    have hact_lt : ∀ (hi : i.val + 1 < n) (k : Fin n),
        vecD n (simpleRefl (cartanD n) i x) k =
          vecD n x ⟨swapNatD i.val k.val, swapNatD_lt hi k⟩ := by
      intro hi k
      rw [hvec k, hdot_le, dite_eq_left hi]
      unfold embedD
      rw [ite_eq_left hi]
      by_cases hk1 : k.val = i.val
      · have hk2 : k.val ≠ i.val + 1 := by omega
        have hkeq : k = i := Fin.ext hk1
        have hsw : (⟨swapNatD i.val k.val, swapNatD_lt hi k⟩ : Fin n) =
            ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp only; unfold swapNatD; rw [ite_eq_left hk1])
        rw [ite_eq_left hk1, ite_eq_right hk2, hsw, hkeq]; ring
      · by_cases hk2 : k.val = i.val + 1
        · have hkeq : k = ⟨i.val + 1, hi⟩ := Fin.ext hk2
          have hsw : (⟨swapNatD i.val k.val, swapNatD_lt hi k⟩ : Fin n) = i :=
            Fin.ext (by dsimp only; unfold swapNatD; rw [ite_eq_right hk1, ite_eq_left hk2])
          rw [ite_eq_right hk1, ite_eq_left hk2, hsw, hkeq]; ring
        · have hsw : (⟨swapNatD i.val k.val, swapNatD_lt hi k⟩ : Fin n) = k :=
            Fin.ext (by dsimp only; unfold swapNatD; rw [ite_eq_right hk1, ite_eq_right hk2])
          rw [ite_eq_right hk1, ite_eq_right hk2, hsw]; ring
    have hact_last : ¬(i.val + 1 < n) → ∀ k : Fin n,
        vecD n (simpleRefl (cartanD n) i x) k =
          if k.val = n - 2 then -vecD n x ⟨n - 1, by omega⟩
          else if k.val = n - 1 then -vecD n x ⟨n - 2, by omega⟩
          else vecD n x k := by
      intro hi k
      rw [hvec k, hdot_le, dite_eq_right hi]
      unfold embedD
      rw [ite_eq_right hi]
      by_cases hk1 : k.val = n - 2
      · have hk2 : k.val ≠ n - 1 := by omega
        rw [ite_eq_left hk1, ite_eq_right hk2, ite_eq_left hk1, show k = ⟨n - 2, by omega⟩ from Fin.ext hk1]; ring
      · by_cases hk2 : k.val = n - 1
        · rw [ite_eq_right hk1, ite_eq_left hk2, ite_eq_right hk1, ite_eq_left hk2,
            show k = ⟨n - 1, by omega⟩ from Fin.ext hk2]; ring
        · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk1, ite_eq_right hk2]; ring
    rw [mem_posRootsD]
    rcases (mem_posRootsD n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩
    · by_cases hi : i.val + 1 < n
      · have hnotboth : ¬(a = i.val ∧ b = i.val + 1) := by
          rintro ⟨rfl, rfl⟩
          exact hne (by rw [unitVec_eq_D hn i, ite_eq_left hi])
        have hlt : swapNatD i.val a < swapNatD i.val b := by unfold swapNatD; split_ifs <;> omega
        have hbn' : swapNatD i.val b < n := by unfold swapNatD; split_ifs <;> omega
        refine Or.inl ⟨swapNatD i.val a, swapNatD i.val b, hlt, hbn', vecD_injective hn (funext fun k => ?_)⟩
        rw [hact_lt hi k, vecD_rootMinusD n hab.le hbn, vecD_rootMinusD n hlt.le hbn' k]
        dsimp only; simp only [← swapNatD_eq_iff]
      · by_cases ha : a = n - 2
        · have hb : b = n - 1 := by omega
          subst ha hb
          refine Or.inl ⟨n - 2, n - 1, by omega, by omega, vecD_injective hn (funext fun k => ?_)⟩
          rw [hact_last hi k]
          simp_rw [vecD_rootMinusD n hab.le hbn]
          split_ifs <;> omega
        · by_cases hb1 : b = n - 2
          · refine Or.inr ⟨a, n - 1, by omega, by omega, vecD_injective hn (funext fun k => ?_)⟩
            rw [hact_last hi k, vecD_rootPlusD hn (by omega) (by omega) k]
            simp_rw [vecD_rootMinusD n hab.le hbn]
            split_ifs <;> omega
          · by_cases hb2 : b = n - 1
            · refine Or.inr ⟨a, n - 2, by omega, by omega, vecD_injective hn (funext fun k => ?_)⟩
              rw [hact_last hi k, vecD_rootPlusD hn (by omega) (by omega) k]
              simp_rw [vecD_rootMinusD n hab.le hbn]
              split_ifs <;> omega
            · refine Or.inl ⟨a, b, hab, hbn, vecD_injective hn (funext fun k => ?_)⟩
              rw [hact_last hi k]
              simp_rw [vecD_rootMinusD n hab.le hbn]
              split_ifs <;> omega
    · by_cases hi : i.val + 1 < n
      · by_cases hlt : swapNatD i.val a < swapNatD i.val b
        · have hbn' : swapNatD i.val b < n := by unfold swapNatD; split_ifs <;> omega
          refine Or.inr ⟨swapNatD i.val a, swapNatD i.val b, hlt, hbn',
            vecD_injective hn (funext fun k => ?_)⟩
          rw [hact_lt hi k, vecD_rootPlusD hn hab hbn, vecD_rootPlusD hn hlt hbn' k]
          dsimp only; simp only [← swapNatD_eq_iff]
        · have hlt' : swapNatD i.val b < swapNatD i.val a := by unfold swapNatD at hlt ⊢; split_ifs at hlt ⊢ <;> omega
          have han' : swapNatD i.val a < n := by unfold swapNatD; split_ifs <;> omega
          refine Or.inr ⟨swapNatD i.val b, swapNatD i.val a, hlt', han',
            vecD_injective hn (funext fun k => ?_)⟩
          rw [hact_lt hi k, vecD_rootPlusD hn hab hbn, vecD_rootPlusD hn hlt' han' k]
          dsimp only; simp only [← swapNatD_eq_iff]; ring
      · have hnotboth : ¬(a = n - 2 ∧ b = n - 1) := by
          rintro ⟨rfl, rfl⟩
          exact hne (by rw [unitVec_eq_D hn i, ite_eq_right hi])
        by_cases hb1 : b = n - 2
        · refine Or.inl ⟨a, n - 1, by omega, by omega, vecD_injective hn (funext fun k => ?_)⟩
          rw [hact_last hi k, vecD_rootMinusD n (by omega) (by omega) k]
          simp_rw [vecD_rootPlusD hn hab hbn]
          split_ifs <;> omega
        · by_cases hb2 : b = n - 1
          · refine Or.inl ⟨a, n - 2, by omega, by omega, vecD_injective hn (funext fun k => ?_)⟩
            rw [hact_last hi k, vecD_rootMinusD n (by omega) (by omega) k]
            simp_rw [vecD_rootPlusD hn hab hbn]
            split_ifs <;> omega
          · refine Or.inr ⟨a, b, hab, hbn, vecD_injective hn (funext fun k => ?_)⟩
            rw [hact_last hi k]
            simp_rw [vecD_rootPlusD hn hab hbn]
            split_ifs <;> omega
  coroot_simple_refl i x _ _ := by
    show simpleRefl (cartanD n) i x = simpleCorootRefl (cartanD n) i x
    unfold simpleRefl simpleCorootRefl
    have hsym : cartanPair (cartanD n) x (unitVec i) = cartanPair (cartanD n) (unitVec i) x := by
      rw [cartanPair_eq_dotD, cartanPair_eq_dotD]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsym]
  cascade := cascadeD n
  cascade_valid := cascadeD_valid hn
  opp := oppD n hn
  opp_involutive i := (oppD n hn).left_inv i
  w₀_simple i := by
    apply vecD_injective hn
    funext k
    have hvec_sub : ∀ x y : Fin n → ℤ, vecD n (x - y) k = vecD n x k - vecD n y k := by
      intro x y; simp only [vecD, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hvec_neg : ∀ x : Fin n → ℤ, vecD n (-x) k = -vecD n x k := by
      intro x; simp only [vecD, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hvec_sum : ∀ (S : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Fin n → ℤ),
        vecD n (∑ b ∈ S, f b) k = ∑ b ∈ S, vecD n (f b) k := by
      intro S f; unfold vecD
      simp only [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hvec_smul : ∀ (c : ℤ) (x : Fin n → ℤ), vecD n (c • x) k = c * vecD n x k := by
      intro c x; simp only [vecD, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hdisj : Disjoint
        ((Finset.range (n / 2)).image (fun j => rootPlusD n (2 * j) (2 * j + 1)))
        ((Finset.range (n / 2)).image (fun j => rootMinusD n (2 * j) (2 * j + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨j₁, hj₁, rfl⟩ := hx1
      obtain ⟨j₂, hj₂, hEq⟩ := hx2
      have := congrFun hEq ⟨n - 1, by omega⟩
      unfold rootPlusD rootMinusD at this; dsimp only at this; split_ifs at this <;> omega
    have hinjP : Set.InjOn (fun j => rootPlusD n (2 * j) (2 * j + 1)) (Finset.range (n / 2) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hv := congrFun (congrArg (vecD n) h) ⟨2 * j₁, by omega⟩
      rw [vecD_rootPlusD hn (by omega) (by omega), vecD_rootPlusD hn (by omega) (by omega)] at hv
      dsimp only at hv; split_ifs at hv <;> omega
    have hinjM : Set.InjOn (fun j => rootMinusD n (2 * j) (2 * j + 1)) (Finset.range (n / 2) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hv := congrFun (congrArg (vecD n) h) ⟨2 * j₁, by omega⟩
      rw [vecD_rootMinusD n (by omega) (by omega), vecD_rootMinusD n (by omega) (by omega)] at hv
      dsimp only at hv; split_ifs at hv <;> omega
    rw [reflectSum, hvec_sub, hvec_sum, hvec_neg, vecD_unitVec, vecD_unitVec]
    unfold cascadeD
    rw [Finset.sum_union hdisj, Finset.sum_image hinjP, Finset.sum_image hinjM]
    simp_rw [id_eq, hvec_smul]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range (n / 2),
        cartanPair (cartanD n) (unitVec i) (rootPlusD n (2 * j) (2 * j + 1)) *
          vecD n (rootPlusD n (2 * j) (2 * j + 1)) k +
        cartanPair (cartanD n) (unitVec i) (rootMinusD n (2 * j) (2 * j + 1)) *
          vecD n (rootMinusD n (2 * j) (2 * j + 1)) k =
        if k.val = 2 * j ∨ k.val = 2 * j + 1 then 2 * embedD n i k else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have h2j : 2 * j + 1 < n := by omega
      have hs : ∀ p : Fin n, ∑ m : Fin n, embedD n i m * (if m.val = p.val then (1 : ℤ) else 0) = embedD n i p := by
        intro p; rw [Finset.sum_eq_single p]; · simp
        · intro m _ hm; simp [show m.val ≠ p.val from fun hv => hm (Fin.ext hv)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hpp : cartanPair (cartanD n) (unitVec i) (rootPlusD n (2 * j) (2 * j + 1)) =
          embedD n i ⟨2 * j, by omega⟩ + embedD n i ⟨2 * j + 1, h2j⟩ := by
        rw [cartanPair_eq_dotD]
        have hv : ∀ m : Fin n, vecD n (rootPlusD n (2 * j) (2 * j + 1)) m =
            (if m.val = 2 * j then (1 : ℤ) else 0) + (if m.val = 2 * j + 1 then 1 else 0) :=
          fun m => vecD_rootPlusD hn (by omega) h2j m
        simp_rw [vecD_unitVec, hv, mul_add, Finset.sum_add_distrib]
        rw [hs ⟨2 * j, by omega⟩, hs ⟨2 * j + 1, h2j⟩]
      have hpm : cartanPair (cartanD n) (unitVec i) (rootMinusD n (2 * j) (2 * j + 1)) =
          embedD n i ⟨2 * j, by omega⟩ - embedD n i ⟨2 * j + 1, h2j⟩ := by
        rw [cartanPair_eq_dotD]
        have hv : ∀ m : Fin n, vecD n (rootMinusD n (2 * j) (2 * j + 1)) m =
            (if m.val = 2 * j then (1 : ℤ) else 0) - (if m.val = 2 * j + 1 then 1 else 0) :=
          fun m => vecD_rootMinusD n (by omega) h2j m
        simp_rw [vecD_unitVec, hv, mul_sub, Finset.sum_sub_distrib]
        rw [hs ⟨2 * j, by omega⟩, hs ⟨2 * j + 1, h2j⟩]
      rw [hpp, hpm, vecD_rootPlusD hn (by omega) h2j k, vecD_rootMinusD n (by omega) h2j k]
      by_cases hk1 : k.val = 2 * j
      · have hk2 : k.val ≠ 2 * j + 1 := by omega
        have hkeq : k = ⟨2 * j, by omega⟩ := Fin.ext hk1
        rw [ite_eq_left hk1, ite_eq_right hk2, ite_eq_left (Or.inl hk1), hkeq]; ring
      · by_cases hk2 : k.val = 2 * j + 1
        · have hkeq : k = ⟨2 * j + 1, h2j⟩ := Fin.ext hk2
          rw [ite_eq_right hk1, ite_eq_left hk2, ite_eq_left (Or.inr hk2), hkeq]; ring
        · have hne : ¬(k.val = 2 * j ∨ k.val = 2 * j + 1) := by omega
          rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hne]; ring
    rw [Finset.sum_congr rfl hterm]
    have hsum : ∑ j ∈ Finset.range (n / 2),
        (if k.val = 2 * j ∨ k.val = 2 * j + 1 then 2 * embedD n i k else 0) =
        if k.val < 2 * (n / 2) then 2 * embedD n i k else 0 := by
      by_cases hk : k.val < 2 * (n / 2)
      · rw [ite_eq_left hk, Finset.sum_eq_single (k.val / 2)]
        · rw [ite_eq_left (by omega)]
        · intro j hj hne; rw [ite_eq_right (by omega)]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega)]
    rw [hsum]
    have hi := i.isLt; have hk := k.isLt
    by_cases hev : n % 2 = 0
    · have hopp : oppD n hn i = i := by
        unfold oppD; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left hev]
      have hklt : k.val < 2 * (n / 2) := by omega
      rw [hopp, ite_eq_left hklt]; ring
    · by_cases hi1 : i.val = n - 2
      · have hopp : oppD n hn i = ⟨n - 1, by omega⟩ := by
          unfold oppD; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hev, ite_eq_left hi1]
        rw [hopp]; unfold embedD; dsimp only; split_ifs <;> omega
      · by_cases hi2 : i.val = n - 1
        · have hopp : oppD n hn i = ⟨n - 2, by omega⟩ := by
            unfold oppD; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hev, ite_eq_right hi1, ite_eq_left hi2]
          rw [hopp]; unfold embedD; dsimp only; split_ifs <;> omega
        · have hopp : oppD n hn i = i := by
            unfold oppD; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hev, ite_eq_right hi1, ite_eq_right hi2]
          rw [hopp]; unfold embedD; split_ifs <;> omega

/-- Fundamental degrees of `D_n` (`n ≥ 3`):
* Nonspin nodes (`i.val + 2 < n`): `d(ω_i) = 2 * (i.val / 2 + 1)` (1-indexed: `2 ⌈i/2⌉`).
* Spin nodes (`i = n - 2, n - 1`): `d(ω_{n-2}) = d(ω_{n-1}) = n / 2` (1-indexed: `⌊n/2⌋`). -/
theorem typeD_fundDegree (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (typeD n hn).fundDegree i =
      if i.val + 2 < n then (2 * (i.val / 2 + 1) : ℤ) else (n / 2 : ℤ) := by
  unfold CartanSystem.fundDegree CartanSystem.η
  change (∑ b ∈ cascadeD n, b) i = _
  rw [Finset.sum_apply]
  unfold cascadeD
  have hdisj : Disjoint
      ((Finset.range (n / 2)).image (fun j => rootPlusD n (2 * j) (2 * j + 1)))
      ((Finset.range (n / 2)).image (fun j => rootMinusD n (2 * j) (2 * j + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
    obtain ⟨j₁, hj₁, rfl⟩ := hx1
    obtain ⟨j₂, hj₂, hEq⟩ := hx2
    have := congrFun hEq ⟨n - 1, by omega⟩
    unfold rootPlusD rootMinusD at this; dsimp only at this; split_ifs at this <;> omega
  have hinjP : Set.InjOn (fun j => rootPlusD n (2 * j) (2 * j + 1)) (Finset.range (n / 2) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hv := congrFun (congrArg (vecD n) h) ⟨2 * j₁, by omega⟩
    rw [vecD_rootPlusD hn (by omega) (by omega), vecD_rootPlusD hn (by omega) (by omega)] at hv
    dsimp only at hv; split_ifs at hv <;> omega
  have hinjM : Set.InjOn (fun j => rootMinusD n (2 * j) (2 * j + 1)) (Finset.range (n / 2) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hv := congrFun (congrArg (vecD n) h) ⟨2 * j₁, by omega⟩
    rw [vecD_rootMinusD n (by omega) (by omega), vecD_rootMinusD n (by omega) (by omega)] at hv
    dsimp only at hv; split_ifs at hv <;> omega
  rw [Finset.sum_union hdisj, Finset.sum_image hinjP, Finset.sum_image hinjM,
    ← Finset.sum_add_distrib]
  have hpair : ∀ j ∈ Finset.range (n / 2),
      rootPlusD n (2 * j) (2 * j + 1) i + rootMinusD n (2 * j) (2 * j + 1) i =
      if i.val + 2 < n then (if j ≤ i.val / 2 then 2 else 0) else 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold rootPlusD rootMinusD
    have := i.isLt
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hpair]
  by_cases hi : i.val + 2 < n
  · rw [ite_eq_left hi]
    simp only [hi, ↓reduceIte]
    have hs : ∑ j ∈ Finset.range (n / 2), (if j ≤ i.val / 2 then (2 : ℤ) else 0) =
        2 * (((Finset.range (n / 2)).filter (fun j => j ≤ i.val / 2)).card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hs]
    have hf : (Finset.range (n / 2)).filter (fun j => j ≤ i.val / 2) = Finset.range (i.val / 2 + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf, Finset.card_range]
    push_cast; ring
  · rw [ite_eq_right hi]
    simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Int.natCast_ediv n 2

/-- Opposition on `D_n` fixes all nonspin nodes, fixes the spin pair when `n` is even,
and swaps the spin pair `(n - 2, n - 1)` when `n` is odd. -/
theorem typeD_opp (n : ℕ) (hn : 3 ≤ n) :
    (∀ i : Fin n, i.val + 2 < n → (typeD n hn).opp i = i) ∧
    (Even n → ∀ i : Fin n, (typeD n hn).opp i = i) ∧
    (Odd n →
      (typeD n hn).opp ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ ∧
      (typeD n hn).opp ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    show oppD n hn i = i
    unfold oppD; dsimp only [Equiv.coe_fn_mk]
    split_ifs <;> first | rfl | omega
  · intro hev i
    have hm : n % 2 = 0 := Nat.even_iff.mp hev
    show oppD n hn i = i
    unfold oppD; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left hm]
  · intro hodd
    have hm : n % 2 ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
    constructor
    · show oppD n hn ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩
      unfold oppD; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hm, ite_eq_left rfl]
    · show oppD n hn ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩
      unfold oppD; dsimp only [Equiv.coe_fn_mk]
      rw [ite_eq_right hm, ite_eq_right (by omega), ite_eq_left rfl]

end
end CharTwo.DegreeTable
