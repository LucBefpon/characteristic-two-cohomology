import CharTwo.DegreeTableBridge

/-!
# Type `C_n` degree table (`n ≥ 1`)

For every `n : ℕ`:
* Simple roots in `ℤ^n`: `α_i = e_i - e_{i+1}` (`i < n - 1`, short), `α_{n-1} = 2 e_{n-1}` (long).
* Positive roots: `e_a - e_b`, `e_a + e_b` (`0 ≤ a < b < n`), and `2 e_a` (`0 ≤ a < n`).
* Kostant cascade: `{2 e_k | 0 ≤ k < n}` with coroots `e_k`.
* Fundamental degrees: `d(ω_i) = i + 1` (1-indexed: `d(ω_i) = i`).
* Opposition: trivial (`opp = id`).
-/
namespace CharTwo.DegreeTable
open CharTwo
noncomputable section
set_option autoImplicit false

/-- Symmetrizer for `C_n`: `1` on short roots `i < n - 1`, `2` on the long root `n - 1`. -/
def symC (n : ℕ) (i : Fin n) : ℤ :=
  if i.val + 1 < n then 1 else 2

/-- Simple-root embedding of `C_n` into `ℤ^n`: `e_i - e_{i+1}` (`i < n - 1`), `2 e_{n-1}`. -/
def embedC (n : ℕ) (i k : Fin n) : ℤ :=
  if i.val + 1 < n then
    (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
  else
    if k.val = n - 1 then 2 else 0

/-- Simple-coroot embedding of `C_n` into `ℤ^n`: `e_i - e_{i+1}` (`i < n - 1`), `e_{n-1}`. -/
def corootEmbedC (n : ℕ) (i k : Fin n) : ℤ :=
  if i.val + 1 < n then
    (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
  else
    if k.val = n - 1 then 1 else 0

/-- Cartan matrix of `C_n`: `C i j = ⟨α_i, α_j^∨⟩`. -/
def cartanC (n : ℕ) (i j : Fin n) : ℤ :=
  ∑ k : Fin n, embedC n i k * corootEmbedC n j k

/-- Ambient root vector in `ℤ^n`. -/
def vecC (n : ℕ) (x : Fin n → ℤ) (k : Fin n) : ℤ :=
  ∑ i : Fin n, x i * embedC n i k

/-- Ambient coroot vector in `ℤ^n`. -/
def covecC (n : ℕ) (y : Fin n → ℤ) (k : Fin n) : ℤ :=
  ∑ j : Fin n, y j * corootEmbedC n j k

private def swapNatC (i u : ℕ) : ℕ :=
  if u = i then i + 1 else if u = i + 1 then i else u

private theorem swapNatC_invol (i u : ℕ) : swapNatC i (swapNatC i u) = u := by
  unfold swapNatC; split_ifs <;> omega

private theorem swapNatC_eq_iff (i u v : ℕ) : swapNatC i u = v ↔ u = swapNatC i v := by
  constructor
  · intro h; rw [← h, swapNatC_invol]
  · intro h; rw [h, swapNatC_invol]

private theorem swapNatC_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) (k : Fin n) :
    swapNatC i.val k.val < n := by
  unfold swapNatC; split_ifs <;> omega

theorem embedC_eq_symC_mul (n : ℕ) (i k : Fin n) :
    embedC n i k = symC n i * corootEmbedC n i k := by
  unfold embedC corootEmbedC symC
  split_ifs <;> ring

theorem embedC_dot (n : ℕ) (i j : Fin n) :
    ∑ k : Fin n, embedC n i k * embedC n j k = cartanC n i j * symC n j := by
  unfold cartanC
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [embedC_eq_symC_mul n j k]
  ring

theorem cartanC_diag (n : ℕ) (i : Fin n) : cartanC n i i = 2 := by
  unfold cartanC embedC corootEmbedC
  by_cases hi : i.val + 1 < n
  · simp only [hi, ↓reduceIte]
    have hkr : ∀ a b : ℕ, a < n → b < n →
        ∑ k : Fin n, ((if k.val = a then (1 : ℤ) else 0) * (if k.val = b then (1 : ℤ) else 0)) =
          if a = b then 1 else 0 := by
      intro a b ha hb
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · by_cases h : a = b <;> simp [h]
      · intro k _ hk; simp [show k.val ≠ a from fun h => hk (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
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
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp
    · intro k _ hk; simp [show k.val ≠ n - 1 from fun h => hk (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem vecC_injective (n : ℕ) : Function.Injective (vecC n) := by
  have hzero : ∀ x : Fin n → ℤ, (∀ k : Fin n, vecC n x k = 0) → x = 0 := by
    intro x hx
    have hcoord : ∀ m : ℕ, (hm : m < n) → x ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 := hx ⟨0, hm⟩
        unfold vecC embedC at h0
        rw [Finset.sum_eq_single ⟨0, hm⟩] at h0
        · dsimp only at h0
          by_cases h1 : 1 < n
          · rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_right (by omega)] at h0; omega
          · rw [ite_eq_right h1, ite_eq_left (by omega)] at h0; omega
        · intro i _ hi
          have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          have hlt := i.isLt
          dsimp only
          by_cases h1 : i.val + 1 < n
          · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero]
          · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ m ih =>
        intro hm
        have h0 := hx ⟨m + 1, hm⟩
        unfold vecC embedC at h0
        have hprev := ih (by omega)
        rw [Finset.sum_eq_single ⟨m + 1, hm⟩] at h0
        · dsimp only at h0
          by_cases hlt : m + 1 + 1 < n
          · rw [ite_eq_left hlt, ite_eq_left rfl, ite_eq_right (by omega)] at h0; omega
          · rw [ite_eq_right hlt, ite_eq_left (by omega)] at h0; omega
        · intro i _ hi
          by_cases him : i.val = m
          · have hieq : i = ⟨m, by omega⟩ := Fin.ext him
            rw [hieq, hprev, zero_mul]
          · have hi2 : i.val ≠ m + 1 := fun h => hi (Fin.ext h)
            have hlt := i.isLt
            dsimp only
            by_cases h1 : i.val + 1 < n
            · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero]
            · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    funext ⟨m, hm⟩
    exact hcoord m hm
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero (x - y)
  intro k
  have hsub : vecC n (x - y) k = vecC n x k - vecC n y k := by
    simp only [vecC, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, hxy, sub_self]

theorem covecC_injective (n : ℕ) : Function.Injective (covecC n) := by
  have hzero : ∀ y : Fin n → ℤ, (∀ k : Fin n, covecC n y k = 0) → y = 0 := by
    intro y hy
    have hcoord : ∀ m : ℕ, (hm : m < n) → y ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 := hy ⟨0, hm⟩
        unfold covecC corootEmbedC at h0
        rw [Finset.sum_eq_single ⟨0, hm⟩] at h0
        · dsimp only at h0
          by_cases h1 : 1 < n
          · rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_right (by omega)] at h0; omega
          · rw [ite_eq_right h1, ite_eq_left (by omega)] at h0; omega
        · intro i _ hi
          have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          have hlt := i.isLt
          dsimp only
          by_cases h1 : i.val + 1 < n
          · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero]
          · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ m ih =>
        intro hm
        have h0 := hy ⟨m + 1, hm⟩
        unfold covecC corootEmbedC at h0
        have hprev := ih (by omega)
        rw [Finset.sum_eq_single ⟨m + 1, hm⟩] at h0
        · dsimp only at h0
          by_cases hlt : m + 1 + 1 < n
          · rw [ite_eq_left hlt, ite_eq_left rfl, ite_eq_right (by omega)] at h0; omega
          · rw [ite_eq_right hlt, ite_eq_left (by omega)] at h0; omega
        · intro i _ hi
          by_cases him : i.val = m
          · have hieq : i = ⟨m, by omega⟩ := Fin.ext him
            rw [hieq, hprev, zero_mul]
          · have hi2 : i.val ≠ m + 1 := fun h => hi (Fin.ext h)
            have hlt := i.isLt
            dsimp only
            by_cases h1 : i.val + 1 < n
            · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero]
            · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    funext ⟨m, hm⟩
    exact hcoord m hm
  intro y₁ y₂ h
  apply sub_eq_zero.mp
  apply hzero (y₁ - y₂)
  intro k
  have hsub : covecC n (y₁ - y₂) k = covecC n y₁ k - covecC n y₂ k := by
    simp only [covecC, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, h, sub_self]

theorem cartanPair_eq_dotC (n : ℕ) (x y : Fin n → ℤ) :
    cartanPair (cartanC n) x y = ∑ k : Fin n, vecC n x k * covecC n y k := by
  unfold cartanPair vecC covecC
  calc
    ∑ i, ∑ j, x i * cartanC n i j * y j
      = ∑ i, ∑ j, ∑ k : Fin n, (x i * embedC n i k) * (y j * corootEmbedC n j k) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold cartanC
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, (∑ i, x i * embedC n i k) * (∑ j, y j * corootEmbedC n j k) := by
        trans (∑ i, ∑ k : Fin n, ∑ j, (x i * embedC n i k) * (y j * corootEmbedC n j k))
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

theorem vecC_unitVec (n : ℕ) (i k : Fin n) : vecC n (unitVec i) k = embedC n i k := by
  unfold vecC unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem covecC_unitVec (n : ℕ) (i k : Fin n) : covecC n (unitVec i) k = corootEmbedC n i k := by
  unfold covecC unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Positive roots of `C_n` in simple-root coordinates: `e_a - e_b`, `e_a + e_b`, `2 e_a`. -/
def rootMinusC (n a b : ℕ) : Fin n → ℤ :=
  fun k => if a ≤ k.val ∧ k.val < b then 1 else 0

def rootPlusC (n a b : ℕ) : Fin n → ℤ :=
  fun k => if k.val < a then 0 else if k.val < b then 1 else if k.val + 1 < n then 2 else 1

def rootTwoC (n a : ℕ) : Fin n → ℤ :=
  fun k => if k.val < a then 0 else if k.val + 1 < n then 2 else 1

/-- Coroot map in simple-coroot coordinates: `2 * sym_k * x_k / ‖vec x‖²`. -/
def corootC (n : ℕ) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun k => (2 * symC n k * x k) / (∑ m : Fin n, vecC n x m ^ 2)

theorem vecC_rootMinusC (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) (k : Fin n) :
    vecC n (rootMinusC n a b) k =
      (if k.val = a then 1 else 0) - (if k.val = b then 1 else 0) := by
  unfold vecC rootMinusC embedC
  have hterm : ∀ i : Fin n,
      (if a ≤ i.val ∧ i.val < b then (1 : ℤ) else 0) *
        (if i.val + 1 < n then
          (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
        else if k.val = n - 1 then 2 else 0) =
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

theorem vecC_rootTwoC (n : ℕ) {a : ℕ} (han : a < n) (k : Fin n) :
    vecC n (rootTwoC n a) k = if k.val = a then 2 else 0 := by
  unfold vecC rootTwoC embedC
  have hsplit : ∑ i : Fin n,
      (if i.val < a then (0 : ℤ) else if i.val + 1 < n then 2 else 1) *
      (if i.val + 1 < n then
        (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
      else if k.val = n - 1 then 2 else 0) =
    (∑ i : Fin n, if a ≤ i.val ∧ i.val + 1 < n ∧ k.val = i.val then (2 : ℤ) else 0) -
    (∑ i : Fin n, if a ≤ i.val ∧ i.val + 1 < n ∧ k.val = i.val + 1 then (2 : ℤ) else 0) +
    (if k.val = n - 1 then 2 else 0) := by
    have hlast : (if k.val = n - 1 then (2 : ℤ) else 0) =
        ∑ i : Fin n, if i.val = n - 1 ∧ k.val = n - 1 then (2 : ℤ) else 0 := by
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp
      · intro i _ hi; simp [show i.val ≠ n - 1 from fun h => hi (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlast, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := i.isLt
    split_ifs <;> omega
  rw [hsplit]
  have hs1 : ∑ i : Fin n, (if a ≤ i.val ∧ i.val + 1 < n ∧ k.val = i.val then (2 : ℤ) else 0) =
      if a ≤ k.val ∧ k.val + 1 < n then 2 else 0 := by
    by_cases hk : a ≤ k.val ∧ k.val + 1 < n
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · rw [ite_eq_left ⟨hk.1, hk.2, rfl⟩]
      · intro i _ hi
        have : k.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        rw [ite_eq_right (fun h => this h.2.2)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; exact hk ⟨h3 ▸ h1, h3 ▸ h2⟩
  have hs2 : ∑ i : Fin n, (if a ≤ i.val ∧ i.val + 1 < n ∧ k.val = i.val + 1 then (2 : ℤ) else 0) =
      if a + 1 ≤ k.val then 2 else 0 := by
    by_cases hk : a + 1 ≤ k.val
    · rw [ite_eq_left hk, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · rw [ite_eq_left ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩]
      · intro i _ hi
        have : k.val ≠ i.val + 1 := fun h => hi (Fin.ext (by dsimp; omega))
        rw [ite_eq_right (fun h => this h.2.2)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]; rintro ⟨h1, _, h3⟩; exact hk (by omega)
  rw [hs1, hs2]
  have := k.isLt
  split_ifs <;> omega

theorem vecC_rootPlusC (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) (k : Fin n) :
    vecC n (rootPlusC n a b) k =
      (if k.val = a then 1 else 0) + (if k.val = b then 1 else 0) := by
  have hsum : rootPlusC n a b = rootMinusC n a b + rootTwoC n b := by
    funext i; unfold rootPlusC rootMinusC rootTwoC; simp only [Pi.add_apply]; split_ifs <;> omega
  have hlin : vecC n (rootMinusC n a b + rootTwoC n b) k =
      vecC n (rootMinusC n a b) k + vecC n (rootTwoC n b) k := by
    simp only [vecC, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hsum, hlin, vecC_rootMinusC n hab hbn k, vecC_rootTwoC n hbn k]
  split_ifs <;> omega

theorem vecC_normSq_rootMinusC (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) :
    ∑ m : Fin n, vecC n (rootMinusC n a b) m ^ 2 = 2 := by
  simp_rw [vecC_rootMinusC n hab hbn]
  have h1 : ∀ m : Fin n,
      ((if m.val = a then (1 : ℤ) else 0) - (if m.val = b then 1 else 0)) ^ 2 =
      (if m.val = a then 1 else 0) + (if m.val = b then 1 else 0) := by
    intro m; split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib]
  have hs : ∀ u : ℕ, u < n → ∑ m : Fin n, (if m.val = u then (1 : ℤ) else 0) = 1 := by
    intro u hu
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp
    · intro m _ hm; simp [show m.val ≠ u from fun h => hm (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs a (by omega), hs b hbn]; norm_num

theorem vecC_normSq_rootPlusC (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) :
    ∑ m : Fin n, vecC n (rootPlusC n a b) m ^ 2 = 2 := by
  simp_rw [vecC_rootPlusC n hab hbn]
  have h1 : ∀ m : Fin n,
      ((if m.val = a then (1 : ℤ) else 0) + (if m.val = b then 1 else 0)) ^ 2 =
      (if m.val = a then 1 else 0) + (if m.val = b then 1 else 0) := by
    intro m; split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib]
  have hs : ∀ u : ℕ, u < n → ∑ m : Fin n, (if m.val = u then (1 : ℤ) else 0) = 1 := by
    intro u hu
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp
    · intro m _ hm; simp [show m.val ≠ u from fun h => hm (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs a (by omega), hs b hbn]; norm_num

theorem vecC_normSq_rootTwoC (n : ℕ) {a : ℕ} (han : a < n) :
    ∑ m : Fin n, vecC n (rootTwoC n a) m ^ 2 = 4 := by
  simp_rw [vecC_rootTwoC n han]
  rw [Finset.sum_eq_single ⟨a, han⟩]
  · simp
  · intro m _ hm; simp [show m.val ≠ a from fun h => hm (Fin.ext h)]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem corootC_rootTwoC (n : ℕ) {a : ℕ} (han : a < n) (k : Fin n) :
    corootC n (rootTwoC n a) k = if a ≤ k.val then 1 else 0 := by
  unfold corootC
  rw [vecC_normSq_rootTwoC n han]
  unfold symC rootTwoC
  split_ifs <;> omega

theorem covecC_corootC_rootTwoC (n : ℕ) {a : ℕ} (han : a < n) (k : Fin n) :
    covecC n (corootC n (rootTwoC n a)) k = if k.val = a then 1 else 0 := by
  have h2 : 2 * covecC n (corootC n (rootTwoC n a)) k = vecC n (rootTwoC n a) k := by
    unfold covecC vecC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [corootC_rootTwoC n han i, embedC_eq_symC_mul]
    unfold symC rootTwoC
    by_cases h1 : i.val < a
    · rw [ite_eq_right (by omega), ite_eq_left h1]; ring
    · rw [ite_eq_left (by omega), ite_eq_right h1]
      by_cases h2 : i.val + 1 < n
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]; ring
  rw [vecC_rootTwoC n han k] at h2
  split_ifs at h2 ⊢ <;> omega

/-- Positive roots of `C_n`. -/
def posRootsC (n : ℕ) : Finset (Fin n → ℤ) :=
  (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val)).image
    (fun p => rootMinusC n p.1.val p.2.val)) ∪
  (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val)).image
    (fun p => rootPlusC n p.1.val p.2.val)) ∪
  ((Finset.univ : Finset (Fin n)).image (fun a => rootTwoC n a.val))

theorem mem_posRootsC (n : ℕ) (x : Fin n → ℤ) :
    x ∈ posRootsC n ↔
      (∃ a b : ℕ, a < b ∧ b < n ∧ x = rootMinusC n a b) ∨
      (∃ a b : ℕ, a < b ∧ b < n ∧ x = rootPlusC n a b) ∨
      (∃ a : ℕ, a < n ∧ x = rootTwoC n a) := by
  unfold posRootsC
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨⟨a, b⟩, hab, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨a, rfl⟩)
    · exact Or.inl ⟨a.val, b.val, hab, b.isLt, rfl⟩
    · exact Or.inr (Or.inl ⟨a.val, b.val, hab, b.isLt, rfl⟩)
    · exact Or.inr (Or.inr ⟨a.val, a.isLt, rfl⟩)
  · rintro (⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩)
    · exact Or.inl (Or.inl ⟨(⟨a, by omega⟩, ⟨b, hbn⟩), hab, rfl⟩)
    · exact Or.inl (Or.inr ⟨(⟨a, by omega⟩, ⟨b, hbn⟩), hab, rfl⟩)
    · exact Or.inr ⟨⟨a, han⟩, rfl⟩

/-- Kostant cascade of `C_n`: `{2 e_k | 0 ≤ k < n}`. -/
def cascadeC (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ : Finset (Fin n)).image (fun a => rootTwoC n a.val)

private theorem unitVec_eq_C (n : ℕ) (i : Fin n) :
    unitVec i = if i.val + 1 < n then rootMinusC n i.val (i.val + 1) else rootTwoC n (n - 1) := by
  funext k
  by_cases hi : i.val + 1 < n
  · rw [ite_eq_left hi]
    unfold unitVec rootMinusC
    by_cases hki : k = i
    · subst hki; simp
    · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      rw [ite_eq_right hki, ite_eq_right (by omega)]
  · rw [ite_eq_right hi]
    unfold unitVec rootTwoC
    have hlt := i.isLt; have hkt := k.isLt
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      rw [ite_eq_right hki, ite_eq_left (by omega)]

private theorem covecC_corootC_rel (n : ℕ) {x : Fin n → ℤ} (hx : x ∈ posRootsC n) :
    (∑ m : Fin n, vecC n x m ^ 2 = 2 ∧ ∀ k, covecC n (corootC n x) k = vecC n x k) ∨
    (∑ m : Fin n, vecC n x m ^ 2 = 4 ∧ ∀ k, 2 * covecC n (corootC n x) k = vecC n x k) := by
  rcases (mem_posRootsC n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
  · left
    refine ⟨vecC_normSq_rootMinusC n hab hbn, fun k => ?_⟩
    unfold covecC vecC corootC
    rw [vecC_normSq_rootMinusC n hab hbn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [embedC_eq_symC_mul]
    have hdiv : 2 * symC n i * rootMinusC n a b i / 2 = symC n i * rootMinusC n a b i := by
      have : 2 * symC n i * rootMinusC n a b i = (symC n i * rootMinusC n a b i) * 2 := by ring
      rw [this, Int.mul_ediv_cancel _ (by decide)]
    rw [hdiv]; ring
  · left
    refine ⟨vecC_normSq_rootPlusC n hab hbn, fun k => ?_⟩
    unfold covecC vecC corootC
    rw [vecC_normSq_rootPlusC n hab hbn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [embedC_eq_symC_mul]
    have hdiv : 2 * symC n i * rootPlusC n a b i / 2 = symC n i * rootPlusC n a b i := by
      have : 2 * symC n i * rootPlusC n a b i = (symC n i * rootPlusC n a b i) * 2 := by ring
      rw [this, Int.mul_ediv_cancel _ (by decide)]
    rw [hdiv]; ring
  · right
    refine ⟨vecC_normSq_rootTwoC n han, fun k => ?_⟩
    rw [covecC_corootC_rootTwoC n han k, vecC_rootTwoC n han k]
    split_ifs <;> omega

private theorem cascadeC_valid (n : ℕ) :
    Cascade (cartanC n) (corootC n) (posRootsC n) (cascadeC n) := by
  let S (k : ℕ) : Finset (Fin n → ℤ) :=
    (posRootsC n).filter (fun x => ∀ j : Fin n, j.val < k → vecC n x j = 0)
  let K (k : ℕ) : Finset (Fin n → ℤ) :=
    ((Finset.univ : Finset (Fin n)).filter (fun a => k ≤ a.val)).image (fun a => rootTwoC n a.val)
  have hS0 : S 0 = posRootsC n := by ext x; simp [S]
  have hK0 : K 0 = cascadeC n := by ext x; simp [K, cascadeC]
  have aux : ∀ d : ℕ, ∀ k : ℕ, k + d = n → Cascade (cartanC n) (corootC n) (S k) (K k) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hSe : S k = ∅ := by
        ext x; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hx, hz⟩
        have h0 : x = 0 := vecC_injective n (funext fun j => (hz j (by omega)).trans (by simp [vecC]))
        rcases (mem_posRootsC n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
        · have := congrFun h0 ⟨a, by omega⟩; simp [rootMinusC, hab] at this
        · have := congrFun h0 ⟨a, by omega⟩; dsimp only [rootPlusC, Pi.zero_apply] at this; split_ifs at this <;> omega
        · have := congrFun h0 ⟨a, han⟩; dsimp only [rootTwoC, Pi.zero_apply] at this; split_ifs at this <;> omega
      have hKe : K k = ∅ := by
        ext x; simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨a, ha, -⟩; omega
      rw [hSe, hKe]; exact .empty
    | succ d ih =>
      intro k hk
      have hkn : k < n := by omega
      let r := rootTwoC n k
      have hrS : r ∈ S k := by
        refine Finset.mem_filter.mpr ⟨(mem_posRootsC n r).mpr (Or.inr (Or.inr ⟨k, hkn, rfl⟩)), fun j hj => ?_⟩
        rw [vecC_rootTwoC n hkn j, ite_eq_right (by omega)]
      have hhigh : Highest (S k) r := by
        apply highest_of_coord_max
        · intro x hx i
          have hxP := (Finset.mem_filter.mp hx).1
          rcases (mem_posRootsC n x).mp hxP with ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, rfl⟩ | ⟨a, -, rfl⟩
          · unfold rootMinusC; split_ifs <;> omega
          · unfold rootPlusC; split_ifs <;> omega
          · unfold rootTwoC; split_ifs <;> omega
        · exact hrS
        · intro b hb hle
          obtain ⟨hbP, hbz⟩ := Finset.mem_filter.mp hb
          have hbk : b ⟨k, hkn⟩ ≥ r ⟨k, hkn⟩ := hle ⟨k, hkn⟩
          rcases (mem_posRootsC n b).mp hbP with ⟨a, c, hac, hcn, rfl⟩ | ⟨a, c, hac, hcn, rfl⟩ | ⟨a, han, rfl⟩
          · exfalso
            have hlast := hle ⟨n - 1, by omega⟩
            dsimp only [r, rootTwoC, rootMinusC] at hlast
            split_ifs at hlast <;> omega
          · exfalso
            have hak : k ≤ a := by
              by_contra hlt
              have := hbz ⟨a, by omega⟩ (by dsimp; omega)
              rw [vecC_rootPlusC n hac hcn ⟨a, by omega⟩] at this
              dsimp only at this; split_ifs at this <;> omega
            have ha := hle ⟨a, by omega⟩
            dsimp only [r, rootTwoC, rootPlusC] at ha
            split_ifs at ha <;> omega
          · have hak : k ≤ a := by
              by_contra hlt
              have := hbz ⟨a, han⟩ (by dsimp; omega)
              rw [vecC_rootTwoC n han ⟨a, han⟩] at this
              simp at this
            have hka : a ≤ k := by
              by_contra hlt
              dsimp only [r, rootTwoC] at hbk
              split_ifs at hbk <;> omega
            have heq : a = k := by omega
            subst heq; rfl
      have hfilt : (S k).filter (fun b => cartanPair (cartanC n) b (corootC n r) = 0) = S (k + 1) := by
        ext x
        simp only [S, Finset.mem_filter]
        have hpair : cartanPair (cartanC n) x (corootC n r) = vecC n x ⟨k, hkn⟩ := by
          rw [cartanPair_eq_dotC]
          unfold r
          simp_rw [covecC_corootC_rootTwoC n hkn]
          rw [Finset.sum_eq_single ⟨k, hkn⟩]
          · dsimp only; rw [ite_eq_left rfl, mul_one]
          · intro j _ hj; rw [ite_eq_right (show j.val ≠ k from fun h => hj (Fin.ext h)), mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hpair]
        constructor
        · rintro ⟨⟨hx, hz⟩, hzk⟩
          refine ⟨hx, fun j hj => ?_⟩
          by_cases hjk : j.val = k
          · exact (Fin.ext hjk : j = ⟨k, hkn⟩) ▸ hzk
          · exact hz j (by omega)
        · rintro ⟨hx, hz⟩
          exact ⟨⟨hx, fun j hj => hz j (by omega)⟩, hz ⟨k, hkn⟩ (by dsimp; omega)⟩
      have hKins : K k = insert r (K (k + 1)) := by
        ext x
        simp only [K, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, rfl⟩
          by_cases hak : a.val = k
          · left; rw [hak]
          · right; exact ⟨a, by omega, rfl⟩
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact ⟨⟨k, hkn⟩, le_rfl, rfl⟩
          · exact ⟨a, by omega, rfl⟩
      rw [hKins]
      refine Cascade.step hhigh ?_
      rw [hfilt]
      exact ih (k + 1) (by omega)
  rw [← hS0, ← hK0]
  exact aux n 0 (by omega)

/-- The `C_n` Cartan root system (for all `n : ℕ`, with `n ≥ 1` giving rank `n`). -/
def typeC (n : ℕ) : CartanSystem n where
  C := cartanC n
  diag := cartanC_diag n
  sym := symC n
  sym_pos i := by unfold symC; split_ifs <;> omega
  sym_eq i j := by
    rw [← embedC_dot, ← embedC_dot]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  pos_def := by
    refine posDef_of_embed (embedC n) 1 (by omega) ?_ ?_
    · intro i j; simp [embedC_dot]
    · intro x hx
      exact vecC_injective n (funext fun k => (hx k).trans (by simp [vecC]))
  posRoots := posRootsC n
  coroot := corootC n
  simple_mem i := by
    rw [unitVec_eq_C n i, mem_posRootsC]
    split_ifs with h
    · exact Or.inl ⟨i.val, i.val + 1, by omega, h, rfl⟩
    · exact Or.inr (Or.inr ⟨n - 1, by omega, rfl⟩)
  simple_coroot i := by
    apply covecC_injective n
    funext k
    rw [covecC_unitVec]
    have hmem : unitVec i ∈ posRootsC n := by
      rw [unitVec_eq_C n i, mem_posRootsC]
      split_ifs with h
      · exact Or.inl ⟨i.val, i.val + 1, by omega, h, rfl⟩
      · exact Or.inr (Or.inr ⟨n - 1, by omega, rfl⟩)
    rcases covecC_corootC_rel n hmem with ⟨hn2, hrel⟩ | ⟨hn4, hrel⟩
    · rw [hrel, vecC_unitVec]
      have hi : i.val + 1 < n := by
        by_contra h
        have hv : ∑ m : Fin n, vecC n (unitVec i) m ^ 2 = 4 := by
          rw [unitVec_eq_C n i, ite_eq_right h]
          exact vecC_normSq_rootTwoC n (by omega)
        omega
      unfold embedC corootEmbedC; simp [hi]
    · have h2 := hrel k
      rw [vecC_unitVec] at h2
      have hi : ¬(i.val + 1 < n) := by
        intro h
        have hv : ∑ m : Fin n, vecC n (unitVec i) m ^ 2 = 2 := by
          rw [unitVec_eq_C n i, ite_eq_left h]
          exact vecC_normSq_rootMinusC n (by omega) h
        omega
      unfold embedC at h2
      unfold corootEmbedC
      simp only [hi, ↓reduceIte] at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
  pos_nonneg x hx i := by
    rcases (mem_posRootsC n x).mp hx with ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, rfl⟩ | ⟨a, -, rfl⟩
    · unfold rootMinusC; split_ifs <;> omega
    · unfold rootPlusC; split_ifs <;> omega
    · unfold rootTwoC; split_ifs <;> omega
  pos_nonzero x hx := by
    rcases (mem_posRootsC n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
    · intro h; have := congrFun h ⟨a, by omega⟩; simp [rootMinusC, hab] at this
    · intro h; have := congrFun h ⟨a, by omega⟩; dsimp only [rootPlusC, Pi.zero_apply] at this; split_ifs at this <;> omega
    · intro h; have := congrFun h ⟨a, han⟩; dsimp only [rootTwoC, Pi.zero_apply] at this; split_ifs at this <;> omega
  simple_refl_closed i x hx hne := by
    have hvec : ∀ k : Fin n, vecC n (simpleRefl (cartanC n) i x) k =
        vecC n x k - (∑ m : Fin n, vecC n x m * corootEmbedC n i m) * embedC n i k := by
      intro k
      unfold simpleRefl
      rw [cartanPair_eq_dotC]
      simp_rw [covecC_unitVec]
      unfold vecC
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      rw [show (∑ j : Fin n, unitVec i j * embedC n j k) = embedC n i k from vecC_unitVec n i k]
    have hdot_le : ∀ (u : Fin n → ℤ),
        ∑ m : Fin n, u m * corootEmbedC n i m =
        if h : i.val + 1 < n then u i - u ⟨i.val + 1, h⟩ else u ⟨n - 1, by omega⟩ := by
      intro u
      unfold corootEmbedC
      by_cases hi : i.val + 1 < n
      · rw [dite_eq_left hi]
        simp_rw [ite_eq_left hi, mul_sub, Finset.sum_sub_distrib]
        have hs : ∀ p : Fin n, ∑ m : Fin n, u m * (if m.val = p.val then (1 : ℤ) else 0) = u p := by
          intro p
          rw [Finset.sum_eq_single p]
          · simp
          · intro m _ hm; simp [show m.val ≠ p.val from fun hv => hm (Fin.ext hv)]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hs i, hs ⟨i.val + 1, hi⟩]
      · rw [dite_eq_right hi]
        simp_rw [ite_eq_right hi]
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · simp
        · intro m _ hm; simp [show m.val ≠ n - 1 from fun hv => hm (Fin.ext hv)]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hact_lt : ∀ (hi : i.val + 1 < n) (k : Fin n),
        vecC n (simpleRefl (cartanC n) i x) k =
          vecC n x ⟨swapNatC i.val k.val, swapNatC_lt hi k⟩ := by
      intro hi k
      rw [hvec k, hdot_le, dite_eq_left hi]
      unfold embedC
      rw [ite_eq_left hi]
      by_cases hk1 : k.val = i.val
      · have hk2 : k.val ≠ i.val + 1 := by omega
        have hkeq : k = i := Fin.ext hk1
        have hsw : (⟨swapNatC i.val k.val, swapNatC_lt hi k⟩ : Fin n) =
            ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp only; unfold swapNatC; rw [ite_eq_left hk1])
        rw [ite_eq_left hk1, ite_eq_right hk2, hsw, hkeq]; ring
      · by_cases hk2 : k.val = i.val + 1
        · have hkeq : k = ⟨i.val + 1, hi⟩ := Fin.ext hk2
          have hsw : (⟨swapNatC i.val k.val, swapNatC_lt hi k⟩ : Fin n) = i :=
            Fin.ext (by dsimp only; unfold swapNatC; rw [ite_eq_right hk1, ite_eq_left hk2])
          rw [ite_eq_right hk1, ite_eq_left hk2, hsw, hkeq]; ring
        · have hsw : (⟨swapNatC i.val k.val, swapNatC_lt hi k⟩ : Fin n) = k :=
            Fin.ext (by dsimp only; unfold swapNatC; rw [ite_eq_right hk1, ite_eq_right hk2])
          rw [ite_eq_right hk1, ite_eq_right hk2, hsw]; ring
    have hact_last : ¬(i.val + 1 < n) → ∀ k : Fin n,
        vecC n (simpleRefl (cartanC n) i x) k =
          if k.val = n - 1 then -vecC n x k else vecC n x k := by
      intro hi k
      rw [hvec k, hdot_le, dite_eq_right hi]
      unfold embedC
      rw [ite_eq_right hi]
      by_cases hk : k.val = n - 1
      · rw [ite_eq_left hk, ite_eq_left hk, show k = ⟨n - 1, by omega⟩ from Fin.ext hk]; ring
      · rw [ite_eq_right hk, ite_eq_right hk]; ring
    rw [mem_posRootsC]
    rcases (mem_posRootsC n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
    · by_cases hi : i.val + 1 < n
      · have hnotboth : ¬(a = i.val ∧ b = i.val + 1) := by
          rintro ⟨rfl, rfl⟩
          exact hne (by rw [unitVec_eq_C n i, ite_eq_left hi])
        have hlt : swapNatC i.val a < swapNatC i.val b := by unfold swapNatC; split_ifs <;> omega
        have hbn' : swapNatC i.val b < n := by unfold swapNatC; split_ifs <;> omega
        refine Or.inl ⟨swapNatC i.val a, swapNatC i.val b, hlt, hbn', vecC_injective n (funext fun k => ?_)⟩
        rw [hact_lt hi k, vecC_rootMinusC n hab hbn, vecC_rootMinusC n hlt hbn' k]
        dsimp only
        simp only [← swapNatC_eq_iff]
      · by_cases hbn1 : b = n - 1
        · refine Or.inr (Or.inl ⟨a, n - 1, by omega, by omega, vecC_injective n (funext fun k => ?_)⟩)
          rw [hact_last hi k, vecC_rootMinusC n hab hbn k, vecC_rootPlusC n (by omega) (by omega) k]
          split_ifs <;> omega
        · refine Or.inl ⟨a, b, hab, hbn, vecC_injective n (funext fun k => ?_)⟩
          rw [hact_last hi k, vecC_rootMinusC n hab hbn k]
          split_ifs <;> omega
    · by_cases hi : i.val + 1 < n
      · by_cases hlt : swapNatC i.val a < swapNatC i.val b
        · have hbn' : swapNatC i.val b < n := by unfold swapNatC; split_ifs <;> omega
          refine Or.inr (Or.inl ⟨swapNatC i.val a, swapNatC i.val b, hlt, hbn',
            vecC_injective n (funext fun k => ?_)⟩)
          rw [hact_lt hi k, vecC_rootPlusC n hab hbn, vecC_rootPlusC n hlt hbn' k]
          dsimp only
          simp only [← swapNatC_eq_iff]
        · have hlt' : swapNatC i.val b < swapNatC i.val a := by unfold swapNatC at hlt ⊢; split_ifs at hlt ⊢ <;> omega
          have han' : swapNatC i.val a < n := by unfold swapNatC; split_ifs <;> omega
          refine Or.inr (Or.inl ⟨swapNatC i.val b, swapNatC i.val a, hlt', han',
            vecC_injective n (funext fun k => ?_)⟩)
          rw [hact_lt hi k, vecC_rootPlusC n hab hbn, vecC_rootPlusC n hlt' han' k]
          dsimp only
          simp only [← swapNatC_eq_iff]
          ring
      · by_cases hbn1 : b = n - 1
        · refine Or.inl ⟨a, n - 1, by omega, by omega, vecC_injective n (funext fun k => ?_)⟩
          rw [hact_last hi k, vecC_rootPlusC n hab hbn k, vecC_rootMinusC n (by omega) (by omega) k]
          split_ifs <;> omega
        · refine Or.inr (Or.inl ⟨a, b, hab, hbn, vecC_injective n (funext fun k => ?_)⟩)
          rw [hact_last hi k, vecC_rootPlusC n hab hbn k]
          split_ifs <;> omega
    · by_cases hi : i.val + 1 < n
      · have han' : swapNatC i.val a < n := by unfold swapNatC; split_ifs <;> omega
        refine Or.inr (Or.inr ⟨swapNatC i.val a, han', vecC_injective n (funext fun k => ?_)⟩)
        rw [hact_lt hi k, vecC_rootTwoC n han, vecC_rootTwoC n han' k]
        dsimp only
        simp only [← swapNatC_eq_iff]
      · have hne' : a ≠ n - 1 := by
          intro ha; subst ha
          exact hne (by rw [unitVec_eq_C n i, ite_eq_right hi])
        refine Or.inr (Or.inr ⟨a, han, vecC_injective n (funext fun k => ?_)⟩)
        rw [hact_last hi k, vecC_rootTwoC n han k]
        split_ifs <;> omega
  coroot_simple_refl i x hx _ := by
    let p : ℤ := cartanPair (cartanC n) x (unitVec i)
    let N : ℤ := ∑ m : Fin n, vecC n x m ^ 2
    have hvec_sr : ∀ m : Fin n, vecC n (simpleRefl (cartanC n) i x) m =
        vecC n x m - p * embedC n i m := by
      intro m
      unfold simpleRefl vecC
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      rw [show (∑ j : Fin n, unitVec i j * embedC n j m) = embedC n i m from vecC_unitVec n i m]
    have hdot_e : ∑ m : Fin n, vecC n x m * embedC n i m = symC n i * p := by
      have hp : p = ∑ m : Fin n, vecC n x m * corootEmbedC n i m := by
        unfold p; rw [cartanPair_eq_dotC]; simp_rw [covecC_unitVec]
      rw [hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [embedC_eq_symC_mul]; ring
    have he_sq : ∑ m : Fin n, embedC n i m ^ 2 = 2 * symC n i := by
      have := embedC_dot n i i
      rw [cartanC_diag] at this
      simpa only [sq] using this
    have hnorm : ∑ m : Fin n, vecC n (simpleRefl (cartanC n) i x) m ^ 2 = N := by
      simp_rw [hvec_sr]
      have hexp : ∀ m : Fin n, (vecC n x m - p * embedC n i m) ^ 2 =
          vecC n x m ^ 2 - 2 * p * (vecC n x m * embedC n i m) + p ^ 2 * embedC n i m ^ 2 :=
        fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hdot_e, he_sq]
      change N - 2 * p * (symC n i * p) + p ^ 2 * (2 * symC n i) = N
      ring
    have hrel : 0 < N ∧ ∀ m : Fin n, N * covecC n (corootC n x) m = 2 * vecC n x m := by
      rcases covecC_corootC_rel n hx with ⟨h2, hr⟩ | ⟨h4, hr⟩
      · exact ⟨by change 0 < ∑ m : Fin n, vecC n x m ^ 2; omega,
          fun m => by change (∑ j : Fin n, vecC n x j ^ 2) * _ = _; rw [h2, hr m]⟩
      · exact ⟨by change 0 < ∑ m : Fin n, vecC n x m ^ 2; omega,
          fun m => by change (∑ j : Fin n, vecC n x j ^ 2) * _ = _; rw [h4]; linarith [hr m]⟩
    have hq : N * cartanPair (cartanC n) (unitVec i) (corootC n x) = 2 * symC n i * p := by
      rw [cartanPair_eq_dotC, Finset.mul_sum]
      calc
        ∑ m : Fin n, N * (vecC n (unitVec i) m * covecC n (corootC n x) m)
          = ∑ m : Fin n, embedC n i m * (N * covecC n (corootC n x) m) := by
            refine Finset.sum_congr rfl fun m _ => ?_; rw [vecC_unitVec]; ring
        _ = ∑ m : Fin n, embedC n i m * (2 * vecC n x m) := by
            refine Finset.sum_congr rfl fun m _ => by rw [hrel.2 m]
        _ = 2 * ∑ m : Fin n, vecC n x m * embedC n i m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = 2 * symC n i * p := by rw [hdot_e]; ring
    funext k
    unfold corootC simpleCorootRefl
    rw [hnorm]
    unfold simpleRefl
    change (2 * symC n k * (x k - p * unitVec i k)) / N =
      (2 * symC n k * x k) / N - cartanPair (cartanC n) (unitVec i) (corootC n x) * unitVec i k
    by_cases hki : k = i
    · subst hki
      rw [unitVec_self, mul_one, mul_one]
      have hnum : 2 * symC n k * (x k - p) =
          2 * symC n k * x k + (-cartanPair (cartanC n) (unitVec k) (corootC n x)) * N := by
        linarith
      rw [hnum, Int.add_mul_ediv_right _ _ hrel.1.ne']
      ring
    · rw [unitVec_ne hki, mul_zero, mul_zero, sub_zero, sub_zero]
  cascade := cascadeC n
  cascade_valid := cascadeC_valid n
  opp := Equiv.refl (Fin n)
  opp_involutive _ := rfl
  w₀_simple i := by
    apply vecC_injective n
    funext k
    have hvec_sub : ∀ x y : Fin n → ℤ, vecC n (x - y) k = vecC n x k - vecC n y k := by
      intro x y; simp only [vecC, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hvec_neg : ∀ x : Fin n → ℤ, vecC n (-x) k = -vecC n x k := by
      intro x; simp only [vecC, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hvec_sum : ∀ (S : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Fin n → ℤ),
        vecC n (∑ b ∈ S, f b) k = ∑ b ∈ S, vecC n (f b) k := by
      intro S f; unfold vecC
      simp only [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hvec_smul : ∀ (c : ℤ) (x : Fin n → ℤ), vecC n (c • x) k = c * vecC n x k := by
      intro c x; simp only [vecC, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hinj : Set.InjOn (fun a : Fin n => rootTwoC n a.val) ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
      intro a _ b _ h
      have hv := congrFun (congrArg (vecC n) h) a
      rw [vecC_rootTwoC n a.isLt a, vecC_rootTwoC n b.isLt a, ite_eq_left rfl] at hv
      by_cases hab : a.val = b.val
      · exact Fin.ext hab
      · rw [ite_eq_right hab] at hv; omega
    rw [reflectSum, hvec_sub, hvec_sum, hvec_neg, vecC_unitVec, vecC_unitVec]
    unfold cascadeC
    rw [Finset.sum_image hinj]
    simp_rw [hvec_smul]
    have hsum : ∑ a : Fin n, cartanPair (cartanC n) (unitVec i) (corootC n (rootTwoC n a.val)) *
        vecC n (rootTwoC n a.val) k = 2 * embedC n i k := by
      rw [Finset.sum_eq_single k]
      · rw [cartanPair_eq_dotC]
        simp_rw [vecC_unitVec, covecC_corootC_rootTwoC n k.isLt]
        rw [Finset.sum_eq_single k]
        · rw [vecC_rootTwoC n k.isLt k]; simp; ring
        · intro j _ hj; simp [show j.val ≠ k.val from fun hv => hj (Fin.ext hv)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha
        rw [vecC_rootTwoC n a.isLt k, ite_eq_right (fun hv => ha (Fin.ext hv.symm)), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    dsimp [Equiv.refl]
    ring

/-- Fundamental degrees of `C_n`: `d(ω_i) = i + 1` (1-indexed: `d(ω_i) = i`). -/
theorem typeC_fundDegree (n : ℕ) (i : Fin n) :
    (typeC n).fundDegree i = (i.val + 1 : ℤ) := by
  unfold CartanSystem.fundDegree CartanSystem.η
  change (∑ b ∈ cascadeC n, corootC n b) i = _
  rw [Finset.sum_apply]
  unfold cascadeC
  have hinj : Set.InjOn (fun a : Fin n => rootTwoC n a.val) ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro a _ b _ h
    have hv := congrFun (congrArg (vecC n) h) a
    rw [vecC_rootTwoC n a.isLt a, vecC_rootTwoC n b.isLt a, ite_eq_left rfl] at hv
    by_cases hab : a.val = b.val
    · exact Fin.ext hab
    · rw [ite_eq_right hab] at hv; omega
  rw [Finset.sum_image hinj]
  have hterm : ∑ a : Fin n, corootC n (rootTwoC n a.val) i =
      ((Finset.univ.filter (fun a : Fin n => a.val ≤ i.val)).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [corootC_rootTwoC n a.isLt i]
    split_ifs <;> rfl
  rw [hterm]
  have hbi : (Finset.univ.filter (fun a : Fin n => a.val ≤ i.val)).image Fin.val =
      Finset.range (i.val + 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · intro hm; exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
  push_cast; rfl

theorem typeC_opp (n : ℕ) (i : Fin n) : (typeC n).opp i = i := rfl

end
end CharTwo.DegreeTable
