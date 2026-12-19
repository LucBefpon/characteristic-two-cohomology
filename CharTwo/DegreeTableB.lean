import CharTwo.DegreeTableBridge

/-!
# Type `B_n` degree table (`n ≥ 2`) and `B_{4j+1}` first odd cohomology

For every `n : ℕ` (with `n ≥ 2`):
* Simple roots in `ℤ^n`: `α_i = e_i - e_{i+1}` (`i < n - 1`, long), `α_{n-1} = e_{n-1}` (short).
* Positive roots: `e_a - e_b`, `e_a + e_b` (`0 ≤ a < b < n`), and `e_a` (`0 ≤ a < n`).
* Kostant cascade: `{e_{2j} ± e_{2j+1} | 0 ≤ j < n / 2}`, plus `e_{n-1}` when `n` is odd.
* Fundamental degrees:
  - Nonspin nodes (`i < n - 1`): `d(ω_i) = 2 * (i / 2 + 1)` (1-indexed: `2 ⌈i/2⌉`).
  - Spin node (`i = n - 1`): `d(ω_{n-1}) = (n + 1) / 2` (1-indexed: `⌈n/2⌉`).
* Opposition: trivial (`opp = id`).
* First odd cohomology of simply connected `B_{4j+1}` (`j ≥ 1`):
  `d(ω_{4j+1}) = 2j + 1` is odd and all other generators have even degree, so for any
  simply connected reductive group `G` of type `B_{4j+1}`, `G.FirstExtq q = ⊥ ∧ G.Hq q = ⊥`
  for all odd `q < 2j + 1`, while `G.FirstExtq (2j + 1) ≠ ⊥ ∧ G.Hq (2j + 1) ≠ ⊥`
  and `Untwist.sub (G.FirstExtq (2j + 1)) ≃ₗ[K] d.nabla (sc.omega ⟨4*j, _⟩)`.
-/
namespace CharTwo.DegreeTable
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
noncomputable section
set_option autoImplicit false

/-- Symmetrizer for `B_n`: `2` on long roots `i < n - 1`, `1` on the short root `n - 1`. -/
def symB (n : ℕ) (i : Fin n) : ℤ :=
  if i.val + 1 < n then 2 else 1

/-- Simple-root embedding of `B_n` into `ℤ^n`: `e_i - e_{i+1}` (`i < n - 1`), `e_{n-1}`. -/
def embedB (n : ℕ) (i k : Fin n) : ℤ :=
  if i.val + 1 < n then
    (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
  else
    if k.val = n - 1 then 1 else 0

/-- Simple-coroot embedding of `B_n` into `ℤ^n`: `e_i - e_{i+1}` (`i < n - 1`), `2 e_{n-1}`. -/
def corootEmbedB (n : ℕ) (i k : Fin n) : ℤ :=
  if i.val + 1 < n then
    (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
  else
    if k.val = n - 1 then 2 else 0

/-- Cartan matrix of `B_n`: `C i j = ⟨α_i, α_j^∨⟩`. -/
def cartanB (n : ℕ) (i j : Fin n) : ℤ :=
  ∑ k : Fin n, embedB n i k * corootEmbedB n j k

/-- Ambient root vector in `ℤ^n`. -/
def vecB (n : ℕ) (x : Fin n → ℤ) (k : Fin n) : ℤ :=
  ∑ i : Fin n, x i * embedB n i k

/-- Ambient coroot vector in `ℤ^n`. -/
def covecB (n : ℕ) (y : Fin n → ℤ) (k : Fin n) : ℤ :=
  ∑ j : Fin n, y j * corootEmbedB n j k

private def swapNatB (i u : ℕ) : ℕ :=
  if u = i then i + 1 else if u = i + 1 then i else u

private theorem swapNatB_invol (i u : ℕ) : swapNatB i (swapNatB i u) = u := by
  unfold swapNatB; split_ifs <;> omega

private theorem swapNatB_eq_iff (i u v : ℕ) : swapNatB i u = v ↔ u = swapNatB i v := by
  constructor
  · intro h; rw [← h, swapNatB_invol]
  · intro h; rw [h, swapNatB_invol]

private theorem swapNatB_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) (k : Fin n) :
    swapNatB i.val k.val < n := by
  unfold swapNatB; split_ifs <;> omega

theorem two_mul_embedB (n : ℕ) (i k : Fin n) :
    2 * embedB n i k = symB n i * corootEmbedB n i k := by
  unfold embedB corootEmbedB symB
  split_ifs <;> ring

theorem embedB_dot (n : ℕ) (i j : Fin n) :
    2 * ∑ k : Fin n, embedB n i k * embedB n j k = cartanB n i j * symB n j := by
  unfold cartanB
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := two_mul_embedB n j k
  calc
    2 * (embedB n i k * embedB n j k) = embedB n i k * (2 * embedB n j k) := by ring
    _ = embedB n i k * (symB n j * corootEmbedB n j k) := by rw [h]
    _ = embedB n i k * corootEmbedB n j k * symB n j := by ring

theorem cartanB_diag (n : ℕ) (i : Fin n) : cartanB n i i = 2 := by
  unfold cartanB embedB corootEmbedB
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

theorem vecB_injective (n : ℕ) : Function.Injective (vecB n) := by
  have hzero : ∀ x : Fin n → ℤ, (∀ k : Fin n, vecB n x k = 0) → x = 0 := by
    intro x hx
    have hcoord : ∀ m : ℕ, (hm : m < n) → x ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 := hx ⟨0, hm⟩
        unfold vecB embedB at h0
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
        unfold vecB embedB at h0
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
  have hsub : vecB n (x - y) k = vecB n x k - vecB n y k := by
    simp only [vecB, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, hxy, sub_self]

theorem covecB_injective (n : ℕ) : Function.Injective (covecB n) := by
  have hzero : ∀ y : Fin n → ℤ, (∀ k : Fin n, covecB n y k = 0) → y = 0 := by
    intro y hy
    have hcoord : ∀ m : ℕ, (hm : m < n) → y ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 := hy ⟨0, hm⟩
        unfold covecB corootEmbedB at h0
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
        unfold covecB corootEmbedB at h0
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
  have hsub : covecB n (y₁ - y₂) k = covecB n y₁ k - covecB n y₂ k := by
    simp only [covecB, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, h, sub_self]

theorem cartanPair_eq_dotB (n : ℕ) (x y : Fin n → ℤ) :
    cartanPair (cartanB n) x y = ∑ k : Fin n, vecB n x k * covecB n y k := by
  unfold cartanPair vecB covecB
  calc
    ∑ i, ∑ j, x i * cartanB n i j * y j
      = ∑ i, ∑ j, ∑ k : Fin n, (x i * embedB n i k) * (y j * corootEmbedB n j k) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold cartanB
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, (∑ i, x i * embedB n i k) * (∑ j, y j * corootEmbedB n j k) := by
        trans (∑ i, ∑ k : Fin n, ∑ j, (x i * embedB n i k) * (y j * corootEmbedB n j k))
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

theorem vecB_unitVec (n : ℕ) (i k : Fin n) : vecB n (unitVec i) k = embedB n i k := by
  unfold vecB unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem covecB_unitVec (n : ℕ) (i k : Fin n) : covecB n (unitVec i) k = corootEmbedB n i k := by
  unfold covecB unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Positive roots of `B_n` in simple-root coordinates: `e_a - e_b`, `e_a + e_b`, `e_a`. -/
def rootMinusB (n a b : ℕ) : Fin n → ℤ :=
  fun k => if a ≤ k.val ∧ k.val < b then 1 else 0

def rootPlusB (n a b : ℕ) : Fin n → ℤ :=
  fun k => if k.val < a then 0 else if k.val < b then 1 else 2

def rootOneB (n a : ℕ) : Fin n → ℤ :=
  fun k => if k.val < a then 0 else 1

/-- Coroot map in simple-coroot coordinates: `sym_k * x_k / ‖vec x‖²`. -/
def corootB (n : ℕ) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun k => (symB n k * x k) / (∑ m : Fin n, vecB n x m ^ 2)

theorem vecB_rootMinusB (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) (k : Fin n) :
    vecB n (rootMinusB n a b) k =
      (if k.val = a then 1 else 0) - (if k.val = b then 1 else 0) := by
  unfold vecB rootMinusB embedB
  have hterm : ∀ i : Fin n,
      (if a ≤ i.val ∧ i.val < b then (1 : ℤ) else 0) *
        (if i.val + 1 < n then
          (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
        else if k.val = n - 1 then 1 else 0) =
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

theorem vecB_rootOneB (n : ℕ) {a : ℕ} (han : a < n) (k : Fin n) :
    vecB n (rootOneB n a) k = if k.val = a then 1 else 0 := by
  unfold vecB rootOneB embedB
  have hsplit : ∑ i : Fin n,
      (if i.val < a then (0 : ℤ) else 1) *
      (if i.val + 1 < n then
        (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)
      else if k.val = n - 1 then 1 else 0) =
    (∑ i : Fin n, if a ≤ i.val ∧ i.val + 1 < n ∧ k.val = i.val then (1 : ℤ) else 0) -
    (∑ i : Fin n, if a ≤ i.val ∧ i.val + 1 < n ∧ k.val = i.val + 1 then (1 : ℤ) else 0) +
    (if k.val = n - 1 then 1 else 0) := by
    have hlast : (if k.val = n - 1 then (1 : ℤ) else 0) =
        ∑ i : Fin n, if i.val = n - 1 ∧ k.val = n - 1 then (1 : ℤ) else 0 := by
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp
      · intro i _ hi; simp [show i.val ≠ n - 1 from fun h => hi (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlast, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := i.isLt
    split_ifs <;> omega
  rw [hsplit]
  have hs1 : ∑ i : Fin n, (if a ≤ i.val ∧ i.val + 1 < n ∧ k.val = i.val then (1 : ℤ) else 0) =
      if a ≤ k.val ∧ k.val + 1 < n then 1 else 0 := by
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
  have hs2 : ∑ i : Fin n, (if a ≤ i.val ∧ i.val + 1 < n ∧ k.val = i.val + 1 then (1 : ℤ) else 0) =
      if a + 1 ≤ k.val then 1 else 0 := by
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

theorem vecB_rootPlusB (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) (k : Fin n) :
    vecB n (rootPlusB n a b) k =
      (if k.val = a then 1 else 0) + (if k.val = b then 1 else 0) := by
  have hsum : rootPlusB n a b = rootMinusB n a b + (2 : ℤ) • rootOneB n b := by
    funext i; unfold rootPlusB rootMinusB rootOneB
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> omega
  have hlin : vecB n (rootMinusB n a b + (2 : ℤ) • rootOneB n b) k =
      vecB n (rootMinusB n a b) k + 2 * vecB n (rootOneB n b) k := by
    simp only [vecB, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hsum, hlin, vecB_rootMinusB n hab hbn k, vecB_rootOneB n hbn k]
  split_ifs <;> omega

theorem vecB_normSq_rootMinusB (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) :
    ∑ m : Fin n, vecB n (rootMinusB n a b) m ^ 2 = 2 := by
  simp_rw [vecB_rootMinusB n hab hbn]
  have h1 : ∀ m : Fin n,
      ((if m.val = a then (1 : ℤ) else 0) - (if m.val = b then 1 else 0)) ^ 2 =
      (if m.val = a then 1 else 0) + (if m.val = b then 1 else 0) :=
    fun m => by split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib]
  have hs : ∀ u : ℕ, u < n → ∑ m : Fin n, (if m.val = u then (1 : ℤ) else 0) = 1 := by
    intro u hu
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp
    · intro m _ hm; simp [show m.val ≠ u from fun h => hm (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs a (by omega), hs b hbn]; norm_num

theorem vecB_normSq_rootPlusB (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) :
    ∑ m : Fin n, vecB n (rootPlusB n a b) m ^ 2 = 2 := by
  simp_rw [vecB_rootPlusB n hab hbn]
  have h1 : ∀ m : Fin n,
      ((if m.val = a then (1 : ℤ) else 0) + (if m.val = b then 1 else 0)) ^ 2 =
      (if m.val = a then 1 else 0) + (if m.val = b then 1 else 0) :=
    fun m => by split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib]
  have hs : ∀ u : ℕ, u < n → ∑ m : Fin n, (if m.val = u then (1 : ℤ) else 0) = 1 := by
    intro u hu
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp
    · intro m _ hm; simp [show m.val ≠ u from fun h => hm (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs a (by omega), hs b hbn]; norm_num

theorem vecB_normSq_rootOneB (n : ℕ) {a : ℕ} (han : a < n) :
    ∑ m : Fin n, vecB n (rootOneB n a) m ^ 2 = 1 := by
  simp_rw [vecB_rootOneB n han]
  rw [Finset.sum_eq_single ⟨a, han⟩]
  · simp
  · intro m _ hm; simp [show m.val ≠ a from fun h => hm (Fin.ext h)]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem corootB_rootMinusB (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) (k : Fin n) :
    corootB n (rootMinusB n a b) k = rootMinusB n a b k := by
  unfold corootB; rw [vecB_normSq_rootMinusB n hab hbn]
  unfold symB rootMinusB; split_ifs <;> omega

theorem corootB_rootPlusB (n : ℕ) {a b : ℕ} (hab : a < b) (hbn : b < n) (k : Fin n) :
    corootB n (rootPlusB n a b) k =
      if k.val < a then 0 else if k.val < b then 1 else if k.val + 1 < n then 2 else 1 := by
  unfold corootB; rw [vecB_normSq_rootPlusB n hab hbn]
  unfold symB rootPlusB; split_ifs <;> omega

theorem corootB_rootOneB (n : ℕ) {a : ℕ} (han : a < n) (k : Fin n) :
    corootB n (rootOneB n a) k =
      if k.val < a then 0 else if k.val + 1 < n then 2 else 1 := by
  unfold corootB; rw [vecB_normSq_rootOneB n han]
  unfold symB rootOneB; split_ifs <;> omega

/-- Positive roots of `B_n`. -/
def posRootsB (n : ℕ) : Finset (Fin n → ℤ) :=
  (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val)).image
    (fun p => rootMinusB n p.1.val p.2.val)) ∪
  (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val)).image
    (fun p => rootPlusB n p.1.val p.2.val)) ∪
  ((Finset.univ : Finset (Fin n)).image (fun a => rootOneB n a.val))

theorem mem_posRootsB (n : ℕ) (x : Fin n → ℤ) :
    x ∈ posRootsB n ↔
      (∃ a b : ℕ, a < b ∧ b < n ∧ x = rootMinusB n a b) ∨
      (∃ a b : ℕ, a < b ∧ b < n ∧ x = rootPlusB n a b) ∨
      (∃ a : ℕ, a < n ∧ x = rootOneB n a) := by
  unfold posRootsB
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

/-- Kostant cascade of `B_n`: `{e_{2j} ± e_{2j+1} | j < n/2}` plus `{e_{n-1}}` if `n` is odd. -/
def cascadeB (n : ℕ) : Finset (Fin n → ℤ) :=
  ((Finset.range (n / 2)).image (fun j => rootPlusB n (2 * j) (2 * j + 1))) ∪
  ((Finset.range (n / 2)).image (fun j => rootMinusB n (2 * j) (2 * j + 1))) ∪
  (if n % 2 = 1 then {rootOneB n (n - 1)} else ∅)

private theorem unitVec_eq_B (n : ℕ) (i : Fin n) :
    unitVec i = if i.val + 1 < n then rootMinusB n i.val (i.val + 1) else rootOneB n (n - 1) := by
  funext k
  by_cases hi : i.val + 1 < n
  · rw [ite_eq_left hi]
    unfold unitVec rootMinusB
    by_cases hki : k = i
    · subst hki; simp
    · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      rw [ite_eq_right hki, ite_eq_right (by omega)]
  · rw [ite_eq_right hi]
    unfold unitVec rootOneB
    have hlt := i.isLt; have hkt := k.isLt
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl, ite_eq_right (by omega)]
    · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      rw [ite_eq_right hki, ite_eq_left (by omega)]

private theorem covecB_corootB_rel (n : ℕ) {x : Fin n → ℤ} (hx : x ∈ posRootsB n) :
    (∑ m : Fin n, vecB n x m ^ 2 = 2 ∧ ∀ k, covecB n (corootB n x) k = vecB n x k) ∨
    (∑ m : Fin n, vecB n x m ^ 2 = 1 ∧ ∀ k, covecB n (corootB n x) k = 2 * vecB n x k) := by
  rcases (mem_posRootsB n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
  · left
    refine ⟨vecB_normSq_rootMinusB n hab hbn, fun k => ?_⟩
    have h2 : 2 * covecB n (corootB n (rootMinusB n a b)) k = 2 * vecB n (rootMinusB n a b) k := by
      unfold covecB vecB
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [corootB_rootMinusB n hab hbn i]
      have h := two_mul_embedB n i k
      calc
        2 * (rootMinusB n a b i * corootEmbedB n i k)
          = rootMinusB n a b i * (symB n i * corootEmbedB n i k) := by
            unfold rootMinusB symB
            by_cases h1 : a ≤ i.val ∧ i.val < b
            · rw [ite_eq_left h1, ite_eq_left (by omega)]; ring
            · rw [ite_eq_right h1]; ring
        _ = rootMinusB n a b i * (2 * embedB n i k) := by rw [← h]
        _ = 2 * (rootMinusB n a b i * embedB n i k) := by ring
    omega
  · left
    refine ⟨vecB_normSq_rootPlusB n hab hbn, fun k => ?_⟩
    have h2 : 2 * covecB n (corootB n (rootPlusB n a b)) k = 2 * vecB n (rootPlusB n a b) k := by
      unfold covecB vecB
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [corootB_rootPlusB n hab hbn i]
      have h := two_mul_embedB n i k
      calc
        2 * ((if i.val < a then (0 : ℤ) else if i.val < b then 1 else if i.val + 1 < n then 2 else 1) *
            corootEmbedB n i k)
          = rootPlusB n a b i * (symB n i * corootEmbedB n i k) := by
            unfold rootPlusB symB
            by_cases h1 : i.val < a
            · simp only [h1, ↓reduceIte]; ring
            · by_cases h2 : i.val < b
              · have h3 : i.val + 1 < n := by omega
                simp only [h1, h2, h3, ↓reduceIte]; ring
              · by_cases h3 : i.val + 1 < n
                · simp only [h1, h2, h3, ↓reduceIte]
                · simp only [h1, h2, h3, ↓reduceIte]
        _ = rootPlusB n a b i * (2 * embedB n i k) := by rw [← h]
        _ = 2 * (rootPlusB n a b i * embedB n i k) := by ring
    omega
  · right
    refine ⟨vecB_normSq_rootOneB n han, fun k => ?_⟩
    unfold covecB vecB
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [corootB_rootOneB n han i]
    have h := two_mul_embedB n i k
    calc
      (if i.val < a then (0 : ℤ) else if i.val + 1 < n then (2 : ℤ) else 1) * corootEmbedB n i k
        = rootOneB n a i * (symB n i * corootEmbedB n i k) := by
          unfold rootOneB symB; split_ifs <;> ring
      _ = rootOneB n a i * (2 * embedB n i k) := by rw [← h]
      _ = 2 * (rootOneB n a i * embedB n i k) := by ring

private theorem covecB_corootB_pair (n : ℕ) {x : Fin n → ℤ} (hx : x ∈ posRootsB n) (k : Fin n) :
    (∑ m : Fin n, vecB n x m ^ 2) * covecB n (corootB n x) k = 2 * vecB n x k := by
  rcases covecB_corootB_rel n hx with ⟨h2, hr⟩ | ⟨h1, hr⟩
  · rw [h2, hr k]
  · rw [h1, one_mul, hr k]

private theorem cascadeB_valid (n : ℕ) :
    Cascade (cartanB n) (corootB n) (posRootsB n) (cascadeB n) := by
  let S (k : ℕ) : Finset (Fin n → ℤ) :=
    (posRootsB n).filter (fun x => ∀ j : Fin n, j.val < k → vecB n x j = 0)
  let K (j : ℕ) : Finset (Fin n → ℤ) :=
    (((Finset.range (n / 2)).filter (fun t => j ≤ t)).image
      (fun t => rootPlusB n (2 * t) (2 * t + 1))) ∪
    (((Finset.range (n / 2)).filter (fun t => j ≤ t)).image
      (fun t => rootMinusB n (2 * t) (2 * t + 1))) ∪
    (if n % 2 = 1 then {rootOneB n (n - 1)} else ∅)
  have hS0 : S 0 = posRootsB n := by ext x; simp [S]
  have hK0 : K 0 = cascadeB n := by ext x; simp [K, cascadeB]
  have hnn : ∀ x ∈ posRootsB n, ∀ i : Fin n, 0 ≤ x i := by
    intro x hx i
    rcases (mem_posRootsB n x).mp hx with ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, rfl⟩ | ⟨a, -, rfl⟩
    · unfold rootMinusB; split_ifs <;> omega
    · unfold rootPlusB; split_ifs <;> omega
    · unfold rootOneB; split_ifs <;> omega
  have aux : ∀ d : ℕ, ∀ j : ℕ, 2 * j + d = n → Cascade (cartanB n) (corootB n) (S (2 * j)) (K j) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hj
      match d with
      | 0 =>
        have hSe : S (2 * j) = ∅ := by
          ext x; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hx, hz⟩
          have h0 : x = 0 := vecB_injective n (funext fun k => (hz k (by omega)).trans (by simp [vecB]))
          rcases (mem_posRootsB n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
          · have := congrFun h0 ⟨a, by omega⟩; simp [rootMinusB, hab] at this
          · have := congrFun h0 ⟨a, by omega⟩; dsimp only [rootPlusB, Pi.zero_apply] at this; split_ifs at this <;> omega
          · have := congrFun h0 ⟨a, han⟩; dsimp only [rootOneB, Pi.zero_apply] at this; split_ifs at this <;> omega
        have hKe : K j = ∅ := by
          have hev : n % 2 ≠ 1 := by omega
          ext x
          simp only [K, hev, ↓reduceIte, Finset.union_empty, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro (⟨t, ⟨ht1, ht2⟩, -⟩ | ⟨t, ⟨ht1, ht2⟩, -⟩) <;> omega
        rw [hSe, hKe]; exact .empty
      | 1 =>
        have hodd : n % 2 = 1 := by omega
        have hn1 : 2 * j = n - 1 := by omega
        have hlt : n - 1 < n := by omega
        let r := rootOneB n (n - 1)
        have hS1 : S (2 * j) = {r} := by
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hz⟩
            rcases (mem_posRootsB n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
            · exfalso
              have := hz ⟨a, by omega⟩ (by dsimp only; omega)
              rw [vecB_rootMinusB n hab hbn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
            · exfalso
              have := hz ⟨a, by omega⟩ (by dsimp only; omega)
              rw [vecB_rootPlusB n hab hbn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
            · have ha : a = n - 1 := by
                by_contra hne
                have := hz ⟨a, han⟩ (by dsimp only; omega)
                rw [vecB_rootOneB n han ⟨a, han⟩] at this; simp at this
              subst ha; rfl
          · rintro rfl
            refine ⟨(mem_posRootsB n r).mpr (Or.inr (Or.inr ⟨n - 1, hlt, rfl⟩)), fun m hm => ?_⟩
            rw [vecB_rootOneB n hlt m, ite_eq_right (by omega)]
        have hK1 : K j = {r} := by
          ext x
          simp only [K, hodd, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ((⟨t, ⟨ht1, ht2⟩, -⟩ | ⟨t, ⟨ht1, ht2⟩, -⟩) | rfl)
            · omega
            · omega
            · rfl
          · rintro rfl; exact Or.inr rfl
        have hhigh : Highest {r} r :=
          highest_of_coord_max (fun x hx => by
            rw [Finset.mem_singleton.mp hx]
            exact hnn r ((mem_posRootsB n r).mpr (Or.inr (Or.inr ⟨n - 1, hlt, rfl⟩))))
            (Finset.mem_singleton_self r) (fun b hb _ => Finset.mem_singleton.mp hb)
        have hfilt : ({r} : Finset (Fin n → ℤ)).filter
            (fun b => cartanPair (cartanB n) b (corootB n r) = 0) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hp⟩
          rw [cartanPair_eq_dotB] at hp
          have hrel := covecB_corootB_pair n ((mem_posRootsB n r).mpr (Or.inr (Or.inr ⟨n - 1, hlt, rfl⟩)))
          have hsum : ∑ m : Fin n, vecB n r m * covecB n (corootB n r) m = 2 := by
            have h1 : ∀ m : Fin n, covecB n (corootB n r) m = 2 * vecB n r m := fun m => by
              have hm := hrel m
              rw [vecB_normSq_rootOneB n hlt, one_mul] at hm
              exact hm
            simp_rw [h1]
            have : ∑ m : Fin n, vecB n r m * (2 * vecB n r m) = 2 * ∑ m : Fin n, vecB n r m ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [this, vecB_normSq_rootOneB n hlt]; ring
          omega
        rw [hS1, hK1, show ({r} : Finset (Fin n → ℤ)) = insert r ∅ from rfl]
        refine Cascade.step hhigh ?_
        change Cascade (cartanB n) (corootB n) (({r} : Finset (Fin n → ℤ)).filter _) ∅
        rw [hfilt]; exact .empty
      | d' + 2 =>
        have h2j : 2 * j + 1 < n := by omega
        let rp := rootPlusB n (2 * j) (2 * j + 1)
        let rm := rootMinusB n (2 * j) (2 * j + 1)
        have hrpP : rp ∈ posRootsB n :=
          (mem_posRootsB n rp).mpr (Or.inr (Or.inl ⟨2 * j, 2 * j + 1, by omega, h2j, rfl⟩))
        have hrmP : rm ∈ posRootsB n :=
          (mem_posRootsB n rm).mpr (Or.inl ⟨2 * j, 2 * j + 1, by omega, h2j, rfl⟩)
        have hrpS : rp ∈ S (2 * j) := Finset.mem_filter.mpr ⟨hrpP, fun m hm => by
          rw [vecB_rootPlusB n (by omega) h2j m]; split_ifs <;> omega⟩
        have hhigh_p : Highest (S (2 * j)) rp := by
          apply highest_of_coord_max (fun x hx => hnn x (Finset.mem_filter.mp hx).1) hrpS
          intro b hb hle
          obtain ⟨hbP, hbz⟩ := Finset.mem_filter.mp hb
          rcases (mem_posRootsB n b).mp hbP with ⟨a, c, hac, hcn, rfl⟩ | ⟨a, c, hac, hcn, rfl⟩ | ⟨a, han, rfl⟩
          · exfalso
            have hlast := hle ⟨n - 1, by omega⟩
            unfold rp rootPlusB rootMinusB at hlast; dsimp only at hlast; split_ifs at hlast <;> omega
          · have ha_ge : 2 * j ≤ a := by
              by_contra hlt
              have := hbz ⟨a, by omega⟩ (by dsimp only; omega)
              rw [vecB_rootPlusB n hac hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
            have ha_le : a ≤ 2 * j := by
              by_contra hlt
              have := hle ⟨2 * j, by omega⟩
              unfold rp rootPlusB at this; dsimp only at this; split_ifs at this <;> omega
            have ha_eq : a = 2 * j := by omega
            have hc_eq : c = 2 * j + 1 := by
              by_contra hne
              have := hle ⟨2 * j + 1, h2j⟩
              unfold rp rootPlusB at this; dsimp only at this; split_ifs at this <;> omega
            subst ha_eq hc_eq; rfl
          · exfalso
            have hlast := hle ⟨n - 1, by omega⟩
            unfold rp rootPlusB rootOneB at hlast; dsimp only at hlast; split_ifs at hlast <;> omega
        have hpair_rp : ∀ x : Fin n → ℤ,
            cartanPair (cartanB n) x (corootB n rp) =
              vecB n x ⟨2 * j, by omega⟩ + vecB n x ⟨2 * j + 1, h2j⟩ := by
          intro x
          rw [cartanPair_eq_dotB]
          have hcov : ∀ m : Fin n, covecB n (corootB n rp) m =
              (if m.val = 2 * j then 1 else 0) + (if m.val = 2 * j + 1 then 1 else 0) := by
            intro m
            have hm := covecB_corootB_pair n hrpP m
            rw [vecB_normSq_rootPlusB n (by omega) h2j, vecB_rootPlusB n (by omega) h2j m] at hm
            omega
          simp_rw [hcov, mul_add, Finset.sum_add_distrib]
          have hs : ∀ p : Fin n, ∑ m : Fin n, vecB n x m * (if m.val = p.val then (1 : ℤ) else 0) = vecB n x p := by
            intro p
            rw [Finset.sum_eq_single p]
            · simp
            · intro m _ hm; simp [show m.val ≠ p.val from fun hv => hm (Fin.ext hv)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs ⟨2 * j, by omega⟩, hs ⟨2 * j + 1, h2j⟩]
        have hfilt1 : (S (2 * j)).filter (fun b => cartanPair (cartanB n) b (corootB n rp) = 0) =
            insert rm (S (2 * j + 2)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, S, hpair_rp]
          constructor
          · rintro ⟨⟨hxP, hxz⟩, hsum0⟩
            rcases (mem_posRootsB n x).mp hxP with ⟨a, c, hac, hcn, rfl⟩ | ⟨a, c, hac, hcn, rfl⟩ | ⟨a, han, rfl⟩
            · have ha_ge : 2 * j ≤ a := by
                by_contra hlt
                have := hxz ⟨a, by omega⟩ (by dsimp only; omega)
                rw [vecB_rootMinusB n hac hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
              rw [vecB_rootMinusB n hac hcn ⟨2 * j, by omega⟩,
                vecB_rootMinusB n hac hcn ⟨2 * j + 1, h2j⟩] at hsum0
              dsimp only at hsum0
              by_cases ha : a = 2 * j
              · left
                have hc : c = 2 * j + 1 := by split_ifs at hsum0 <;> omega
                subst ha hc; rfl
              · right
                have ha2 : 2 * j + 2 ≤ a := by split_ifs at hsum0 <;> omega
                refine ⟨hxP, fun m hm => ?_⟩
                rw [vecB_rootMinusB n hac hcn m]; split_ifs <;> omega
            · right
              have ha_ge : 2 * j ≤ a := by
                by_contra hlt
                have := hxz ⟨a, by omega⟩ (by dsimp only; omega)
                rw [vecB_rootPlusB n hac hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
              rw [vecB_rootPlusB n hac hcn ⟨2 * j, by omega⟩,
                vecB_rootPlusB n hac hcn ⟨2 * j + 1, h2j⟩] at hsum0
              dsimp only at hsum0
              have ha2 : 2 * j + 2 ≤ a := by split_ifs at hsum0 <;> omega
              refine ⟨hxP, fun m hm => ?_⟩
              rw [vecB_rootPlusB n hac hcn m]; split_ifs <;> omega
            · right
              have ha_ge : 2 * j ≤ a := by
                by_contra hlt
                have := hxz ⟨a, han⟩ (by dsimp only; omega)
                rw [vecB_rootOneB n han ⟨a, han⟩] at this; simp at this
              rw [vecB_rootOneB n han ⟨2 * j, by omega⟩, vecB_rootOneB n han ⟨2 * j + 1, h2j⟩] at hsum0
              dsimp only at hsum0
              have ha2 : 2 * j + 2 ≤ a := by split_ifs at hsum0 <;> omega
              refine ⟨hxP, fun m hm => ?_⟩
              rw [vecB_rootOneB n han m]; split_ifs <;> omega
          · rintro (rfl | ⟨hxP, hxz⟩)
            · refine ⟨⟨hrmP, fun m hm => ?_⟩, ?_⟩
              · rw [vecB_rootMinusB n (by omega) h2j m]; split_ifs <;> omega
              · rw [vecB_rootMinusB n (by omega) h2j ⟨2 * j, by omega⟩,
                  vecB_rootMinusB n (by omega) h2j ⟨2 * j + 1, h2j⟩]; dsimp only; split_ifs <;> omega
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
              have hrmk : rm ⟨2 * j, by omega⟩ = 1 := by unfold rm rootMinusB; simp
              rw [hrmk] at hbk
              rcases (mem_posRootsB n b).mp hbP with ⟨a, c, hac, hcn, rfl⟩ | ⟨a, c, hac, hcn, rfl⟩ | ⟨a, han, rfl⟩
              · have ha2 : 2 * j + 2 ≤ a := by
                  by_contra hlt
                  have := hbz ⟨a, by omega⟩ (by dsimp only; omega)
                  rw [vecB_rootMinusB n hac hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
                unfold rootMinusB at hbk; dsimp only at hbk; split_ifs at hbk <;> omega
              · have ha2 : 2 * j + 2 ≤ a := by
                  by_contra hlt
                  have := hbz ⟨a, by omega⟩ (by dsimp only; omega)
                  rw [vecB_rootPlusB n hac hcn ⟨a, by omega⟩] at this; dsimp only at this; split_ifs at this <;> omega
                unfold rootPlusB at hbk; dsimp only at hbk; split_ifs at hbk <;> omega
              · have ha2 : 2 * j + 2 ≤ a := by
                  by_contra hlt
                  have := hbz ⟨a, han⟩ (by dsimp only; omega)
                  rw [vecB_rootOneB n han ⟨a, han⟩] at this; simp at this
                unfold rootOneB at hbk; dsimp only at hbk; split_ifs at hbk <;> omega
        have hpair_rm : ∀ x : Fin n → ℤ,
            cartanPair (cartanB n) x (corootB n rm) =
              vecB n x ⟨2 * j, by omega⟩ - vecB n x ⟨2 * j + 1, h2j⟩ := by
          intro x
          rw [cartanPair_eq_dotB]
          have hcov : ∀ m : Fin n, covecB n (corootB n rm) m =
              (if m.val = 2 * j then 1 else 0) - (if m.val = 2 * j + 1 then 1 else 0) := by
            intro m
            have hm := covecB_corootB_pair n hrmP m
            rw [vecB_normSq_rootMinusB n (by omega) h2j, vecB_rootMinusB n (by omega) h2j m] at hm
            omega
          simp_rw [hcov, mul_sub, Finset.sum_sub_distrib]
          have hs : ∀ p : Fin n, ∑ m : Fin n, vecB n x m * (if m.val = p.val then (1 : ℤ) else 0) = vecB n x p := by
            intro p
            rw [Finset.sum_eq_single p]
            · simp
            · intro m _ hm; simp [show m.val ≠ p.val from fun hv => hm (Fin.ext hv)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs ⟨2 * j, by omega⟩, hs ⟨2 * j + 1, h2j⟩]
        have hfilt2 : (insert rm (S (2 * j + 2))).filter
            (fun b => cartanPair (cartanB n) b (corootB n rm) = 0) = S (2 * j + 2) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, hpair_rm]
          constructor
          · rintro ⟨rfl | hxS, hp⟩
            · exfalso
              rw [vecB_rootMinusB n (by omega) h2j ⟨2 * j, by omega⟩,
                vecB_rootMinusB n (by omega) h2j ⟨2 * j + 1, h2j⟩] at hp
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
          · rintro ((⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩) | hodd)
            · by_cases htj : t = j
              · left; subst htj; rfl
              · right; right; exact Or.inl (Or.inl ⟨t, ⟨ht1, by omega⟩, rfl⟩)
            · by_cases htj : t = j
              · right; left; subst htj; rfl
              · right; right; exact Or.inl (Or.inr ⟨t, ⟨ht1, by omega⟩, rfl⟩)
            · exact Or.inr (Or.inr (Or.inr hodd))
          · rintro (rfl | rfl | ((⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩) | hodd))
            · exact Or.inl (Or.inl ⟨j, ⟨by omega, le_rfl⟩, rfl⟩)
            · exact Or.inl (Or.inr ⟨j, ⟨by omega, le_rfl⟩, rfl⟩)
            · exact Or.inl (Or.inl ⟨t, ⟨ht1, by omega⟩, rfl⟩)
            · exact Or.inl (Or.inr ⟨t, ⟨ht1, by omega⟩, rfl⟩)
            · exact Or.inr hodd
        rw [hKins]
        refine Cascade.step hhigh_p ?_
        rw [hfilt1]
        refine Cascade.step hhigh_m ?_
        rw [hfilt2]
        have hrec := ih d' (by omega) (j + 1) (by omega)
        rwa [show 2 * (j + 1) = 2 * j + 2 by omega] at hrec
  rw [← hS0, ← hK0]
  exact aux n 0 (by omega)

/-- The `B_n` Cartan root system (for `n ≥ 2`). -/
def typeB (n : ℕ) : CartanSystem n where
  C := cartanB n
  diag := cartanB_diag n
  sym := symB n
  sym_pos i := by unfold symB; split_ifs <;> omega
  sym_eq i j := by
    rw [← embedB_dot, ← embedB_dot]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  pos_def := by
    refine posDef_of_embed (fun i k => 2 * embedB n i k) 2 (by omega) ?_ ?_
    · intro i j
      have h := embedB_dot n i j
      calc
        ∑ k : Fin n, (2 * embedB n i k) * (2 * embedB n j k)
          = 2 * (2 * ∑ k : Fin n, embedB n i k * embedB n j k) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = 2 * (cartanB n i j * symB n j) := by rw [h]
    · intro x hx
      apply vecB_injective n
      funext k
      have hk := hx k
      have h2 : ∑ i : Fin n, x i * (2 * embedB n i k) = 2 * vecB n x k := by
        unfold vecB; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2] at hk
      have h0 : vecB n 0 k = 0 := by simp [vecB]
      omega
  posRoots := posRootsB n
  coroot := corootB n
  simple_mem i := by
    rw [unitVec_eq_B n i, mem_posRootsB]
    split_ifs with h
    · exact Or.inl ⟨i.val, i.val + 1, by omega, h, rfl⟩
    · exact Or.inr (Or.inr ⟨n - 1, by omega, rfl⟩)
  simple_coroot i := by
    apply covecB_injective n
    funext k
    rw [covecB_unitVec]
    have hmem : unitVec i ∈ posRootsB n := by
      rw [unitVec_eq_B n i, mem_posRootsB]
      split_ifs with h
      · exact Or.inl ⟨i.val, i.val + 1, by omega, h, rfl⟩
      · exact Or.inr (Or.inr ⟨n - 1, by omega, rfl⟩)
    rcases covecB_corootB_rel n hmem with ⟨hn2, hrel⟩ | ⟨hn1, hrel⟩
    · rw [hrel, vecB_unitVec]
      have hi : i.val + 1 < n := by
        by_contra h
        have hv : ∑ m : Fin n, vecB n (unitVec i) m ^ 2 = 1 := by
          rw [unitVec_eq_B n i, ite_eq_right h]
          exact vecB_normSq_rootOneB n (by omega)
        omega
      unfold embedB corootEmbedB; simp [hi]
    · rw [hrel, vecB_unitVec]
      have hi : ¬(i.val + 1 < n) := by
        intro h
        have hv : ∑ m : Fin n, vecB n (unitVec i) m ^ 2 = 2 := by
          rw [unitVec_eq_B n i, ite_eq_left h]
          exact vecB_normSq_rootMinusB n (by omega) h
        omega
      unfold embedB corootEmbedB
      simp only [hi, ↓reduceIte]
      split_ifs <;> ring
  pos_nonneg x hx i := by
    rcases (mem_posRootsB n x).mp hx with ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, rfl⟩ | ⟨a, -, rfl⟩
    · unfold rootMinusB; split_ifs <;> omega
    · unfold rootPlusB; split_ifs <;> omega
    · unfold rootOneB; split_ifs <;> omega
  pos_nonzero x hx := by
    rcases (mem_posRootsB n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
    · intro h; have := congrFun h ⟨a, by omega⟩; simp [rootMinusB, hab] at this
    · intro h; have := congrFun h ⟨a, by omega⟩; dsimp only [rootPlusB, Pi.zero_apply] at this; split_ifs at this <;> omega
    · intro h; have := congrFun h ⟨a, han⟩; dsimp only [rootOneB, Pi.zero_apply] at this; split_ifs at this <;> omega
  simple_refl_closed i x hx hne := by
    have hvec : ∀ k : Fin n, vecB n (simpleRefl (cartanB n) i x) k =
        vecB n x k - (∑ m : Fin n, vecB n x m * corootEmbedB n i m) * embedB n i k := by
      intro k
      unfold simpleRefl
      rw [cartanPair_eq_dotB]
      simp_rw [covecB_unitVec]
      unfold vecB
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      rw [show (∑ j : Fin n, unitVec i j * embedB n j k) = embedB n i k from vecB_unitVec n i k]
    have hdot_le : ∀ (u : Fin n → ℤ),
        ∑ m : Fin n, u m * corootEmbedB n i m =
        if h : i.val + 1 < n then u i - u ⟨i.val + 1, h⟩ else 2 * u ⟨n - 1, by omega⟩ := by
      intro u
      unfold corootEmbedB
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
        · simp [mul_comm]
        · intro m _ hm; simp [show m.val ≠ n - 1 from fun hv => hm (Fin.ext hv)]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hact_lt : ∀ (hi : i.val + 1 < n) (k : Fin n),
        vecB n (simpleRefl (cartanB n) i x) k =
          vecB n x ⟨swapNatB i.val k.val, swapNatB_lt hi k⟩ := by
      intro hi k
      rw [hvec k, hdot_le, dite_eq_left hi]
      unfold embedB
      rw [ite_eq_left hi]
      by_cases hk1 : k.val = i.val
      · have hk2 : k.val ≠ i.val + 1 := by omega
        have hkeq : k = i := Fin.ext hk1
        have hsw : (⟨swapNatB i.val k.val, swapNatB_lt hi k⟩ : Fin n) =
            ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp only; unfold swapNatB; rw [ite_eq_left hk1])
        rw [ite_eq_left hk1, ite_eq_right hk2, hsw, hkeq]; ring
      · by_cases hk2 : k.val = i.val + 1
        · have hkeq : k = ⟨i.val + 1, hi⟩ := Fin.ext hk2
          have hsw : (⟨swapNatB i.val k.val, swapNatB_lt hi k⟩ : Fin n) = i :=
            Fin.ext (by dsimp only; unfold swapNatB; rw [ite_eq_right hk1, ite_eq_left hk2])
          rw [ite_eq_right hk1, ite_eq_left hk2, hsw, hkeq]; ring
        · have hsw : (⟨swapNatB i.val k.val, swapNatB_lt hi k⟩ : Fin n) = k :=
            Fin.ext (by dsimp only; unfold swapNatB; rw [ite_eq_right hk1, ite_eq_right hk2])
          rw [ite_eq_right hk1, ite_eq_right hk2, hsw]; ring
    have hact_last : ¬(i.val + 1 < n) → ∀ k : Fin n,
        vecB n (simpleRefl (cartanB n) i x) k =
          if k.val = n - 1 then -vecB n x k else vecB n x k := by
      intro hi k
      rw [hvec k, hdot_le, dite_eq_right hi]
      unfold embedB
      rw [ite_eq_right hi]
      by_cases hk : k.val = n - 1
      · rw [ite_eq_left hk, ite_eq_left hk, show k = ⟨n - 1, by omega⟩ from Fin.ext hk]; ring
      · rw [ite_eq_right hk, ite_eq_right hk]; ring
    rw [mem_posRootsB]
    rcases (mem_posRootsB n x).mp hx with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩ | ⟨a, han, rfl⟩
    · by_cases hi : i.val + 1 < n
      · have hnotboth : ¬(a = i.val ∧ b = i.val + 1) := by
          rintro ⟨rfl, rfl⟩
          exact hne (by rw [unitVec_eq_B n i, ite_eq_left hi])
        have hlt : swapNatB i.val a < swapNatB i.val b := by unfold swapNatB; split_ifs <;> omega
        have hbn' : swapNatB i.val b < n := by unfold swapNatB; split_ifs <;> omega
        refine Or.inl ⟨swapNatB i.val a, swapNatB i.val b, hlt, hbn', vecB_injective n (funext fun k => ?_)⟩
        rw [hact_lt hi k, vecB_rootMinusB n hab hbn, vecB_rootMinusB n hlt hbn' k]
        dsimp only; simp only [← swapNatB_eq_iff]
      · by_cases hbn1 : b = n - 1
        · refine Or.inr (Or.inl ⟨a, n - 1, by omega, by omega, vecB_injective n (funext fun k => ?_)⟩)
          rw [hact_last hi k, vecB_rootMinusB n hab hbn k, vecB_rootPlusB n (by omega) (by omega) k]
          split_ifs <;> omega
        · refine Or.inl ⟨a, b, hab, hbn, vecB_injective n (funext fun k => ?_)⟩
          rw [hact_last hi k, vecB_rootMinusB n hab hbn k]
          split_ifs <;> omega
    · by_cases hi : i.val + 1 < n
      · by_cases hlt : swapNatB i.val a < swapNatB i.val b
        · have hbn' : swapNatB i.val b < n := by unfold swapNatB; split_ifs <;> omega
          refine Or.inr (Or.inl ⟨swapNatB i.val a, swapNatB i.val b, hlt, hbn',
            vecB_injective n (funext fun k => ?_)⟩)
          rw [hact_lt hi k, vecB_rootPlusB n hab hbn, vecB_rootPlusB n hlt hbn' k]
          dsimp only; simp only [← swapNatB_eq_iff]
        · have hlt' : swapNatB i.val b < swapNatB i.val a := by unfold swapNatB at hlt ⊢; split_ifs at hlt ⊢ <;> omega
          have han' : swapNatB i.val a < n := by unfold swapNatB; split_ifs <;> omega
          refine Or.inr (Or.inl ⟨swapNatB i.val b, swapNatB i.val a, hlt', han',
            vecB_injective n (funext fun k => ?_)⟩)
          rw [hact_lt hi k, vecB_rootPlusB n hab hbn, vecB_rootPlusB n hlt' han' k]
          dsimp only; simp only [← swapNatB_eq_iff]; ring
      · by_cases hbn1 : b = n - 1
        · refine Or.inl ⟨a, n - 1, by omega, by omega, vecB_injective n (funext fun k => ?_)⟩
          rw [hact_last hi k, vecB_rootPlusB n hab hbn k, vecB_rootMinusB n (by omega) (by omega) k]
          split_ifs <;> omega
        · refine Or.inr (Or.inl ⟨a, b, hab, hbn, vecB_injective n (funext fun k => ?_)⟩)
          rw [hact_last hi k, vecB_rootPlusB n hab hbn k]
          split_ifs <;> omega
    · by_cases hi : i.val + 1 < n
      · have han' : swapNatB i.val a < n := by unfold swapNatB; split_ifs <;> omega
        refine Or.inr (Or.inr ⟨swapNatB i.val a, han', vecB_injective n (funext fun k => ?_)⟩)
        rw [hact_lt hi k, vecB_rootOneB n han, vecB_rootOneB n han' k]
        dsimp only; simp only [← swapNatB_eq_iff]
      · have hne' : a ≠ n - 1 := by
          intro ha; subst ha
          exact hne (by rw [unitVec_eq_B n i, ite_eq_right hi])
        refine Or.inr (Or.inr ⟨a, han, vecB_injective n (funext fun k => ?_)⟩)
        rw [hact_last hi k, vecB_rootOneB n han k]
        split_ifs <;> omega
  coroot_simple_refl i x hx _ := by
    let p : ℤ := cartanPair (cartanB n) x (unitVec i)
    let N : ℤ := ∑ m : Fin n, vecB n x m ^ 2
    have hvec_sr : ∀ m : Fin n, vecB n (simpleRefl (cartanB n) i x) m =
        vecB n x m - p * embedB n i m := by
      intro m
      unfold simpleRefl vecB
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      rw [show (∑ j : Fin n, unitVec i j * embedB n j m) = embedB n i m from vecB_unitVec n i m]
    have hdot_e : 2 * ∑ m : Fin n, vecB n x m * embedB n i m = symB n i * p := by
      have hp : p = ∑ m : Fin n, vecB n x m * corootEmbedB n i m := by
        unfold p; rw [cartanPair_eq_dotB]; simp_rw [covecB_unitVec]
      rw [hp, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h := two_mul_embedB n i m
      calc
        2 * (vecB n x m * embedB n i m) = vecB n x m * (2 * embedB n i m) := by ring
        _ = vecB n x m * (symB n i * corootEmbedB n i m) := by rw [h]
        _ = symB n i * (vecB n x m * corootEmbedB n i m) := by ring
    have he_sq : ∑ m : Fin n, embedB n i m ^ 2 = symB n i := by
      have h := embedB_dot n i i
      rw [cartanB_diag] at h
      have h' : 2 * ∑ m : Fin n, embedB n i m ^ 2 = 2 * symB n i := by
        simpa only [sq] using h
      omega
    have hnorm : ∑ m : Fin n, vecB n (simpleRefl (cartanB n) i x) m ^ 2 = N := by
      simp_rw [hvec_sr]
      have hexp : ∀ m : Fin n, (vecB n x m - p * embedB n i m) ^ 2 =
          vecB n x m ^ 2 - p * (2 * (vecB n x m * embedB n i m)) + p ^ 2 * embedB n i m ^ 2 :=
        fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hdot_e, he_sq]
      change N - p * (symB n i * p) + p ^ 2 * symB n i = N
      ring
    have hNpos : 0 < N := by
      rcases covecB_corootB_rel n hx with ⟨h2, _⟩ | ⟨h1, _⟩ <;>
        (change 0 < ∑ m : Fin n, vecB n x m ^ 2; omega)
    have hq : N * cartanPair (cartanB n) (unitVec i) (corootB n x) = symB n i * p := by
      rw [cartanPair_eq_dotB, Finset.mul_sum]
      calc
        ∑ m : Fin n, N * (vecB n (unitVec i) m * covecB n (corootB n x) m)
          = ∑ m : Fin n, embedB n i m * (N * covecB n (corootB n x) m) := by
            refine Finset.sum_congr rfl fun m _ => ?_; rw [vecB_unitVec]; ring
        _ = ∑ m : Fin n, embedB n i m * (2 * vecB n x m) := by
            refine Finset.sum_congr rfl fun m _ => by rw [covecB_corootB_pair n hx m]
        _ = 2 * ∑ m : Fin n, vecB n x m * embedB n i m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = symB n i * p := hdot_e
    funext k
    unfold corootB simpleCorootRefl
    rw [hnorm]
    unfold simpleRefl
    change (symB n k * (x k - p * unitVec i k)) / N =
      (symB n k * x k) / N - cartanPair (cartanB n) (unitVec i) (corootB n x) * unitVec i k
    by_cases hki : k = i
    · subst hki
      rw [unitVec_self, mul_one, mul_one]
      have hnum : symB n k * (x k - p) =
          symB n k * x k + (-cartanPair (cartanB n) (unitVec k) (corootB n x)) * N := by
        linarith
      rw [hnum, Int.add_mul_ediv_right _ _ hNpos.ne']
      ring
    · rw [unitVec_ne hki, mul_zero, mul_zero, sub_zero, sub_zero]
  cascade := cascadeB n
  cascade_valid := cascadeB_valid n
  opp := Equiv.refl (Fin n)
  opp_involutive _ := rfl
  w₀_simple i := by
    apply vecB_injective n
    funext k
    have hvec_sub : ∀ x y : Fin n → ℤ, vecB n (x - y) k = vecB n x k - vecB n y k := by
      intro x y; simp only [vecB, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hvec_neg : ∀ x : Fin n → ℤ, vecB n (-x) k = -vecB n x k := by
      intro x; simp only [vecB, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hvec_sum : ∀ (S : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Fin n → ℤ),
        vecB n (∑ b ∈ S, f b) k = ∑ b ∈ S, vecB n (f b) k := by
      intro S f; unfold vecB
      simp only [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hvec_smul : ∀ (c : ℤ) (x : Fin n → ℤ), vecB n (c • x) k = c * vecB n x k := by
      intro c x; simp only [vecB, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hdisj1 : Disjoint
        ((Finset.range (n / 2)).image (fun j => rootPlusB n (2 * j) (2 * j + 1)))
        ((Finset.range (n / 2)).image (fun j => rootMinusB n (2 * j) (2 * j + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨j₁, hj₁, rfl⟩ := hx1
      obtain ⟨j₂, hj₂, hEq⟩ := hx2
      have := congrFun hEq ⟨n - 1, by omega⟩
      unfold rootPlusB rootMinusB at this; dsimp only at this; split_ifs at this <;> omega
    have hdisj2 : Disjoint
        (((Finset.range (n / 2)).image (fun j => rootPlusB n (2 * j) (2 * j + 1))) ∪
         ((Finset.range (n / 2)).image (fun j => rootMinusB n (2 * j) (2 * j + 1))))
        (if n % 2 = 1 then {rootOneB n (n - 1)} else ∅) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte, Finset.mem_singleton] at hx2
        subst hx2
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx1
        rcases hx1 with ⟨j, hj, hEq⟩ | ⟨j, hj, hEq⟩
        · have := congrFun hEq ⟨n - 1, by omega⟩
          unfold rootPlusB rootOneB at this; dsimp only at this; split_ifs at this <;> omega
        · have := congrFun hEq ⟨n - 1, by omega⟩
          unfold rootMinusB rootOneB at this; dsimp only at this; split_ifs at this <;> omega
      · simp [hodd] at hx2
    have hinjP : Set.InjOn (fun j => rootPlusB n (2 * j) (2 * j + 1)) (Finset.range (n / 2) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hv := congrFun (congrArg (vecB n) h) ⟨2 * j₁, by omega⟩
      rw [vecB_rootPlusB n (by omega) (by omega), vecB_rootPlusB n (by omega) (by omega)] at hv
      dsimp only at hv; split_ifs at hv <;> omega
    have hinjM : Set.InjOn (fun j => rootMinusB n (2 * j) (2 * j + 1)) (Finset.range (n / 2) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hv := congrFun (congrArg (vecB n) h) ⟨2 * j₁, by omega⟩
      rw [vecB_rootMinusB n (by omega) (by omega), vecB_rootMinusB n (by omega) (by omega)] at hv
      dsimp only at hv; split_ifs at hv <;> omega
    rw [reflectSum, hvec_sub, hvec_sum, hvec_neg, vecB_unitVec, vecB_unitVec]
    unfold cascadeB
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1,
      Finset.sum_image hinjP, Finset.sum_image hinjM]
    simp_rw [hvec_smul]
    have hpair_sum :
        (∑ j ∈ Finset.range (n / 2),
          cartanPair (cartanB n) (unitVec i) (corootB n (rootPlusB n (2 * j) (2 * j + 1))) *
            vecB n (rootPlusB n (2 * j) (2 * j + 1)) k) +
        (∑ j ∈ Finset.range (n / 2),
          cartanPair (cartanB n) (unitVec i) (corootB n (rootMinusB n (2 * j) (2 * j + 1))) *
            vecB n (rootMinusB n (2 * j) (2 * j + 1)) k) =
        if k.val < 2 * (n / 2) then 2 * embedB n i k else 0 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j ∈ Finset.range (n / 2),
          cartanPair (cartanB n) (unitVec i) (corootB n (rootPlusB n (2 * j) (2 * j + 1))) *
            vecB n (rootPlusB n (2 * j) (2 * j + 1)) k +
          cartanPair (cartanB n) (unitVec i) (corootB n (rootMinusB n (2 * j) (2 * j + 1))) *
            vecB n (rootMinusB n (2 * j) (2 * j + 1)) k =
          if k.val = 2 * j ∨ k.val = 2 * j + 1 then 2 * embedB n i k else 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        have h2j : 2 * j + 1 < n := by omega
        have hrpP : rootPlusB n (2 * j) (2 * j + 1) ∈ posRootsB n :=
          (mem_posRootsB n _).mpr (Or.inr (Or.inl ⟨2 * j, 2 * j + 1, by omega, h2j, rfl⟩))
        have hrmP : rootMinusB n (2 * j) (2 * j + 1) ∈ posRootsB n :=
          (mem_posRootsB n _).mpr (Or.inl ⟨2 * j, 2 * j + 1, by omega, h2j, rfl⟩)
        have hpp : cartanPair (cartanB n) (unitVec i) (corootB n (rootPlusB n (2 * j) (2 * j + 1))) =
            embedB n i ⟨2 * j, by omega⟩ + embedB n i ⟨2 * j + 1, h2j⟩ := by
          rw [cartanPair_eq_dotB]
          have hc : ∀ m : Fin n, covecB n (corootB n (rootPlusB n (2 * j) (2 * j + 1))) m =
              (if m.val = 2 * j then 1 else 0) + (if m.val = 2 * j + 1 then 1 else 0) := fun m => by
            have hm := covecB_corootB_pair n hrpP m
            rw [vecB_normSq_rootPlusB n (by omega) h2j, vecB_rootPlusB n (by omega) h2j m] at hm
            omega
          simp_rw [vecB_unitVec, hc, mul_add, Finset.sum_add_distrib]
          have hs : ∀ p : Fin n, ∑ m : Fin n, embedB n i m * (if m.val = p.val then (1 : ℤ) else 0) = embedB n i p := by
            intro p; rw [Finset.sum_eq_single p]; · simp
            · intro m _ hm; simp [show m.val ≠ p.val from fun hv => hm (Fin.ext hv)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs ⟨2 * j, by omega⟩, hs ⟨2 * j + 1, h2j⟩]
        have hpm : cartanPair (cartanB n) (unitVec i) (corootB n (rootMinusB n (2 * j) (2 * j + 1))) =
            embedB n i ⟨2 * j, by omega⟩ - embedB n i ⟨2 * j + 1, h2j⟩ := by
          rw [cartanPair_eq_dotB]
          have hc : ∀ m : Fin n, covecB n (corootB n (rootMinusB n (2 * j) (2 * j + 1))) m =
              (if m.val = 2 * j then 1 else 0) - (if m.val = 2 * j + 1 then 1 else 0) := fun m => by
            have hm := covecB_corootB_pair n hrmP m
            rw [vecB_normSq_rootMinusB n (by omega) h2j, vecB_rootMinusB n (by omega) h2j m] at hm
            omega
          simp_rw [vecB_unitVec, hc, mul_sub, Finset.sum_sub_distrib]
          have hs : ∀ p : Fin n, ∑ m : Fin n, embedB n i m * (if m.val = p.val then (1 : ℤ) else 0) = embedB n i p := by
            intro p; rw [Finset.sum_eq_single p]; · simp
            · intro m _ hm; simp [show m.val ≠ p.val from fun hv => hm (Fin.ext hv)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs ⟨2 * j, by omega⟩, hs ⟨2 * j + 1, h2j⟩]
        rw [hpp, hpm, vecB_rootPlusB n (by omega) h2j k, vecB_rootMinusB n (by omega) h2j k]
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
      by_cases hk : k.val < 2 * (n / 2)
      · rw [ite_eq_left hk, Finset.sum_eq_single (k.val / 2)]
        · rw [ite_eq_left (by omega)]
        · intro j hj hne; rw [ite_eq_right (by omega)]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega)]
    have hodd_sum : (∑ b ∈ (if n % 2 = 1 then ({rootOneB n (n - 1)} : Finset (Fin n → ℤ)) else ∅),
        cartanPair (cartanB n) (unitVec i) (corootB n b) * vecB n b k) =
        if k.val < 2 * (n / 2) then 0 else 2 * embedB n i k := by
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte, Finset.sum_singleton]
        have hlt : n - 1 < n := by omega
        have hroP : rootOneB n (n - 1) ∈ posRootsB n :=
          (mem_posRootsB n _).mpr (Or.inr (Or.inr ⟨n - 1, hlt, rfl⟩))
        have hpo : cartanPair (cartanB n) (unitVec i) (corootB n (rootOneB n (n - 1))) =
            2 * embedB n i ⟨n - 1, hlt⟩ := by
          rw [cartanPair_eq_dotB]
          have hc : ∀ m : Fin n, covecB n (corootB n (rootOneB n (n - 1))) m =
              if m.val = n - 1 then 2 else 0 := fun m => by
            have hm := covecB_corootB_pair n hroP m
            rw [vecB_normSq_rootOneB n hlt, one_mul, vecB_rootOneB n hlt m] at hm
            split_ifs at hm ⊢ <;> omega
          simp_rw [vecB_unitVec, hc]
          rw [Finset.sum_eq_single ⟨n - 1, hlt⟩]
          · simp [mul_comm]
          · intro m _ hm; simp [show m.val ≠ n - 1 from fun hv => hm (Fin.ext hv)]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hpo, vecB_rootOneB n hlt k]
        by_cases hk : k.val < 2 * (n / 2)
        · have : k.val ≠ n - 1 := by omega
          simp [hk, this]
        · have hkeq : k.val = n - 1 := by omega
          have hkf : k = ⟨n - 1, hlt⟩ := Fin.ext hkeq
          rw [ite_eq_left hkeq, ite_eq_right hk, hkf]; ring
      · have hk : k.val < 2 * (n / 2) := by omega
        simp [hodd, hk]
    rw [hpair_sum, hodd_sum]
    dsimp [Equiv.refl]
    split_ifs <;> ring

/-- Fundamental degrees of `B_n`:
* Nonspin nodes (`i.val + 1 < n`): `d(ω_i) = 2 * (i.val / 2 + 1)` (1-indexed: `2 ⌈i/2⌉`).
* Spin node (`i.val + 1 = n`): `d(ω_{n-1}) = (n + 1) / 2` (1-indexed: `⌈n/2⌉`). -/
theorem typeB_fundDegree (n : ℕ) (i : Fin n) :
    (typeB n).fundDegree i =
      if i.val + 1 < n then (2 * (i.val / 2 + 1) : ℤ) else ((n + 1) / 2 : ℤ) := by
  unfold CartanSystem.fundDegree CartanSystem.η
  change (∑ b ∈ cascadeB n, corootB n b) i = _
  rw [Finset.sum_apply]
  unfold cascadeB
  have hdisj1 : Disjoint
      ((Finset.range (n / 2)).image (fun j => rootPlusB n (2 * j) (2 * j + 1)))
      ((Finset.range (n / 2)).image (fun j => rootMinusB n (2 * j) (2 * j + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
    obtain ⟨j₁, hj₁, rfl⟩ := hx1
    obtain ⟨j₂, hj₂, hEq⟩ := hx2
    have := congrFun hEq ⟨n - 1, by omega⟩
    unfold rootPlusB rootMinusB at this; dsimp only at this; split_ifs at this <;> omega
  have hdisj2 : Disjoint
      (((Finset.range (n / 2)).image (fun j => rootPlusB n (2 * j) (2 * j + 1))) ∪
       ((Finset.range (n / 2)).image (fun j => rootMinusB n (2 * j) (2 * j + 1))))
      (if n % 2 = 1 then {rootOneB n (n - 1)} else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte, Finset.mem_singleton] at hx2
      subst hx2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx1
      rcases hx1 with ⟨j, hj, hEq⟩ | ⟨j, hj, hEq⟩
      · have := congrFun hEq ⟨n - 1, by omega⟩
        unfold rootPlusB rootOneB at this; dsimp only at this; split_ifs at this <;> omega
      · have := congrFun hEq ⟨n - 1, by omega⟩
        unfold rootMinusB rootOneB at this; dsimp only at this; split_ifs at this <;> omega
    · simp [hodd] at hx2
  have hinjP : Set.InjOn (fun j => rootPlusB n (2 * j) (2 * j + 1)) (Finset.range (n / 2) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hv := congrFun (congrArg (vecB n) h) ⟨2 * j₁, by omega⟩
    rw [vecB_rootPlusB n (by omega) (by omega), vecB_rootPlusB n (by omega) (by omega)] at hv
    dsimp only at hv; split_ifs at hv <;> omega
  have hinjM : Set.InjOn (fun j => rootMinusB n (2 * j) (2 * j + 1)) (Finset.range (n / 2) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hv := congrFun (congrArg (vecB n) h) ⟨2 * j₁, by omega⟩
    rw [vecB_rootMinusB n (by omega) (by omega), vecB_rootMinusB n (by omega) (by omega)] at hv
    dsimp only at hv; split_ifs at hv <;> omega
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    Finset.sum_image hinjP, Finset.sum_image hinjM, ← Finset.sum_add_distrib]
  have hpair : ∀ j ∈ Finset.range (n / 2),
      corootB n (rootPlusB n (2 * j) (2 * j + 1)) i +
      corootB n (rootMinusB n (2 * j) (2 * j + 1)) i =
      if i.val + 1 < n then (if j ≤ i.val / 2 then 2 else 0) else 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [corootB_rootPlusB n (by omega) (by omega) i,
      corootB_rootMinusB n (by omega) (by omega) i]
    unfold rootMinusB
    have := i.isLt
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hpair]
  by_cases hi : i.val + 1 < n
  · rw [ite_eq_left hi]
    have hodd0 : (∑ b ∈ (if n % 2 = 1 then ({rootOneB n (n - 1)} : Finset (Fin n → ℤ)) else ∅),
        corootB n b i) = 0 := by
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte, Finset.sum_singleton]
        rw [corootB_rootOneB n (by omega) i]
        rw [ite_eq_left (by omega)]
      · simp [hodd]
    rw [hodd0, add_zero]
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
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte, Finset.sum_singleton]
      rw [corootB_rootOneB n (by omega) i, ite_eq_right (by omega), ite_eq_right hi]
      have hed := Int.natCast_ediv (n + 1) 2
      push_cast at hed
      rw [← hed]
      exact_mod_cast (by omega : n / 2 + 1 = (n + 1) / 2)
    · simp only [hodd, ↓reduceIte, Finset.sum_empty, add_zero]
      have hed := Int.natCast_ediv (n + 1) 2
      push_cast at hed
      rw [← hed]
      exact_mod_cast (by omega : n / 2 = (n + 1) / 2)

theorem typeB_opp (n : ℕ) (i : Fin n) : (typeB n).opp i = i := rfl

/-! ### First odd cohomology of simply connected `B_{4j+1}` (`degrees.tex` L34–37, `introduction.tex` L135–137) -/

/-- In type `B_{4j+1}`, the spin generator `ω_{4j+1}` has odd degree `2j + 1` and every
other fundamental weight has even degree. -/
theorem typeB_4j1_degrees (j : ℕ) :
    (typeB (4 * j + 1)).fundDegree ⟨4 * j, by omega⟩ = (2 * j + 1 : ℤ) ∧
    ∀ i : Fin (4 * j + 1), i.val < 4 * j → Even ((typeB (4 * j + 1)).fundDegree i) := by
  refine ⟨?_, ?_⟩
  · rw [typeB_fundDegree]; simp; omega
  · intro i hi
    rw [typeB_fundDegree, ite_eq_left (by omega)]
    exact ⟨(i.val / 2 + 1 : ℤ), by ring⟩

/-- In type `B_{4j+1}` (`j ≥ 1`), no dominant weight has odd degree strictly less than `2j + 1`,
and the spin weight `ω_{4j+1}` is the unique dominant weight of degree `2j + 1`. -/
theorem typeB_4j1_odd_threshold (j : ℕ) (hj : 1 ≤ j) :
    (∀ (c : Fin (4 * j + 1) → ℕ) (q : ℕ), Odd q → q < 2 * j + 1 →
      (∑ i : Fin (4 * j + 1), (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i) ≠ q) ∧
    (∀ c : Fin (4 * j + 1) → ℕ,
      (∑ i : Fin (4 * j + 1), (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i) = (2 * j + 1 : ℤ) ↔
        c = fun i => if i = ⟨4 * j, by omega⟩ then 1 else 0) := by
  let spin : Fin (4 * j + 1) := ⟨4 * j, by omega⟩
  have hspin : (typeB (4 * j + 1)).fundDegree spin = (2 * j + 1 : ℤ) := (typeB_4j1_degrees j).1
  have hnonspin : ∀ i : Fin (4 * j + 1), i ≠ spin →
      2 ≤ (typeB (4 * j + 1)).fundDegree i ∧ Even ((typeB (4 * j + 1)).fundDegree i) := by
    intro i hi
    have hlt : i.val < 4 * j := by
      have := i.isLt
      have : i.val ≠ 4 * j := fun h => hi (Fin.ext h)
      omega
    rw [typeB_fundDegree, ite_eq_left (by omega)]
    exact ⟨by omega, ⟨(i.val / 2 + 1 : ℤ), by ring⟩⟩
  have hsplit : ∀ c : Fin (4 * j + 1) → ℕ,
      (∑ i : Fin (4 * j + 1), (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i) =
      (∑ i ∈ Finset.univ.erase spin, (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i) +
      (c spin : ℤ) * (2 * j + 1 : ℤ) := by
    intro c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ spin), hspin, add_comm]
  have heven_rest : ∀ c : Fin (4 * j + 1) → ℕ,
      Even (∑ i ∈ Finset.univ.erase spin, (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i) := by
    intro c
    have hdiv : (2 : ℤ) ∣ ∑ i ∈ Finset.univ.erase spin, (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i := by
      refine Finset.dvd_sum fun i hi => ?_
      have hne : i ≠ spin := (Finset.mem_erase.mp hi).1
      obtain ⟨k, hk⟩ := (hnonspin i hne).2
      exact ⟨(c i : ℤ) * k, by rw [hk]; ring⟩
    exact even_iff_two_dvd.mpr hdiv
  have hnn_rest : ∀ c : Fin (4 * j + 1) → ℕ,
      0 ≤ ∑ i ∈ Finset.univ.erase spin, (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i := by
    intro c
    refine Finset.sum_nonneg fun i hi => ?_
    have hge := (hnonspin i (Finset.mem_erase.mp hi).1).1
    nlinarith [Int.natCast_nonneg (c i)]
  refine ⟨?_, ?_⟩
  · intro c q hodd hlt hsum
    rw [hsplit c] at hsum
    have hcs : c spin ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul, add_zero] at hsum
      have hevq : Even (q : ℤ) := hsum ▸ heven_rest c
      have hoddq : Odd (q : ℤ) := by
        obtain ⟨k, rfl⟩ := hodd
        exact ⟨k, by push_cast; ring⟩
      exact (Int.not_even_iff_odd.mpr hoddq) hevq
    have hge1 : 1 ≤ c spin := Nat.one_le_iff_ne_zero.mpr hcs
    have hrest := hnn_rest c
    have hge : (2 * j + 1 : ℤ) ≤ (c spin : ℤ) * (2 * j + 1 : ℤ) := by nlinarith
    omega
  · intro c
    constructor
    · intro hsum
      rw [hsplit c] at hsum
      have hodd_rhs : Odd (2 * (j : ℤ) + 1) := ⟨j, by ring⟩
      have hcs : c spin ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, zero_mul, add_zero] at hsum
        exact (Int.not_even_iff_odd.mpr hodd_rhs) (hsum ▸ heven_rest c)
      have hge1 : 1 ≤ c spin := Nat.one_le_iff_ne_zero.mpr hcs
      have hrest := hnn_rest c
      have hcs1 : c spin = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ c spin := by omega
        have : 2 * (2 * (j : ℤ) + 1) ≤ (c spin : ℤ) * (2 * j + 1) := by nlinarith
        omega
      have hrest0 : ∑ i ∈ Finset.univ.erase spin, (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i = 0 := by
        rw [hcs1, Nat.cast_one, one_mul] at hsum; omega
      funext i
      change c i = if i = spin then 1 else 0
      by_cases his : i = spin
      · subst his; rw [ite_eq_left rfl]; exact hcs1
      · rw [ite_eq_right his]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => by
          have hge := (hnonspin k (Finset.mem_erase.mp hk).1).1
          nlinarith [Int.natCast_nonneg (c k)])).mp hrest0 i (Finset.mem_erase.mpr ⟨his, Finset.mem_univ i⟩)
        have hpos := (hnonspin i his).1
        have hc0 : (c i : ℤ) = 0 := (mul_eq_zero.mp hterm0).resolve_right (by omega)
        exact Int.ofNat.inj hc0
    · rintro rfl
      rw [Finset.sum_eq_single spin]
      · change ((if spin = spin then 1 else 0 : ℕ) : ℤ) * _ = _
        rw [ite_eq_left rfl, Nat.cast_one, one_mul, hspin]
      · intro i _ hi
        change ((if i = spin then 1 else 0 : ℕ) : ℤ) * _ = 0
        rw [ite_eq_right hi, Nat.cast_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- For ANY simply connected reductive group `G` of type `B_{4j+1}` (`j ≥ 1`), the first
nonzero odd cohomology occurs in degree `2j + 1`, with `Untwist.sub (G.FirstExtq (2j + 1))`
`G`-equivariantly isomorphic to `d.nabla (sc.omega ⟨4*j, _⟩)`. -/
theorem typeB_4j1_first_odd_cohomology {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (j : ℕ) (hj : 1 ≤ j)
    (ht : HasType d (typeB (4 * j + 1))) (sc : SimplyConnected ht) :
    (∀ q : ℕ, Odd q → q < 2 * j + 1 → G.FirstExtq q = ⊥ ∧ G.Hq q = ⊥) ∧
    (G.FirstExtq (2 * j + 1) ≠ ⊥ ∧ G.Hq (2 * j + 1) ≠ ⊥) ∧
    ∃ φ : ↥(Untwist.sub (G.FirstExtq (2 * j + 1))) ≃ₗ[K] ↥(d.nabla (sc.omega ⟨4 * j, by omega⟩)),
      ∀ (g : G.Point K) (x : ↥(Untwist.sub (G.FirstExtq (2 * j + 1)))),
        φ ⟨(G.extUntwist red.smooth).act g x.val,
            ((G.extUntwist red.smooth).act_rep g x.val).symm ▸
              Data.ext_parity_stable red (2 * j + 1) g x.val x.property⟩ =
          inducedAct d.weights (sc.omega ⟨4 * j, by omega⟩) g (φ x) := by
  obtain ⟨hvan, huniq_c⟩ := typeB_4j1_odd_threshold j hj
  let spin : Fin (4 * j + 1) := ⟨4 * j, by omega⟩
  let c₀ : Fin (4 * j + 1) → ℕ := fun i => if i = spin then 1 else 0
  have hsd₀ : (typeB (4 * j + 1)).DomSelfDual c₀ := fun _ => rfl
  have hi₀_mem : sc.omega spin ∈ d.Λ := by
    rw [sc.mem_Λ_iff red]
    refine ⟨fun _ => rfl, fun k => ?_⟩
    rw [sc.weightEquiv_omega]; unfold unitVec; split_ifs <;> omega
  let i₀ : d.Λ := ⟨sc.omega spin, hi₀_mem⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hodd hlt
    have hext : G.FirstExtq q = ⊥ := by
      by_contra hne
      obtain ⟨c, _, hdeg⟩ := (sc.ext_degree_support red q).mp hne
      exact hvan c q hodd hlt hdeg
    exact ⟨hext, (Data.parity_zero_iff G q).mp hext⟩
  · have hext : G.FirstExtq (2 * j + 1) ≠ ⊥ := by
      rw [sc.ext_degree_support red (2 * j + 1)]
      exact ⟨c₀, hsd₀, by simpa using (huniq_c c₀).mpr rfl⟩
    exact ⟨hext, fun h => hext ((Data.parity_zero_iff G (2 * j + 1)).mpr h)⟩
  · have huniq : ∀ i : d.Λ, d.degree i.val = ((2 * j + 1 : ℕ) : ℤ) ↔ i = i₀ := by
      intro i
      constructor
      · intro hdeg
        have hsum : ∑ k : Fin (4 * j + 1), (((sc.ΛEquiv red i).val k : ℤ) *
            (typeB (4 * j + 1)).fundDegree k) = (2 * j + 1 : ℤ) := by
          rw [sc.degree_eq_weightDegree red i.val] at hdeg
          unfold CartanSystem.weightDegree at hdeg
          have heq : ∑ k : Fin (4 * j + 1), (((sc.ΛEquiv red i).val k : ℤ) *
              (typeB (4 * j + 1)).fundDegree k) =
              ∑ k : Fin (4 * j + 1), sc.weightEquiv i.val k * (typeB (4 * j + 1)).fundDegree k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hnn := ((sc.mem_Λ_iff red i.val).mp i.property).2 k
            change ((sc.weightEquiv i.val k).toNat : ℤ) * _ = _
            rw [Int.toNat_of_nonneg hnn]
          rw [heq, hdeg]; push_cast; rfl
        have hc := (huniq_c (sc.ΛEquiv red i).val).mp hsum
        apply Subtype.ext
        apply sc.weightEquiv.injective
        rw [sc.weightEquiv_omega]
        funext k
        have hnn := ((sc.mem_Λ_iff red i.val).mp i.property).2 k
        have hck := congrFun hc k
        change (sc.weightEquiv i.val k).toNat = if k = spin then 1 else 0 at hck
        unfold unitVec
        rw [← Int.toNat_of_nonneg hnn, hck]
        split_ifs <;> simp
      · rintro rfl
        change d.degree (sc.omega spin) = _
        rw [sc.degree_omega red, (typeB_4j1_degrees j).1]
        push_cast; rfl
    exact unique_weight_ext_iso red d (2 * j + 1) i₀ huniq

end
end CharTwo.DegreeTable
