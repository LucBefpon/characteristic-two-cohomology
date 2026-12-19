import CharTwo.DegreeTableBridge

/-!
# Type `A_{m-1}` degree table and the `SL₄` (`A₃`) height-12 example

For every `n : ℕ` (representing `A_n = A_{m-1}` with `m = n + 1`):
* Positive roots: `e_a - e_{b+1}` for `0 ≤ a ≤ b < n` (`N = n(n+1)/2`).
* Kostant cascade: `{e_k - e_{n-k} | 0 ≤ k < (n+1)/2}` (1-indexed: `e_i - e_{m+1-i}`).
* Fundamental degrees: `d(ω_i) = min (i + 1) (n - i)` (1-indexed: `min(i, m - i)`).
* Opposition: `i ↔ n - 1 - i` (1-indexed: `i ↔ m - i`).
* `SL₄` (`A₃`, `n = 3`): self-dual dominant weights `(a, b, a)` have height `6a + 4b`
  and degree `2a + 2b`; the unique solutions of `h = 12` are `(2, 0, 2)` (degree `4`)
  and `(0, 3, 0)` (degree `6`).
-/
namespace CharTwo.DegreeTable
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
noncomputable section
set_option autoImplicit false

/-- Cartan matrix of type `A_n`. -/
def cartanA (n : ℕ) (i j : Fin n) : ℤ :=
  if i = j then 2
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
  else 0

/-- Standard embedding of simple roots of `A_n` into `ℤ^{n+1}`: `α_i ↦ e_i - e_{i+1}`. -/
def embedA (n : ℕ) (i : Fin n) (k : Fin (n + 1)) : ℤ :=
  (if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)

/-- Ambient `ℤ^{n+1}` vector associated to simple-root coordinates `x : Fin n → ℤ`. -/
def vecA (n : ℕ) (x : Fin n → ℤ) (k : Fin (n + 1)) : ℤ :=
  ∑ i : Fin n, x i * embedA n i k

/-- Positive root `e_a - e_{b+1} = ∑_{k=a}^b α_k` in simple-root coordinates. -/
def rootA (n : ℕ) (a b : ℕ) : Fin n → ℤ :=
  fun k => if a ≤ k.val ∧ k.val ≤ b then 1 else 0

theorem embedA_dot (n : ℕ) (i j : Fin n) :
    ∑ k : Fin (n + 1), embedA n i k * embedA n j k = cartanA n i j := by
  have hkr : ∀ a b : ℕ, a < n + 1 → b < n + 1 →
      ∑ k : Fin (n + 1), ((if k.val = a then (1 : ℤ) else 0) *
        (if k.val = b then (1 : ℤ) else 0)) = if a = b then 1 else 0 := by
    intro a b ha hb
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · by_cases h : a = b <;> simp [h]
    · intro k _ hk
      have hne : k.val ≠ a := fun hv => hk (Fin.ext hv)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hexp : ∀ k : Fin (n + 1), embedA n i k * embedA n j k =
      (if k.val = i.val then 1 else 0) * (if k.val = j.val then 1 else 0) -
      (if k.val = i.val then 1 else 0) * (if k.val = j.val + 1 then 1 else 0) -
      (if k.val = i.val + 1 then 1 else 0) * (if k.val = j.val then 1 else 0) +
      (if k.val = i.val + 1 then 1 else 0) * (if k.val = j.val + 1 then 1 else 0) := by
    intro k; unfold embedA; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hkr i.val j.val (by omega) (by omega),
    hkr i.val (j.val + 1) (by omega) (by omega),
    hkr (i.val + 1) j.val (by omega) (by omega),
    hkr (i.val + 1) (j.val + 1) (by omega) (by omega)]
  unfold cartanA
  by_cases h1 : i = j
  · subst h1; simp
  · have hne : i.val ≠ j.val := fun h => h1 (Fin.ext h)
    by_cases h2 : i.val + 1 = j.val
    · have h3 : i.val ≠ j.val + 1 := by omega
      simp [h1, hne, h2, h3]
    · by_cases h3 : j.val + 1 = i.val
      · simp [h1, hne, h2, h3]
      · have h3' : i.val ≠ j.val + 1 := fun h => h3 h.symm
        simp [h1, hne, h2, h3, h3']

theorem vecA_injective (n : ℕ) : Function.Injective (vecA n) := by
  have hzero : ∀ x : Fin n → ℤ, (∀ k : Fin (n + 1), vecA n x k = 0) → x = 0 := by
    intro x hx
    have hcoord : ∀ m : ℕ, (hm : m < n) → x ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 := hx ⟨0, by omega⟩
        unfold vecA embedA at h0
        rw [Finset.sum_eq_single ⟨0, hm⟩] at h0
        · simp at h0; exact h0
        · intro i _ hi
          have : 0 ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ m ih =>
        intro hm
        have h0 := hx ⟨m + 1, by omega⟩
        unfold vecA embedA at h0
        have hprev := ih (by omega)
        rw [Finset.sum_eq_single ⟨m + 1, hm⟩] at h0
        · simp at h0; exact h0
        · intro i _ hi
          by_cases h1 : i.val = m
          · have hieq : i = ⟨m, by omega⟩ := Fin.ext h1
            rw [hieq, hprev, zero_mul]
          · have h2 : i.val ≠ m + 1 := fun h => hi (Fin.ext h)
            have h3 : m + 1 ≠ i.val := Ne.symm h2
            have h4 : m + 1 ≠ i.val + 1 := by omega
            dsimp only
            rw [ite_eq_right h3, ite_eq_right h4, sub_self, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    funext ⟨m, hm⟩
    exact hcoord m hm
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero (x - y)
  intro k
  have hsub : vecA n (x - y) k = vecA n x k - vecA n y k := by
    simp only [vecA, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, hxy, sub_self]

theorem cartanPair_eq_dotA (n : ℕ) (x y : Fin n → ℤ) :
    cartanPair (cartanA n) x y = ∑ k : Fin (n + 1), vecA n x k * vecA n y k := by
  unfold cartanPair vecA
  calc
    ∑ i, ∑ j, x i * cartanA n i j * y j
      = ∑ i, ∑ j, ∑ k : Fin (n + 1), (x i * embedA n i k) * (y j * embedA n j k) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← embedA_dot n i j, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin (n + 1), (∑ i, x i * embedA n i k) * (∑ j, y j * embedA n j k) := by
        trans (∑ i, ∑ k : Fin (n + 1), ∑ j, (x i * embedA n i k) * (y j * embedA n j k))
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

theorem vecA_unitVec (n : ℕ) (i : Fin n) (k : Fin (n + 1)) :
    vecA n (unitVec i) k = embedA n i k := by
  unfold vecA unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem vecA_rootA (n : ℕ) {a b : ℕ} (hab : a ≤ b) (hbn : b < n) (k : Fin (n + 1)) :
    vecA n (rootA n a b) k =
      (if k.val = a then 1 else 0) - (if k.val = b + 1 then 1 else 0) := by
  unfold vecA rootA embedA
  have hsplit : ∀ i : Fin n,
      (if a ≤ i.val ∧ i.val ≤ b then (1 : ℤ) else 0) *
        ((if k.val = i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0)) =
      (if a ≤ i.val ∧ i.val ≤ b ∧ k.val = i.val then 1 else 0) -
      (if a ≤ i.val ∧ i.val ≤ b ∧ k.val = i.val + 1 then 1 else 0) := by
    intro i; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hs1 : ∑ i : Fin n, (if a ≤ i.val ∧ i.val ≤ b ∧ k.val = i.val then (1 : ℤ) else 0) =
      if a ≤ k.val ∧ k.val ≤ b then 1 else 0 := by
    by_cases hk : a ≤ k.val ∧ k.val ≤ b
    · rw [ite_eq_left hk, Finset.sum_eq_single ⟨k.val, by omega⟩]
      · rw [ite_eq_left ⟨hk.1, hk.2, rfl⟩]
      · intro i _ hi
        have : k.val ≠ i.val := fun h => hi (Fin.ext (by dsimp; omega))
        rw [ite_eq_right (by intro h; exact this h.2.2)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2, h3⟩
      exact hk ⟨h3 ▸ h1, h3 ▸ h2⟩
  have hs2 : ∑ i : Fin n, (if a ≤ i.val ∧ i.val ≤ b ∧ k.val = i.val + 1 then (1 : ℤ) else 0) =
      if a + 1 ≤ k.val ∧ k.val ≤ b + 1 then 1 else 0 := by
    by_cases hk : a + 1 ≤ k.val ∧ k.val ≤ b + 1
    · rw [ite_eq_left hk, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · rw [ite_eq_left ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩]
      · intro i _ hi
        have : k.val ≠ i.val + 1 := fun h => hi (Fin.ext (by dsimp; omega))
        rw [ite_eq_right (by intro h; exact this h.2.2)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2, h3⟩
      exact hk ⟨by omega, by omega⟩
  rw [hs1, hs2]
  split_ifs <;> omega

theorem pair_rootA (n : ℕ) {a b c d : ℕ} (hab : a ≤ b) (hbn : b < n)
    (hcd : c ≤ d) (hdn : d < n) :
    cartanPair (cartanA n) (rootA n a b) (rootA n c d) =
      (if a = c then 1 else 0) - (if a = d + 1 then 1 else 0) -
      (if b + 1 = c then 1 else 0) + (if b + 1 = d + 1 then 1 else 0) := by
  rw [cartanPair_eq_dotA]
  simp_rw [vecA_rootA n hab hbn, vecA_rootA n hcd hdn]
  have hkr : ∀ u v : ℕ, u < n + 1 → v < n + 1 →
      ∑ k : Fin (n + 1), ((if k.val = u then (1 : ℤ) else 0) *
        (if k.val = v then (1 : ℤ) else 0)) = if u = v then 1 else 0 := by
    intro u v hu hv
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · by_cases h : u = v <;> simp [h]
    · intro k _ hk; simp [show k.val ≠ u from fun hv => hk (Fin.ext hv)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hexp : ∀ k : Fin (n + 1),
      ((if k.val = a then (1 : ℤ) else 0) - (if k.val = b + 1 then 1 else 0)) *
      ((if k.val = c then (1 : ℤ) else 0) - (if k.val = d + 1 then 1 else 0)) =
      (if k.val = a then 1 else 0) * (if k.val = c then 1 else 0) -
      (if k.val = a then 1 else 0) * (if k.val = d + 1 then 1 else 0) -
      (if k.val = b + 1 then 1 else 0) * (if k.val = c then 1 else 0) +
      (if k.val = b + 1 then 1 else 0) * (if k.val = d + 1 then 1 else 0) := fun k => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hkr a c (by omega) (by omega), hkr a (d + 1) (by omega) (by omega),
    hkr (b + 1) c (by omega) (by omega), hkr (b + 1) (d + 1) (by omega) (by omega)]

/-- Positive roots of `A_n` in simple-root coordinates. -/
def posRootsA (n : ℕ) : Finset (Fin n → ℤ) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val ≤ p.2.val)).image
    (fun p => rootA n p.1.val p.2.val)

theorem mem_posRootsA (n : ℕ) (x : Fin n → ℤ) :
    x ∈ posRootsA n ↔ ∃ a b : ℕ, a ≤ b ∧ b < n ∧ x = rootA n a b := by
  unfold posRootsA
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨a.val, b.val, hab, b.isLt, rfl⟩
  · rintro ⟨a, b, hab, hbn, rfl⟩
    exact ⟨(⟨a, by omega⟩, ⟨b, hbn⟩), hab, rfl⟩

/-- Kostant cascade of `A_n`: `{e_k - e_{n-k} | 0 ≤ k < (n+1)/2}`. -/
def cascadeA (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.range ((n + 1) / 2)).image (fun k => rootA n k (n - 1 - k))

/-- Opposition permutation of `A_n`: `i ↔ n - 1 - i`. -/
def oppA (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

private theorem rootA_unitVec (n : ℕ) (i : Fin n) : rootA n i.val i.val = unitVec i := by
  funext k; unfold rootA unitVec
  by_cases h : k = i
  · subst h; simp
  · have : k.val ≠ i.val := fun hv => h (Fin.ext hv)
    simp [h]; omega

private theorem cascadeA_valid (n : ℕ) :
    Cascade (cartanA n) id (posRootsA n) (cascadeA n) := by
  let S (k : ℕ) : Finset (Fin n → ℤ) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => k ≤ p.1.val ∧ p.1.val ≤ p.2.val ∧ p.2.val ≤ n - 1 - k)).image
      (fun p => rootA n p.1.val p.2.val)
  let K (k : ℕ) : Finset (Fin n → ℤ) :=
    ((Finset.range ((n + 1) / 2)).filter (fun j => k ≤ j)).image
      (fun j => rootA n j (n - 1 - j))
  have hS0 : S 0 = posRootsA n := by
    ext x; unfold S posRootsA
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨_, h2, _⟩, rfl⟩; exact ⟨p, h2, rfl⟩
    · rintro ⟨p, h2, rfl⟩; exact ⟨p, ⟨Nat.zero_le _, h2, by omega⟩, rfl⟩
  have hK0 : K 0 = cascadeA n := by
    ext x; unfold K cascadeA
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.zero_le, and_true]
  have aux : ∀ d : ℕ, ∀ k : ℕ, k + d = (n + 1) / 2 → Cascade (cartanA n) id (S k) (K k) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hSe : S k = ∅ := by
        ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨p, ⟨h1, h2, h3⟩, -⟩; omega
      have hKe : K k = ∅ := by
        ext x; simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
          Finset.notMem_empty, iff_false]
        rintro ⟨j, ⟨h1, h2⟩, -⟩; omega
      rw [hSe, hKe]; exact .empty
    | succ d ih =>
      intro k hk
      have hkn : k ≤ n - 1 - k := by omega
      have hkn' : n - 1 - k < n := by omega
      let a := rootA n k (n - 1 - k)
      have haS : a ∈ S k := by
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(⟨k, by omega⟩, ⟨n - 1 - k, hkn'⟩), ⟨le_rfl, hkn, le_rfl⟩, rfl⟩
      have hhigh : Highest (S k) a := by
        apply highest_of_coord_max
        · intro x hx i
          simp only [S, Finset.mem_image, Finset.mem_filter] at hx
          obtain ⟨p, -, rfl⟩ := hx
          unfold rootA; split_ifs <;> omega
        · exact haS
        · intro b hb hle
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          obtain ⟨⟨u, v⟩, ⟨h1, h2, h3⟩, rfl⟩ := hb
          funext j
          have hj := hle j
          unfold a rootA at hj ⊢
          split_ifs at hj ⊢ <;> omega
      have hfilt : (S k).filter (fun b => cartanPair (cartanA n) b a = 0) = S (k + 1) := by
        ext x
        simp only [Finset.mem_filter, S, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨⟨u, v⟩, ⟨h1, h2, h3⟩, rfl⟩, hp⟩
          have hp' := pair_rootA n h2 v.isLt hkn hkn'
          change cartanPair (cartanA n) (rootA n u.val v.val) a = _ at hp'
          rw [hp'] at hp
          have hu : u.val ≠ k := by intro he; rw [he] at hp; split_ifs at hp <;> omega
          have hv : v.val ≠ n - 1 - k := by intro he; rw [he] at hp; split_ifs at hp <;> omega
          exact ⟨(u, v), ⟨by omega, h2, by omega⟩, rfl⟩
        · rintro ⟨⟨u, v⟩, ⟨h1, h2, h3⟩, rfl⟩
          refine ⟨⟨(u, v), ⟨by omega, h2, by omega⟩, rfl⟩, ?_⟩
          have hp' := pair_rootA n h2 v.isLt hkn hkn'
          change cartanPair (cartanA n) (rootA n u.val v.val) a = _ at hp'
          rw [hp']; split_ifs <;> omega
      have hKins : K k = insert a (K (k + 1)) := by
        ext x
        simp only [K, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          by_cases hjk : j = k
          · left; subst hjk; rfl
          · right; exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
        · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
          · exact ⟨k, ⟨by omega, le_rfl⟩, rfl⟩
          · exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
      rw [hKins]
      refine Cascade.step hhigh ?_
      change Cascade (cartanA n) id ((S k).filter (fun b => cartanPair (cartanA n) b a = 0)) _
      rw [hfilt]
      exact ih (k + 1) (by omega)
  rw [← hS0, ← hK0]
  exact aux ((n + 1) / 2) 0 (by omega)

/-- The `A_n` Cartan root system (`A_{m-1}` for `m = n + 1`). -/
def typeA (n : ℕ) : CartanSystem n where
  C := cartanA n
  diag i := by simp [cartanA]
  sym _ := 1
  sym_pos _ := by omega
  sym_eq i j := by
    simp only [mul_one, cartanA]
    by_cases h1 : i = j
    · subst h1; simp
    · have h1' : j ≠ i := Ne.symm h1
      simp only [h1, h1', ↓reduceIte, or_comm]
  pos_def := by
    refine posDef_of_embed (embedA n) 1 (by omega) ?_ ?_
    · intro i j; simp [embedA_dot]
    · intro x hx
      exact vecA_injective n (funext fun k => (hx k).trans (by simp [vecA]))
  posRoots := posRootsA n
  coroot := id
  simple_mem i := by
    rw [mem_posRootsA]
    exact ⟨i.val, i.val, le_rfl, i.isLt, (rootA_unitVec n i).symm⟩
  simple_coroot _ := rfl
  pos_nonneg x hx i := by
    obtain ⟨a, b, -, -, rfl⟩ := (mem_posRootsA n x).mp hx
    unfold rootA; split_ifs <;> omega
  pos_nonzero x hx := by
    obtain ⟨a, b, hab, hbn, rfl⟩ := (mem_posRootsA n x).mp hx
    intro hz
    have := congrFun hz ⟨a, by omega⟩
    simp [rootA, hab] at this
  simple_refl_closed i x hx hne := by
    obtain ⟨a, b, hab, hbn, rfl⟩ := (mem_posRootsA n x).mp hx
    have hnotboth : ¬(a = i.val ∧ b = i.val) := by
      rintro ⟨rfl, rfl⟩; exact hne (rootA_unitVec n i)
    have hp : cartanPair (cartanA n) (rootA n a b) (unitVec i) =
        (if a = i.val then 1 else 0) - (if a = i.val + 1 then 1 else 0) -
        (if b + 1 = i.val then 1 else 0) + (if b + 1 = i.val + 1 then 1 else 0) := by
      rw [← rootA_unitVec n i]; exact pair_rootA n hab hbn le_rfl i.isLt
    have hvec : ∀ k : Fin (n + 1), vecA n (simpleRefl (cartanA n) i (rootA n a b)) k =
        vecA n (rootA n a b) k - cartanPair (cartanA n) (rootA n a b) (unitVec i) * embedA n i k := by
      intro k; unfold simpleRefl vecA
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      rw [show (∑ j : Fin n, unitVec i j * embedA n j k) = embedA n i k from vecA_unitVec n i k]
    rw [mem_posRootsA]
    by_cases h1 : a = i.val
    · refine ⟨i.val + 1, b, by omega, hbn, vecA_injective n (funext fun k => ?_)⟩
      rw [hvec k, hp, vecA_rootA n hab hbn k, vecA_rootA n (by omega) hbn k]
      unfold embedA; split_ifs <;> omega
    · by_cases h2 : a = i.val + 1
      · refine ⟨i.val, b, by omega, hbn, vecA_injective n (funext fun k => ?_)⟩
        rw [hvec k, hp, vecA_rootA n hab hbn k, vecA_rootA n (by omega) hbn k]
        unfold embedA; split_ifs <;> omega
      · by_cases h3 : b = i.val
        · refine ⟨a, i.val - 1, by omega, by omega, vecA_injective n (funext fun k => ?_)⟩
          rw [hvec k, hp, vecA_rootA n hab hbn k, vecA_rootA n (by omega) (by omega) k]
          unfold embedA; split_ifs <;> omega
        · by_cases h4 : b + 1 = i.val
          · refine ⟨a, i.val, by omega, i.isLt, vecA_injective n (funext fun k => ?_)⟩
            rw [hvec k, hp, vecA_rootA n hab hbn k, vecA_rootA n (by omega) i.isLt k]
            unfold embedA; split_ifs <;> omega
          · refine ⟨a, b, hab, hbn, vecA_injective n (funext fun k => ?_)⟩
            rw [hvec k, hp, vecA_rootA n hab hbn k]
            unfold embedA; split_ifs <;> omega
  coroot_simple_refl i x _ _ := by
    show simpleRefl (cartanA n) i x = simpleCorootRefl (cartanA n) i x
    unfold simpleRefl simpleCorootRefl
    have hsym : cartanPair (cartanA n) x (unitVec i) = cartanPair (cartanA n) (unitVec i) x := by
      rw [cartanPair_eq_dotA, cartanPair_eq_dotA]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsym]
  cascade := cascadeA n
  cascade_valid := cascadeA_valid n
  opp := oppA n
  opp_involutive i := Fin.ext (by change n - 1 - (n - 1 - i.val) = i.val; omega)
  w₀_simple i := by
    apply vecA_injective n
    funext k
    have hvec_sub : ∀ x y : Fin n → ℤ, vecA n (x - y) k = vecA n x k - vecA n y k := by
      intro x y; simp only [vecA, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hvec_neg : ∀ x : Fin n → ℤ, vecA n (-x) k = -vecA n x k := by
      intro x; simp only [vecA, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hvec_sum : ∀ (S : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Fin n → ℤ),
        vecA n (∑ b ∈ S, f b) k = ∑ b ∈ S, vecA n (f b) k := by
      intro S f; unfold vecA
      simp only [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hvec_smul : ∀ (c : ℤ) (x : Fin n → ℤ), vecA n (c • x) k = c * vecA n x k := by
      intro c x; simp only [vecA, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hcas_inj : Set.InjOn (fun j : ℕ => rootA n j (n - 1 - j))
        (Finset.range ((n + 1) / 2) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have h1 := congrFun h ⟨j₁, by omega⟩
      have h2 := congrFun h ⟨j₂, by omega⟩
      dsimp only [rootA] at h1 h2
      split_ifs at h1 h2 <;> omega
    rw [reflectSum, hvec_sub, hvec_sum, hvec_neg, vecA_unitVec, vecA_unitVec]
    unfold cascadeA
    rw [Finset.sum_image hcas_inj]
    simp_rw [id_eq, hvec_smul]
    have hterm : ∀ j ∈ Finset.range ((n + 1) / 2),
        cartanPair (cartanA n) (unitVec i) (rootA n j (n - 1 - j)) *
          vecA n (rootA n j (n - 1 - j)) k =
        (if j = i.val then 1 else if j = n - i.val then -1 else 0) *
          ((if k.val = j then 1 else 0) - (if k.val = n - j then 1 else 0)) +
        (if j = n - 1 - i.val then 1 else if j = i.val + 1 then -1 else 0) *
          ((if k.val = j then 1 else 0) - (if k.val = n - j then 1 else 0)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjn : j ≤ n - 1 - j := by omega
      have hjn' : n - 1 - j < n := by omega
      rw [← rootA_unitVec n i, pair_rootA n le_rfl i.isLt hjn hjn', vecA_rootA n hjn hjn' k]
      have hsub1 : n - 1 - j + 1 = n - j := by omega
      rw [hsub1, ← add_mul]
      congr 1
      have hi := i.isLt
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ j ∈ Finset.range ((n + 1) / 2),
        (if j = i.val then (1 : ℤ) else if j = n - i.val then -1 else 0) *
          ((if k.val = j then 1 else 0) - (if k.val = n - j then 1 else 0)) =
        (if k.val = i.val then 1 else 0) - (if k.val = n - i.val then 1 else 0) := by
      by_cases hi : i.val < (n + 1) / 2
      · rw [Finset.sum_eq_single i.val]
        · split_ifs <;> omega
        · intro j hj hne; rw [Finset.mem_range] at hj; split_ifs <;> omega
        · intro h; exact (h (Finset.mem_range.mpr hi)).elim
      · by_cases hi2 : n - i.val < (n + 1) / 2
        · rw [Finset.sum_eq_single (n - i.val)]
          · split_ifs <;> omega
          · intro j hj hne; rw [Finset.mem_range] at hj; split_ifs <;> omega
          · intro h; exact (h (Finset.mem_range.mpr hi2)).elim
        · have heq : i.val = n - i.val := by omega
          rw [Finset.sum_eq_zero]
          · split_ifs <;> omega
          · intro j hj; rw [Finset.mem_range] at hj; split_ifs <;> omega
    have hsum2 : ∑ j ∈ Finset.range ((n + 1) / 2),
        (if j = n - 1 - i.val then (1 : ℤ) else if j = i.val + 1 then -1 else 0) *
          ((if k.val = j then 1 else 0) - (if k.val = n - j then 1 else 0)) =
        (if k.val = n - 1 - i.val then 1 else 0) - (if k.val = i.val + 1 then 1 else 0) := by
      by_cases hi : n - 1 - i.val < (n + 1) / 2
      · rw [Finset.sum_eq_single (n - 1 - i.val)]
        · split_ifs <;> omega
        · intro j hj hne; rw [Finset.mem_range] at hj; split_ifs <;> omega
        · intro h; exact (h (Finset.mem_range.mpr hi)).elim
      · by_cases hi2 : i.val + 1 < (n + 1) / 2
        · rw [Finset.sum_eq_single (i.val + 1)]
          · split_ifs <;> omega
          · intro j hj hne; rw [Finset.mem_range] at hj; split_ifs <;> omega
          · intro h; exact (h (Finset.mem_range.mpr hi2)).elim
        · have heq : n - 1 - i.val = i.val + 1 := by omega
          rw [Finset.sum_eq_zero]
          · split_ifs <;> omega
          · intro j hj; rw [Finset.mem_range] at hj; split_ifs <;> omega
    rw [hsum1, hsum2]
    unfold embedA oppA
    dsimp only [Equiv.coe_fn_mk]
    have hadd : n - 1 - i.val + 1 = n - i.val := by omega
    simp only [hadd]
    ring

/-- Fundamental degrees of `A_n` (`A_{m-1}` with `m = n + 1`):
`d(ω_i) = min(i + 1, n - i)` (1-indexed: `min(i, m - i)`). -/
theorem typeA_fundDegree (n : ℕ) (i : Fin n) :
    (typeA n).fundDegree i = (min (i.val + 1) (n - i.val) : ℤ) := by
  unfold CartanSystem.fundDegree CartanSystem.η
  change (∑ b ∈ cascadeA n, b) i = _
  rw [Finset.sum_apply]
  unfold cascadeA
  have hinj : Set.InjOn (fun j : ℕ => rootA n j (n - 1 - j))
      (Finset.range ((n + 1) / 2) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have h1 := congrFun h ⟨j₁, by omega⟩
    have h2 := congrFun h ⟨j₂, by omega⟩
    dsimp only [rootA] at h1 h2
    split_ifs at h1 h2 <;> omega
  rw [Finset.sum_image hinj]
  have hfilt : ∑ j ∈ Finset.range ((n + 1) / 2), rootA n j (n - 1 - j) i =
      ((Finset.range ((n + 1) / 2)).filter (fun j => j ≤ i.val ∧ i.val ≤ n - 1 - j)).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold rootA; split_ifs <;> simp
  rw [hfilt]
  have hset : (Finset.range ((n + 1) / 2)).filter (fun j => j ≤ i.val ∧ i.val ≤ n - 1 - j) =
      Finset.range (min (i.val + 1) (n - i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hset, Finset.card_range]
  have hi := i.isLt
  omega

/-- Fundamental heights of `A_n`: `h(ω_i) = (i + 1) * (n - i)`. -/
theorem typeA_fundHeight (n : ℕ) (i : Fin n) :
    (typeA n).fundHeight i = ((i.val + 1) * (n - i.val) : ℤ) := by
  unfold CartanSystem.fundHeight CartanSystem.twiceRho
  change (∑ b ∈ posRootsA n, b) i = _
  rw [Finset.sum_apply]
  unfold posRootsA
  have hinj : Set.InjOn (fun p : Fin n × Fin n => rootA n p.1.val p.2.val)
      (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val ≤ p.2.val)) : Set _) := by
    intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have ha1 := congrFun h p₁.1; have ha2 := congrFun h p₂.1
    have hb1 := congrFun h p₁.2; have hb2 := congrFun h p₂.2
    dsimp only [rootA] at ha1 ha2 hb1 hb2
    have h1 : p₁.1 = p₂.1 := Fin.ext (by split_ifs at ha1 ha2 <;> omega)
    have h2 : p₁.2 = p₂.2 := Fin.ext (by split_ifs at hb1 hb2 <;> omega)
    exact Prod.ext h1 h2
  rw [Finset.sum_image hinj]
  have hcard : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val ≤ p.2.val),
      rootA n p.1.val p.2.val i =
      (((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1.val ≤ i.val ∧ i.val ≤ p.2.val)).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold rootA
    split_ifs <;> first | rfl | omega
  rw [hcard]
  have hprod : (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1.val ≤ i.val ∧ i.val ≤ p.2.val) =
      (Finset.univ.filter (fun a : Fin n => a.val ≤ i.val)) ×ˢ
      (Finset.univ.filter (fun b : Fin n => i.val ≤ b.val)) := by
    ext ⟨a, b⟩; simp
  rw [hprod, Finset.card_product]
  have hc1 : (Finset.univ.filter (fun a : Fin n => a.val ≤ i.val)).card = i.val + 1 := by
    have hbi : (Finset.univ.filter (fun a : Fin n => a.val ≤ i.val)).image Fin.val =
        Finset.range (i.val + 1) := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro hm; exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
  have hc2 : (Finset.univ.filter (fun b : Fin n => i.val ≤ b.val)).card = n - i.val := by
    have hbi : (Finset.univ.filter (fun b : Fin n => i.val ≤ b.val)).image (fun b => b.val - i.val) =
        Finset.range (n - i.val) := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨b, hb, rfl⟩; omega
      · intro hm; exact ⟨⟨m + i.val, by omega⟩, by dsimp; omega, by dsimp; omega⟩
    have hinj' : Set.InjOn (fun b : Fin n => b.val - i.val)
        ((Finset.univ.filter (fun b : Fin n => i.val ≤ b.val)) : Set _) := by
      intro x hx y hy h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      dsimp only at h
      exact Fin.ext (by omega)
    rw [← Finset.card_image_of_injOn hinj', hbi, Finset.card_range]
  rw [hc1, hc2, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.ofNat_sub i.isLt.le]

theorem typeA_opp (n : ℕ) (i : Fin n) : ((typeA n).opp i).val = n - 1 - i.val := rfl

theorem typeA_orbitCount (n : ℕ) : (typeA n).orbitCount = (n + 1) / 2 := by
  unfold CartanSystem.orbitCount CartanSystem.repSet
  have hbi : (Finset.univ.filter (fun i : Fin n => i ≤ (typeA n).opp i)).image Fin.val =
      Finset.range ((n + 1) / 2) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.le_iff_val_le_val, typeA_opp]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro hm; exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]

/-! ### The `SL₄` (`A₃`) height-12 illustration (`introduction.tex` L172–178) -/

/-- Self-dual dominant weights of `A₃` have fundamental coordinates `(a, b, a)` with
height `6a + 4b` and degree `2a + 2b`. -/
theorem sl4_selfDual_height_degree (c : Fin 3 → ℕ) (hsd : (typeA 3).DomSelfDual c) :
    c 2 = c 0 ∧
    (typeA 3).weightHeight (fun i => (c i : ℤ)) = 6 * (c 0 : ℤ) + 4 * (c 1 : ℤ) ∧
    (typeA 3).weightDegree (fun i => (c i : ℤ)) = 2 * (c 0 : ℤ) + 2 * (c 1 : ℤ) := by
  have h20 : c 2 = c 0 := by simpa [typeA, oppA] using hsd 0
  refine ⟨h20, ?_, ?_⟩
  · unfold CartanSystem.weightHeight
    rw [Fin.sum_univ_three, typeA_fundHeight, typeA_fundHeight, typeA_fundHeight]
    dsimp only; rw [h20]; norm_num; ring
  · unfold CartanSystem.weightDegree
    rw [Fin.sum_univ_three, typeA_fundDegree, typeA_fundDegree, typeA_fundDegree]
    dsimp only; rw [h20]; norm_num; ring

/-- The unique self-dual dominant weights of `A₃` (`SL₄`) of height `12` are `(2, 0, 2)`
(degree `4`) and `(0, 3, 0)` (degree `6`). -/
theorem sl4_height_twelve_solutions (c : Fin 3 → ℕ) (hsd : (typeA 3).DomSelfDual c) :
    (typeA 3).weightHeight (fun i => (c i : ℤ)) = 12 ↔
      (c 0 = 2 ∧ c 1 = 0 ∧ c 2 = 2 ∧ (typeA 3).weightDegree (fun i => (c i : ℤ)) = 4) ∨
      (c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ (typeA 3).weightDegree (fun i => (c i : ℤ)) = 6) := by
  obtain ⟨h20, hht, hdeg⟩ := sl4_selfDual_height_degree c hsd
  rw [hht, hdeg]
  omega

/-- Bridged to any simply connected reductive group `G` of type `A₃` (`SL₄`). -/
theorem sl4_group_height_twelve {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (ht : HasType d (typeA 3)) (sc : SimplyConnected ht) (x : d.Λ) :
    d.height x.val = 12 ↔
      (x.val = (2 : ℤ) • sc.omega 0 + (2 : ℤ) • sc.omega 2 ∧ d.degree x.val = 4) ∨
      (x.val = (3 : ℤ) • sc.omega 1 ∧ d.degree x.val = 6) := by
  let c : Fin 3 → ℕ := (sc.ΛEquiv red x).val
  have hsd : (typeA 3).DomSelfDual c := (sc.ΛEquiv red x).property
  have hwx : sc.weightEquiv x.val = fun i => (c i : ℤ) := by
    funext i
    exact (Int.toNat_of_nonneg (((sc.mem_Λ_iff red x.val).mp x.property).2 i)).symm
  have hht : d.height x.val = (typeA 3).weightHeight (fun i => (c i : ℤ)) := by
    rw [sc.height_eq_weightHeight red, hwx]
  have hdeg : d.degree x.val = (typeA 3).weightDegree (fun i => (c i : ℤ)) := by
    rw [sc.degree_eq_weightDegree red, hwx]
  have hxval : x.val = (c 0 : ℤ) • sc.omega 0 + (c 1 : ℤ) • sc.omega 1 + (c 2 : ℤ) • sc.omega 2 := by
    have := sc.weightEquiv.symm_apply_apply x.val
    rw [hwx, sc.weightEquiv_symm_apply, Fin.sum_univ_three] at this
    exact this.symm
  rw [hht, hdeg, sl4_height_twelve_solutions c hsd]
  constructor
  · rintro (⟨h0, h1, h2, hd⟩ | ⟨h0, h1, h2, hd⟩)
    · left; refine ⟨?_, hd⟩; rw [hxval, h0, h1, h2]; simp
    · right; refine ⟨?_, hd⟩; rw [hxval, h0, h1, h2]; simp
  · rintro (⟨heq, hd⟩ | ⟨heq, hd⟩)
    · left
      have hc := congrArg sc.weightEquiv heq
      rw [hwx, map_add, map_smul, map_smul, sc.weightEquiv_omega, sc.weightEquiv_omega] at hc
      have h0 : (c 0 : ℤ) = 2 := by simpa [unitVec] using congrFun hc 0
      have h1 : (c 1 : ℤ) = 0 := by simpa [unitVec] using congrFun hc 1
      have h2 : (c 2 : ℤ) = 2 := by simpa [unitVec] using congrFun hc 2
      exact ⟨by omega, by omega, by omega, hd⟩
    · right
      have hc := congrArg sc.weightEquiv heq
      rw [hwx, map_smul, sc.weightEquiv_omega] at hc
      have h0 : (c 0 : ℤ) = 0 := by simpa [unitVec] using congrFun hc 0
      have h1 : (c 1 : ℤ) = 3 := by simpa [unitVec] using congrFun hc 1
      have h2 : (c 2 : ℤ) = 0 := by simpa [unitVec] using congrFun hc 2
      exact ⟨by omega, by omega, by omega, hd⟩

end
end CharTwo.DegreeTable
