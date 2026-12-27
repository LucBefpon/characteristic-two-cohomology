import CharTwo.SymbolPGLEven
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Even-total-degree and split-even subalgebras of K[u₁, v₁, u₂, v₂]

We characterize membership in `Even4 K` (even total degree in all four
variables) and `Adj4 K = K[u₁², u₁v₁, v₁², u₂², u₂v₂, v₂²]` by support
parities, prove `Adj4 K < Even4 K < ⊤`, and compute their degree-2
dimensions `10` and `6`.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open MvPolynomial Algebra.TensorProduct

variable (K : Type) [Field K]

abbrev P4 := MvPolynomial (Fin 4) K
abbrev O4 := Local.origin (Fin 4) K

abbrev u1 : P4 K := X 0
abbrev v1 : P4 K := X 1
abbrev u2 : P4 K := X 2
abbrev v2 : P4 K := X 3

/-- The even-total-degree subalgebra of `K[u₁, v₁, u₂, v₂]`. -/
def Even4 : Subalgebra K (P4 K) :=
  Algebra.adjoin K (Set.range (fun p : Fin 4 × Fin 4 => (X p.1 : P4 K) * X p.2))

/-- The split-even subalgebra `K[u₁², u₁v₁, v₁², u₂², u₂v₂, v₂²]`. -/
def Adj4 : Subalgebra K (P4 K) :=
  Algebra.adjoin K {u1 K ^ 2, u1 K * v1 K, v1 K ^ 2, u2 K ^ 2, u2 K * v2 K, v2 K ^ 2}

theorem XX_mem_Even4 (i j : Fin 4) : (X i : P4 K) * X j ∈ Even4 K :=
  Algebra.subset_adjoin ⟨(i, j), rfl⟩

theorem u1_u2_mem_Even4 : u1 K * u2 K ∈ Even4 K := XX_mem_Even4 K 0 2

private theorem decompose_deg {ι : Type} {m : ι →₀ ℕ} {n : ℕ}
    (hm : Finsupp.degree m = n + 1) :
    ∃ (i : ι) (m' : ι →₀ ℕ), m = Finsupp.single i 1 + m' ∧ Finsupp.degree m' = n := by
  have hne : m ≠ 0 := fun h => by rw [h, map_zero] at hm; omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let m' := m - Finsupp.single i 1
  have hadd : Finsupp.single i 1 + m' = m := by
    ext j
    dsimp only [m']
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases h : i = j
    · subst h; simp; omega
    · simp [h]
  refine ⟨i, m', hadd.symm, ?_⟩
  have hd := congrArg Finsupp.degree hadd
  rw [map_add, Finsupp.degree_single, hm] at hd
  omega

private theorem even_monomial_mem {m : Fin 4 →₀ ℕ} (hm : Even (Finsupp.degree m)) (c : K) :
    monomial m c ∈ Even4 K := by
  obtain ⟨k, hk⟩ := hm
  rw [← two_mul] at hk
  induction k generalizing m c with
  | zero =>
    rw [mul_zero] at hk
    rw [(Finsupp.degree_eq_zero_iff m).mp hk, monomial_zero', C_eq_algebraMap]
    exact (Even4 K).algebraMap_mem c
  | succ k ih =>
    have h1 : Finsupp.degree m = (2 * k + 1) + 1 := by omega
    obtain ⟨i, m₁, rfl, hm₁⟩ := decompose_deg h1
    obtain ⟨j, m₂, rfl, hm₂⟩ := decompose_deg hm₁
    have hmul : monomial (Finsupp.single i 1 + (Finsupp.single j 1 + m₂)) c =
        monomial m₂ c * ((X i : P4 K) * X j) := by
      rw [X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
      congr 1
      rw [add_comm m₂, add_assoc]
    rw [hmul]
    exact (Even4 K).mul_mem (ih c hm₂) (XX_mem_Even4 K i j)

theorem mem_Even4_iff (p : P4 K) :
    p ∈ Even4 K ↔ ∀ m ∈ p.support, Even (Finsupp.degree m) := by
  constructor
  · intro hp
    let S : Subalgebra K (P4 K) :=
      { carrier := {q | ∀ m ∈ q.support, Even (Finsupp.degree m)}
        mul_mem' := fun {a b} ha hb m hm => by
          rw [mem_support_iff, coeff_mul] at hm
          obtain ⟨⟨x, y⟩, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
          rw [Finset.mem_antidiagonal] at hxy
          have hx : a.coeff x ≠ 0 := left_ne_zero_of_mul hne
          have hy : b.coeff y ≠ 0 := right_ne_zero_of_mul hne
          rw [← hxy, map_add]
          exact (ha x (mem_support_iff.mpr hx)).add (hb y (mem_support_iff.mpr hy))
        one_mem' := fun m hm => by
          rw [show (1 : P4 K) = C 1 from rfl, mem_support_iff, coeff_C] at hm
          have hm0 : m = 0 := by by_contra h; exact hm (ite_eq_right (Ne.symm h))
          rw [hm0, map_zero]; exact Even.zero
        add_mem' := fun {a b} ha hb m hm => by
          rcases Finset.mem_union.mp (support_add hm) with h | h
          · exact ha m h
          · exact hb m h
        zero_mem' := fun m hm => by simp at hm
        algebraMap_mem' := fun r m hm => by
          rw [← C_eq_algebraMap, mem_support_iff, coeff_C] at hm
          have hm0 : m = 0 := by by_contra h; exact hm (ite_eq_right (Ne.symm h))
          rw [hm0, map_zero]; exact Even.zero }
    have hle : Even4 K ≤ S := by
      apply Algebra.adjoin_le
      rintro _ ⟨⟨i, j⟩, rfl⟩ m hm
      dsimp only at hm
      have hmul : (X i : P4 K) * X j = monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
        rw [X, X, monomial_mul_monomial, mul_one]
      rw [hmul, mem_support_iff, coeff_monomial] at hm
      have heq : Finsupp.single i 1 + Finsupp.single j 1 = m := by
        by_contra h; exact hm (ite_eq_right h)
      rw [← heq, map_add, Finsupp.degree_single, Finsupp.degree_single]
      exact ⟨1, rfl⟩
    exact hle hp
  · intro hp
    rw [p.as_sum]
    exact (Even4 K).sum_mem fun m hm => even_monomial_mem K (hp m hm) (p.coeff m)

private theorem adj_monomial_mem {m : Fin 4 →₀ ℕ}
    (h1 : Even (m 0 + m 1)) (h2 : Even (m 2 + m 3)) (c : K) :
    monomial m c ∈ Adj4 K := by
  have hmem00 : (X 0 : P4 K) * X 0 ∈ Adj4 K := by
    rw [← pow_two]; exact Algebra.subset_adjoin (by simp)
  have hmem01 : (X 0 : P4 K) * X 1 ∈ Adj4 K := Algebra.subset_adjoin (by simp)
  have hmem11 : (X 1 : P4 K) * X 1 ∈ Adj4 K := by
    rw [← pow_two]; exact Algebra.subset_adjoin (by simp)
  have hmem22 : (X 2 : P4 K) * X 2 ∈ Adj4 K := by
    rw [← pow_two]; exact Algebra.subset_adjoin (by simp)
  have hmem23 : (X 2 : P4 K) * X 3 ∈ Adj4 K := Algebra.subset_adjoin (by simp)
  have hmem33 : (X 3 : P4 K) * X 3 ∈ Adj4 K := by
    rw [← pow_two]; exact Algebra.subset_adjoin (by simp)
  have pair12 (a b : ℕ) (hab : Even (a + b)) :
      (X 0 : P4 K) ^ a * X 1 ^ b ∈ Adj4 K := by
    obtain ⟨k, hk⟩ := hab
    induction k generalizing a b with
    | zero =>
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      rw [ha, hb, pow_zero, pow_zero, mul_one]; exact (Adj4 K).one_mem
    | succ k ih =>
      by_cases ha2 : 2 ≤ a
      · have h := ih (a - 2) b (by omega)
        have heq : (X 0 : P4 K) ^ a * X 1 ^ b =
            ((X 0 : P4 K) ^ (a - 2) * X 1 ^ b) * ((X 0 : P4 K) * X 0) := by
          have : a = (a - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add, pow_two]
          ring
        rw [heq]; exact (Adj4 K).mul_mem h hmem00
      · by_cases hb2 : 2 ≤ b
        · have h := ih a (b - 2) (by omega)
          have heq : (X 0 : P4 K) ^ a * X 1 ^ b =
              ((X 0 : P4 K) ^ a * X 1 ^ (b - 2)) * ((X 1 : P4 K) * X 1) := by
            have : b = (b - 2) + 2 := by omega
            conv_lhs => rw [this, pow_add, pow_two]
            ring
          rw [heq]; exact (Adj4 K).mul_mem h hmem11
        · have ha1 : a = 1 := by omega
          have hb1 : b = 1 := by omega
          rw [ha1, hb1, pow_one, pow_one]; exact hmem01
  have pair34 (a b : ℕ) (hab : Even (a + b)) :
      (X 2 : P4 K) ^ a * X 3 ^ b ∈ Adj4 K := by
    obtain ⟨k, hk⟩ := hab
    induction k generalizing a b with
    | zero =>
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      rw [ha, hb, pow_zero, pow_zero, mul_one]; exact (Adj4 K).one_mem
    | succ k ih =>
      by_cases ha2 : 2 ≤ a
      · have h := ih (a - 2) b (by omega)
        have heq : (X 2 : P4 K) ^ a * X 3 ^ b =
            ((X 2 : P4 K) ^ (a - 2) * X 3 ^ b) * ((X 2 : P4 K) * X 2) := by
          have : a = (a - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add, pow_two]
          ring
        rw [heq]; exact (Adj4 K).mul_mem h hmem22
      · by_cases hb2 : 2 ≤ b
        · have h := ih a (b - 2) (by omega)
          have heq : (X 2 : P4 K) ^ a * X 3 ^ b =
              ((X 2 : P4 K) ^ a * X 3 ^ (b - 2)) * ((X 3 : P4 K) * X 3) := by
            have : b = (b - 2) + 2 := by omega
            conv_lhs => rw [this, pow_add, pow_two]
            ring
          rw [heq]; exact (Adj4 K).mul_mem h hmem33
        · have ha1 : a = 1 := by omega
          have hb1 : b = 1 := by omega
          rw [ha1, hb1, pow_one, pow_one]; exact hmem23
  have hm : monomial m c = C c * (((X 0 : P4 K) ^ m 0 * X 1 ^ m 1) * ((X 2 : P4 K) ^ m 2 * X 3 ^ m 3)) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
    ring
  rw [hm, C_eq_algebraMap]
  exact (Adj4 K).mul_mem ((Adj4 K).algebraMap_mem c)
    ((Adj4 K).mul_mem (pair12 _ _ h1) (pair34 _ _ h2))

theorem mem_Adj4_iff (p : P4 K) :
    p ∈ Adj4 K ↔ ∀ m ∈ p.support, Even (m 0 + m 1) ∧ Even (m 2 + m 3) := by
  constructor
  · intro hp
    let S : Subalgebra K (P4 K) :=
      { carrier := {q | ∀ m ∈ q.support, Even (m 0 + m 1) ∧ Even (m 2 + m 3)}
        mul_mem' := fun {a b} ha hb m hm => by
          rw [mem_support_iff, coeff_mul] at hm
          obtain ⟨⟨x, y⟩, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
          rw [Finset.mem_antidiagonal] at hxy
          have hx := ha x (mem_support_iff.mpr (left_ne_zero_of_mul hne))
          have hy := hb y (mem_support_iff.mpr (right_ne_zero_of_mul hne))
          rw [← hxy, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
          exact ⟨by rw [add_add_add_comm]; exact hx.1.add hy.1,
                 by rw [add_add_add_comm]; exact hx.2.add hy.2⟩
        one_mem' := fun m hm => by
          rw [show (1 : P4 K) = C 1 from rfl, mem_support_iff, coeff_C] at hm
          have hm0 : m = 0 := by by_contra h; exact hm (ite_eq_right (Ne.symm h))
          rw [hm0]; simp
        add_mem' := fun {a b} ha hb m hm => by
          rcases Finset.mem_union.mp (support_add hm) with h | h
          · exact ha m h
          · exact hb m h
        zero_mem' := fun m hm => by simp at hm
        algebraMap_mem' := fun r m hm => by
          rw [← C_eq_algebraMap, mem_support_iff, coeff_C] at hm
          have hm0 : m = 0 := by by_contra h; exact hm (ite_eq_right (Ne.symm h))
          rw [hm0]; simp }
    have hle : Adj4 K ≤ S := by
      apply Algebra.adjoin_le
      have hpair (i j : Fin 4)
          (h1 : Even ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 4 →₀ ℕ) 0 +
            (Finsupp.single i 1 + Finsupp.single j 1 : Fin 4 →₀ ℕ) 1))
          (h2 : Even ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 4 →₀ ℕ) 2 +
            (Finsupp.single i 1 + Finsupp.single j 1 : Fin 4 →₀ ℕ) 3)) :
          (X i : P4 K) * X j ∈ S := by
        intro m hm
        have hmul : (X i : P4 K) * X j = monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
          rw [X, X, monomial_mul_monomial, mul_one]
        rw [hmul, mem_support_iff, coeff_monomial] at hm
        have heq : Finsupp.single i 1 + Finsupp.single j 1 = m := by
          by_contra h; exact hm (ite_eq_right h)
        rw [← heq]
        exact ⟨h1, h2⟩
      rintro z (rfl | rfl | rfl | rfl | rfl | h)
      · rw [pow_two]; exact hpair 0 0 (by simp) (by simp)
      · exact hpair 0 1 (by simp) (by simp)
      · rw [pow_two]; exact hpair 1 1 (by simp) (by simp)
      · rw [pow_two]; exact hpair 2 2 (by simp) (by simp)
      · exact hpair 2 3 (by simp) (by simp)
      · rw [Set.mem_singleton_iff.mp h, pow_two]; exact hpair 3 3 (by simp) (by simp)
    exact hle hp
  · intro hp
    rw [p.as_sum]
    exact (Adj4 K).sum_mem fun m hm => adj_monomial_mem K (hp m hm).1 (hp m hm).2 (p.coeff m)

theorem Adj4_le_Even4 : Adj4 K ≤ Even4 K := by
  intro p hp
  rw [mem_Even4_iff]
  intro m hm
  have ⟨h1, h2⟩ := (mem_Adj4_iff K p).mp hp m hm
  have hd : Finsupp.degree m = (m 0 + m 1) + (m 2 + m 3) := by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_four]
    ring
  rw [hd]
  exact h1.add h2

theorem u1_u2_not_mem_Adj4 : u1 K * u2 K ∉ Adj4 K := by
  intro h
  have hmul : u1 K * u2 K = monomial (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1) (1 : K) := by
    rw [u1, u2, X, X, monomial_mul_monomial, mul_one]
  have hsupp : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ∈ (u1 K * u2 K).support := by
    rw [hmul, mem_support_iff, coeff_monomial, ite_eq_left rfl]
    exact one_ne_zero
  have h1 := ((mem_Adj4_iff K _).mp h _ hsupp).1
  simp at h1

theorem Adj4_lt_Even4 : Adj4 K < Even4 K :=
  lt_of_le_of_ne (Adj4_le_Even4 K) fun he => u1_u2_not_mem_Adj4 K (he ▸ u1_u2_mem_Even4 K)

theorem Even4_lt_top : Even4 K < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro h
  have hmem : u1 K ∈ Even4 K := by rw [h]; trivial
  have hsupp : Finsupp.single (0 : Fin 4) 1 ∈ (u1 K).support := by
    rw [u1, X, mem_support_iff, coeff_monomial, ite_eq_left rfl]; exact one_ne_zero
  have he := (mem_Even4_iff K _).mp hmem _ hsupp
  rw [Finsupp.degree_single] at he
  exact (by decide : ¬ Even 1) he

private theorem hom_degree_eq {n : ℕ} {p : P4 K} (hp : p.IsHomogeneous n)
    {m : Fin 4 →₀ ℕ} (hm : m ∈ p.support) : Finsupp.degree m = n :=
  Int.natCast_inj.mp (Vertex.hom_nat.mpr hp (mem_support_iff.mp hm))

theorem homogeneous_Even4_iff {n : ℕ} {p : P4 K} (hp : p.IsHomogeneous n) :
    p ∈ Even4 K ↔ Even n ∨ p = 0 := by
  rw [mem_Even4_iff]
  constructor
  · intro h
    by_cases hp0 : p = 0
    · exact Or.inr hp0
    · obtain ⟨m, hm⟩ := support_nonempty.mpr hp0
      exact Or.inl ((hom_degree_eq K hp hm) ▸ h m hm)
  · rintro (hn | rfl) m hm
    · exact (hom_degree_eq K hp hm) ▸ hn
    · simp at hm

theorem odd_zero_Even4 {n : ℕ} (hn : Odd n) {p : P4 K} (hp : p.IsHomogeneous n)
    (he : p ∈ Even4 K) : p = 0 :=
  ((homogeneous_Even4_iff K hp).mp he).resolve_left (Nat.not_even_iff_odd.mpr hn)

theorem odd_zero_Adj4 {n : ℕ} (hn : Odd n) {p : P4 K} (hp : p.IsHomogeneous n)
    (he : p ∈ Adj4 K) : p = 0 :=
  odd_zero_Even4 K hn hp (Adj4_le_Even4 K he)

/-- Degree-2 subspace of `Even4 K` (dimension 10). -/
def Even4Deg2 : Submodule K (Even4 K) where
  carrier := {p | p.val.IsHomogeneous 2}
  add_mem' := IsHomogeneous.add
  zero_mem' := isHomogeneous_zero _ _ _
  smul_mem' r _ hp := by
    change (r • _ : P4 K).IsHomogeneous 2
    rw [← C_mul']
    simpa only [zero_add] using (isHomogeneous_C (Fin 4) r).mul hp

/-- Degree-2 subspace of `Adj4 K` (dimension 6). -/
def Adj4Deg2 : Submodule K (Adj4 K) where
  carrier := {p | p.val.IsHomogeneous 2}
  add_mem' := IsHomogeneous.add
  zero_mem' := isHomogeneous_zero _ _ _
  smul_mem' r _ hp := by
    change (r • _ : P4 K).IsHomogeneous 2
    rw [← C_mul']
    simpa only [zero_add] using (isHomogeneous_C (Fin 4) r).mul hp

private abbrev Pair4 := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}

private abbrev AdjPair4 :=
  {p : Pair4 // (p.val.1.val < 2 ∧ p.val.2.val < 2) ∨ (2 ≤ p.val.1.val ∧ 2 ≤ p.val.2.val)}

private def pairExp (p : Pair4) : Fin 4 →₀ ℕ :=
  Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1

private theorem pairExp_apply (p : Pair4) (k : Fin 4) :
    pairExp p k = (if p.val.1 = k then 1 else 0) + (if p.val.2 = k then 1 else 0) := by
  simp [pairExp, Finsupp.single_apply]

private theorem pairExp_injective : Function.Injective pairExp := by
  intro p q h
  apply Subtype.ext
  rcases p with ⟨⟨i₁, j₁⟩, hij₁⟩
  rcases q with ⟨⟨i₂, j₂⟩, hij₂⟩
  have hpos (k : Fin 4) : 0 < pairExp ⟨(i₁, j₁), hij₁⟩ k ↔ k = i₁ ∨ k = j₁ := by
    rw [pairExp_apply]
    constructor
    · intro hp; by_contra hn; push Not at hn
      simp [Ne.symm hn.1, Ne.symm hn.2] at hp
    · rintro (rfl | rfl) <;> simp
  have hpos' (k : Fin 4) : 0 < pairExp ⟨(i₂, j₂), hij₂⟩ k ↔ k = i₂ ∨ k = j₂ := by
    rw [pairExp_apply]
    constructor
    · intro hp; by_contra hn; push Not at hn
      simp [Ne.symm hn.1, Ne.symm hn.2] at hp
    · rintro (rfl | rfl) <;> simp
  have hs (k : Fin 4) : (k = i₁ ∨ k = j₁) ↔ (k = i₂ ∨ k = j₂) := by
    rw [← hpos, ← hpos', h]
  have hi1 : i₁ = i₂ ∨ i₁ = j₂ := (hs i₁).mp (Or.inl rfl)
  have hj1 : j₁ = i₂ ∨ j₁ = j₂ := (hs j₁).mp (Or.inr rfl)
  have hi2 : i₂ = i₁ ∨ i₂ = j₁ := (hs i₂).mpr (Or.inl rfl)
  have hj2 : j₂ = i₁ ∨ j₂ = j₁ := (hs j₂).mpr (Or.inr rfl)
  have he1 : i₁ = i₂ := le_antisymm
    (by rcases hi2 with h' | h'; exact le_of_eq h'.symm; exact h' ▸ hij₁)
    (by rcases hi1 with h' | h'; exact le_of_eq h'.symm; exact h' ▸ hij₂)
  have he2 : j₁ = j₂ := le_antisymm
    (by rcases hj1 with h' | h'; exact h' ▸ hij₂; exact le_of_eq h')
    (by rcases hj2 with h' | h'; exact h' ▸ hij₁; exact le_of_eq h')
  exact Prod.ext he1 he2

private theorem degree_two_eq_pairExp {m : Fin 4 →₀ ℕ} (hm : Finsupp.degree m = 2) :
    ∃ p : Pair4, pairExp p = m := by
  obtain ⟨i, m₁, rfl, hm₁⟩ := decompose_deg hm
  obtain ⟨j, m₂, rfl, hm₂⟩ := decompose_deg hm₁
  rw [(Finsupp.degree_eq_zero_iff m₂).mp hm₂, add_zero]
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, rfl⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, add_comm _ _⟩

theorem finrank_Even4Deg2 : Module.finrank K (Even4Deg2 K) = 10 := by
  let bFun : Pair4 → Even4Deg2 K := fun p =>
    ⟨⟨(X p.val.1 : P4 K) * X p.val.2, XX_mem_Even4 K p.val.1 p.val.2⟩,
      (isHomogeneous_X K _).mul (isHomogeneous_X K _)⟩
  let f : (Pair4 → K) →ₗ[K] Even4Deg2 K :=
    { toFun := fun c => ∑ p, c p • bFun p
      map_add' := fun c d => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum] }
  have hval (c : Pair4 → K) :
      ((f c : Even4Deg2 K).val : P4 K) = ∑ p : Pair4, monomial (pairExp p) (c p) := by
    change ∑ p : Pair4, c p • ((X p.val.1 : P4 K) * X p.val.2) = _
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [X, X, monomial_mul_monomial, mul_one, ← C_mul', C_mul_monomial, mul_one]
    rfl
  have hbij : Function.Bijective f := by
    constructor
    · intro c d he
      have h' : ((f c : Even4Deg2 K).val : P4 K) = ((f d : Even4Deg2 K).val : P4 K) :=
        congrArg (fun x : Even4Deg2 K => x.val.val) he
      rw [hval, hval] at h'
      funext p
      have hc := congrArg (fun q : P4 K => q.coeff (pairExp p)) h'
      simp only [coeff_sum, coeff_monomial] at hc
      rw [Finset.sum_eq_single p (fun q _ hne => ite_eq_right (fun h => hne (pairExp_injective h)))
            (fun h => absurd (Finset.mem_univ p) h),
          Finset.sum_eq_single p (fun q _ hne => ite_eq_right (fun h => hne (pairExp_injective h)))
            (fun h => absurd (Finset.mem_univ p) h),
          ite_eq_left rfl, ite_eq_left rfl] at hc
      exact hc
    · intro x
      refine ⟨fun p => x.val.val.coeff (pairExp p), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      rw [hval]
      ext m
      rw [coeff_sum]
      by_cases hm : m ∈ x.val.val.support
      · obtain ⟨p, rfl⟩ := degree_two_eq_pairExp (hom_degree_eq K x.prop hm)
        rw [Finset.sum_eq_single p (fun q _ hne => by
              rw [coeff_monomial, ite_eq_right (fun h => hne (pairExp_injective h))])
            (fun h => absurd (Finset.mem_univ p) h), coeff_monomial, ite_eq_left rfl]
      · rw [notMem_support_iff.mp hm]
        apply Finset.sum_eq_zero
        intro p _
        rw [coeff_monomial]
        split
        next heq => rw [heq]; exact notMem_support_iff.mp hm
        next => rfl
  let e : (Pair4 → K) ≃ₗ[K] Even4Deg2 K := LinearEquiv.ofBijective f hbij
  rw [← e.finrank_eq, Module.finrank_pi]
  decide

private theorem pairExp_adj_iff (p : Pair4) :
    (Even (pairExp p 0 + pairExp p 1) ∧ Even (pairExp p 2 + pairExp p 3)) ↔
    ((p.val.1.val < 2 ∧ p.val.2.val < 2) ∨ (2 ≤ p.val.1.val ∧ 2 ≤ p.val.2.val)) := by
  have h1 (i : Fin 4) : (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) =
      if i.val < 2 then 1 else 0 := by fin_cases i <;> decide
  have h2 (i : Fin 4) : (if i = 2 then 1 else 0) + (if i = 3 then 1 else 0) =
      if 2 ≤ i.val then 1 else 0 := by fin_cases i <;> decide
  have ha : pairExp p 0 + pairExp p 1 =
      (if p.val.1.val < 2 then 1 else 0) + (if p.val.2.val < 2 then 1 else 0) := by
    rw [pairExp_apply, pairExp_apply, add_add_add_comm, h1, h1]
  have hb : pairExp p 2 + pairExp p 3 =
      (if 2 ≤ p.val.1.val then 1 else 0) + (if 2 ≤ p.val.2.val then 1 else 0) := by
    rw [pairExp_apply, pairExp_apply, add_add_add_comm, h2, h2]
  rw [ha, hb]
  by_cases h1lt : p.val.1.val < 2 <;> by_cases h2lt : p.val.2.val < 2
  · simp [h1lt, h2lt, show ¬ (2 ≤ p.val.1.val) by omega, show ¬ (2 ≤ p.val.2.val) by omega]
  · simp [h1lt, h2lt, show ¬ (2 ≤ p.val.1.val) by omega, show 2 ≤ p.val.2.val by omega]
  · simp [h1lt, h2lt, show 2 ≤ p.val.1.val by omega, show ¬ (2 ≤ p.val.2.val) by omega]
  · simp [h1lt, h2lt, show 2 ≤ p.val.1.val by omega, show 2 ≤ p.val.2.val by omega]

theorem finrank_Adj4Deg2 : Module.finrank K (Adj4Deg2 K) = 6 := by
  have hmem (p : AdjPair4) : (X p.val.val.1 : P4 K) * X p.val.val.2 ∈ Adj4 K := by
    rw [mem_Adj4_iff]
    intro m hm
    have hmul : (X p.val.val.1 : P4 K) * X p.val.val.2 = monomial (pairExp p.val) 1 := by
      rw [X, X, monomial_mul_monomial, mul_one]; rfl
    rw [hmul, mem_support_iff, coeff_monomial] at hm
    have heq : pairExp p.val = m := by by_contra h; exact hm (ite_eq_right h)
    rw [← heq]
    exact (pairExp_adj_iff p.val).mpr p.prop
  let bFun : AdjPair4 → Adj4Deg2 K := fun p =>
    ⟨⟨(X p.val.val.1 : P4 K) * X p.val.val.2, hmem p⟩,
      (isHomogeneous_X K _).mul (isHomogeneous_X K _)⟩
  let f : (AdjPair4 → K) →ₗ[K] Adj4Deg2 K :=
    { toFun := fun c => ∑ p, c p • bFun p
      map_add' := fun c d => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum] }
  have hval (c : AdjPair4 → K) :
      ((f c : Adj4Deg2 K).val : P4 K) = ∑ p : AdjPair4, monomial (pairExp p.val) (c p) := by
    change ∑ p : AdjPair4, c p • ((X p.val.val.1 : P4 K) * X p.val.val.2) = _
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [X, X, monomial_mul_monomial, mul_one, ← C_mul', C_mul_monomial, mul_one]
    rfl
  have hbij : Function.Bijective f := by
    constructor
    · intro c d he
      have h' : ((f c : Adj4Deg2 K).val : P4 K) = ((f d : Adj4Deg2 K).val : P4 K) :=
        congrArg (fun x : Adj4Deg2 K => x.val.val) he
      rw [hval, hval] at h'
      funext p
      have hc := congrArg (fun q : P4 K => q.coeff (pairExp p.val)) h'
      simp only [coeff_sum, coeff_monomial] at hc
      rw [Finset.sum_eq_single p
            (fun q _ hne => ite_eq_right (fun h => hne (Subtype.ext (pairExp_injective h))))
            (fun h => absurd (Finset.mem_univ p) h),
          Finset.sum_eq_single p
            (fun q _ hne => ite_eq_right (fun h => hne (Subtype.ext (pairExp_injective h))))
            (fun h => absurd (Finset.mem_univ p) h),
          ite_eq_left rfl, ite_eq_left rfl] at hc
      exact hc
    · intro x
      refine ⟨fun p => x.val.val.coeff (pairExp p.val), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      rw [hval]
      ext m
      rw [coeff_sum]
      by_cases hm : m ∈ x.val.val.support
      · obtain ⟨p, rfl⟩ := degree_two_eq_pairExp (hom_degree_eq K x.prop hm)
        let p' : AdjPair4 := ⟨p, (pairExp_adj_iff p).mp ((mem_Adj4_iff K _).mp x.val.prop _ hm)⟩
        rw [Finset.sum_eq_single p'
              (fun q _ hne => by
                rw [coeff_monomial, ite_eq_right (fun h => hne (Subtype.ext (pairExp_injective h)))])
              (fun h => absurd (Finset.mem_univ p') h),
            coeff_monomial, ite_eq_left rfl]
      · rw [notMem_support_iff.mp hm]
        apply Finset.sum_eq_zero
        intro p _
        rw [coeff_monomial]
        split
        next heq => rw [heq]; exact notMem_support_iff.mp hm
        next => rfl
  let e : (AdjPair4 → K) ≃ₗ[K] Adj4Deg2 K := LinearEquiv.ofBijective f hbij
  rw [← e.finrank_eq, Module.finrank_pi]
  decide

/-- Tensor product of two two-variable polynomial algebras as `K[u₁, v₁, u₂, v₂]`. -/
def polyTensorEquiv : SL2.P K ⊗[K] SL2.P K ≃ₐ[K] P4 K :=
  AlgEquiv.ofAlgHom
    (productMap (aeval ![u1 K, v1 K]) (aeval ![u2 K, v2 K]))
    (aeval ![(X 0 : SL2.P K) ⊗ₜ[K] 1, (X 1 : SL2.P K) ⊗ₜ[K] 1,
             (1 : SL2.P K) ⊗ₜ[K] X 0, (1 : SL2.P K) ⊗ₜ[K] X 1])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      fin_cases i <;> simp [productMap_apply_tmul, u1, v1, u2, v2])
    (by
      apply AlgHom.ext
      intro t
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul p q =>
        have h1 : (aeval ![(X 0 : SL2.P K) ⊗ₜ[K] 1, (X 1 : SL2.P K) ⊗ₜ[K] 1,
            (1 : SL2.P K) ⊗ₜ[K] X 0, (1 : SL2.P K) ⊗ₜ[K] X 1]).comp (aeval ![u1 K, v1 K]) =
            includeLeft (R := K) (S := K) (A := SL2.P K) (B := SL2.P K) := by
          apply MvPolynomial.algHom_ext
          intro i
          fin_cases i <;> simp [u1, v1]
        have h2 : (aeval ![(X 0 : SL2.P K) ⊗ₜ[K] 1, (X 1 : SL2.P K) ⊗ₜ[K] 1,
            (1 : SL2.P K) ⊗ₜ[K] X 0, (1 : SL2.P K) ⊗ₜ[K] X 1]).comp (aeval ![u2 K, v2 K]) =
            includeRight (R := K) (A := SL2.P K) (B := SL2.P K) := by
          apply MvPolynomial.algHom_ext
          intro i
          fin_cases i <;> simp [u2, v2]
        rw [AlgHom.comp_apply, AlgHom.id_apply, productMap_apply_tmul, map_mul]
        have hp := DFunLike.congr_fun h1 p
        have hq := DFunLike.congr_fun h2 q
        rw [AlgHom.comp_apply, includeLeft_apply] at hp
        rw [AlgHom.comp_apply, includeRight_apply] at hq
        rw [hp, hq, tmul_mul_tmul, mul_one, one_mul])

theorem polyTensorEquiv_tmul (p q : SL2.P K) :
    polyTensorEquiv K (p ⊗ₜ[K] q) = aeval ![u1 K, v1 K] p * aeval ![u2 K, v2 K] q :=
  productMap_apply_tmul _ _ p q

end
end CharTwo.Coupled
