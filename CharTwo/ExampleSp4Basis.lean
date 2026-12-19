import CharTwo.ExampleSp4Presentation
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Diamond-lemma free basis and extension lemma for `B' K`

Using the cyclic mod-5 pentagon presentation `Pent K ≃ₐ[K] B' K` over
`SPoly K = K[s₀, s₁ = s₃, s₂, s₄]`, we prove Bergman's diamond lemma directly:
1. `B' K` is a free `SPoly K`-module (`nfEquiv : B' K ≃ₗ[SPoly K] (NF →₀ SPoly K)`)
   with basis the monomials in `b₀, …, b₄` having no cyclically consecutive indices.
2. Every nonzero element of `SPoly K` (in particular `s₀ s₁ = v₀ p₀₁`,
   `s₄ s₂ = v₃ p₁₂`, and their product `s₀ s₁ s₄ s₂`) is a nonzerodivisor in `B' K`.
3. Extension lemma (`degrees.tex`, L560–567):
   - Direct divisibility form: `(s₄ s₂)^k * a₁ = (s₀ s₁)^m * a₂ → ∃ b, a₁ = (s₀ s₁)^m * b`.
   - Localization form: `B'_{s₀ s₁} ∩ B'_{s₄ s₂} = B'` inside `Localization.Away (s₀ s₁ s₄ s₂)`.
4. Exact bidegree compatibility and degree-2 dimensions: `dim B'_{1,0} = 4`,
   `dim B'_{2,0} = 10`, `dim B'_{0,1} = 5`, and `dim B'_2 = 15`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open MvPolynomial

/-- Monomial exponents in the five pentagon diagonals `b₀, …, b₄`. -/
abbrev BMon := ZMod 5 →₀ ℕ

/-- Total `b`-degree of a diagonal monomial. -/
def bWeight (m : BMon) : ℕ := ∑ i : ZMod 5, m i

/-- A diagonal monomial is reduced iff no two cyclically adjacent indices occur. -/
def IsReduced (m : BMon) : Prop := ∀ i : ZMod 5, m i = 0 ∨ m (i + 1) = 0

instance : DecidablePred IsReduced := fun _ => inferInstanceAs (Decidable (∀ _ : ZMod 5, _))

/-- Basis index of reduced (nonconsecutive) diagonal monomials. -/
abbrev NF := {m : BMon // IsReduced m}

/-- Subtract one copy of `e_i + e_{i+1}`. -/
def subPair (m : BMon) (i : ZMod 5) : BMon :=
  m - Finsupp.single i 1 - Finsupp.single (i + 1) 1

/-- Replace one copy of `e_i + e_{i+1}` by `e_{i+3}`. -/
def repPair (m : BMon) (i : ZMod 5) : BMon :=
  subPair m i + Finsupp.single (i + 3) 1

private theorem zmod5_cases (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem zmod5_ne_add_one (i : ZMod 5) : i ≠ i + 1 := by
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem zmod5_add_eq (i : ZMod 5) :
    i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 ∧ i + 3 + 1 = i + 4 ∧ i + 4 + 1 = i ∧
    i + 1 + 3 = i + 4 ∧ i - 1 = i + 4 := by
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem zmod5_distinct (i : ZMod 5) :
    i ≠ i + 1 ∧ i ≠ i + 2 ∧ i ≠ i + 3 ∧ i ≠ i + 4 ∧
    i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 1 ≠ i + 4 ∧
    i + 2 ≠ i + 3 ∧ i + 2 ≠ i + 4 ∧ i + 3 ≠ i + 4 := by
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem subPair_apply (m : BMon) (i j : ZMod 5) :
    subPair m i j =
      if j = i then m i - 1 else if j = i + 1 then m (i + 1) - 1 else m j := by
  simp only [subPair, Finsupp.tsub_apply, Finsupp.single_apply]
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  by_cases h1 : j = i
  · subst h1; simp [h10]
  · by_cases h2 : j = i + 1
    · subst h2; simp [h10]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private theorem repPair_apply (m : BMon) (i j : ZMod 5) :
    repPair m i j = subPair m i j + if j = i + 3 then 1 else 0 := by
  simp [repPair, Finsupp.add_apply, Finsupp.single_apply, eq_comm]

private theorem bWeight_subPair {m : BMon} {i : ZMod 5} (hi : 1 ≤ m i ∧ 1 ≤ m (i + 1)) :
    bWeight (subPair m i) + 2 = bWeight m := by
  have h1 : subPair m i + (Finsupp.single i 1 + Finsupp.single (i + 1) 1) = m := by
    ext j
    rw [Finsupp.add_apply, Finsupp.add_apply, subPair_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    have h10 : (1 : ZMod 5) ≠ 0 := by decide
    by_cases hj1 : j = i
    · subst hj1; simp [h10]; omega
    · by_cases hj2 : j = i + 1
      · subst hj2; simp [h10]; omega
      · simp [hj1, hj2, Ne.symm hj1, Ne.symm hj2]
  have hsum : bWeight (subPair m i) +
      bWeight (Finsupp.single i 1 + Finsupp.single (i + 1) 1) = bWeight m := by
    conv_rhs => rw [← h1]
    simp [bWeight, Finset.sum_add_distrib]
  have h2 : bWeight (Finsupp.single i 1 + Finsupp.single (i + 1) 1) = 2 := by
    simp only [bWeight, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  rw [h2] at hsum
  exact hsum

private theorem bWeight_repPair {m : BMon} {i : ZMod 5} (hi : 1 ≤ m i ∧ 1 ≤ m (i + 1)) :
    bWeight (repPair m i) + 1 = bWeight m := by
  have h1 : bWeight (repPair m i) = bWeight (subPair m i) + 1 := by
    simp only [bWeight, repPair, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
    rw [Finset.sum_ite_eq]
    simp
  have h2 := bWeight_subPair hi
  omega

private theorem bWeight_subPair_lt {m : BMon} {i : ZMod 5} (hi : 1 ≤ m i ∧ 1 ≤ m (i + 1)) :
    bWeight (subPair m i) < bWeight m := by
  have := bWeight_subPair hi; omega

private theorem bWeight_repPair_lt {m : BMon} {i : ZMod 5} (hi : 1 ≤ m i ∧ 1 ≤ m (i + 1)) :
    bWeight (repPair m i) < bWeight m := by
  have := bWeight_repPair hi; omega

/-- Deterministic choice of a first reducible consecutive pair in `m`. -/
def findPair (m : BMon) : Option (ZMod 5) :=
  if 1 ≤ m 0 ∧ 1 ≤ m 1 then some 0
  else if 1 ≤ m 1 ∧ 1 ≤ m 2 then some 1
  else if 1 ≤ m 2 ∧ 1 ≤ m 3 then some 2
  else if 1 ≤ m 3 ∧ 1 ≤ m 4 then some 3
  else if 1 ≤ m 4 ∧ 1 ≤ m 0 then some 4
  else none

private theorem findPair_none {m : BMon} (h : findPair m = none) : IsReduced m := by
  intro i
  unfold findPair at h
  split_ifs at h with h0 h1 h2 h3 h4
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
  · change m 0 = 0 ∨ m 1 = 0; omega
  · change m 1 = 0 ∨ m 2 = 0; omega
  · change m 2 = 0 ∨ m 3 = 0; omega
  · change m 3 = 0 ∨ m 4 = 0; omega
  · change m 4 = 0 ∨ m 0 = 0; omega

private theorem findPair_some {m : BMon} {i : ZMod 5} (h : findPair m = some i) :
    1 ≤ m i ∧ 1 ≤ m (i + 1) := by
  unfold findPair at h
  split_ifs at h with h0 h1 h2 h3 h4
  · rcases Option.some.inj h with rfl; exact h0
  · rcases Option.some.inj h with rfl; exact h1
  · rcases Option.some.inj h with rfl; exact h2
  · rcases Option.some.inj h with rfl; exact h3
  · rcases Option.some.inj h with rfl; exact h4

variable (K : Type) [Field K]

/-- The free `SPoly K`-module on reduced diagonal monomials. -/
abbrev NFMod := NF →₀ SPoly K

/-- Normal-form reduction of any diagonal monomial `m` into `NFMod K`. -/
def reduce (m : BMon) : NFMod K :=
  match h : findPair m with
  | none => Finsupp.single ⟨m, findPair_none h⟩ 1
  | some i =>
      have _ : bWeight (subPair m i) < bWeight m := bWeight_subPair_lt (findPair_some h)
      have _ : bWeight (repPair m i) < bWeight m := bWeight_repPair_lt (findPair_some h)
      (sidePoly K (i - 1) * sidePoly K (i + 1)) • reduce (subPair m i) +
        sidePoly K i • reduce (repPair m i)
termination_by bWeight m

theorem reduce_of_isReduced {m : BMon} (hm : IsReduced m) :
    reduce K m = Finsupp.single ⟨m, hm⟩ 1 := by
  have hn : findPair m = none := by
    unfold findPair
    have h0 : m 0 = 0 ∨ m 1 = 0 := by rw [show (1 : ZMod 5) = 0 + 1 by decide]; exact hm 0
    have h1 : m 1 = 0 ∨ m 2 = 0 := by rw [show (2 : ZMod 5) = 1 + 1 by decide]; exact hm 1
    have h2 : m 2 = 0 ∨ m 3 = 0 := by rw [show (3 : ZMod 5) = 2 + 1 by decide]; exact hm 2
    have h3 : m 3 = 0 ∨ m 4 = 0 := by rw [show (4 : ZMod 5) = 3 + 1 by decide]; exact hm 3
    have h4 : m 4 = 0 ∨ m 0 = 0 := by rw [show (0 : ZMod 5) = 4 + 1 by decide]; exact hm 4
    split_ifs <;> first | rfl | omega
  unfold reduce
  split
  · rfl
  · rename_i i hi; rw [hn] at hi; cases hi

private theorem reduce_eq_of_findPair_some {m : BMon} {i : ZMod 5} (h : findPair m = some i) :
    reduce K m =
      (sidePoly K (i - 1) * sidePoly K (i + 1)) • reduce K (subPair m i) +
        sidePoly K i • reduce K (repPair m i) := by
  conv_lhs => unfold reduce
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i j hj
    rw [h] at hj
    rcases Option.some.inj hj with rfl
    rfl

private theorem disj_index_cases {i j : ZMod 5} (hdisj : j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1) :
    j = i + 2 ∨ j = i + 3 := by
  rcases hdisj with ⟨h1, h2, h3⟩
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl (by decide)
    | exact Or.inr (by decide)
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | exact absurd (by decide) h3

/-- Disjoint pair commutation on exponent tuples. -/
private theorem subPair_disjoint_comm {m : BMon} {i j : ZMod 5}
    (hdisj : j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1)
    (hi : 1 ≤ m i ∧ 1 ≤ m (i + 1)) (hj : 1 ≤ m j ∧ 1 ≤ m (j + 1)) :
    subPair (subPair m i) j = subPair (subPair m j) i ∧
    subPair (repPair m i) j = repPair (subPair m j) i ∧
    repPair (subPair m i) j = subPair (repPair m j) i ∧
    repPair (repPair m i) j = repPair (repPair m j) i := by
  have hd := zmod5_distinct i
  have he := zmod5_add_eq i
  have hsub_comm : subPair (subPair m i) j = subPair (subPair m j) i := by
    ext k; simp only [subPair_apply]
    rcases disj_index_cases hdisj with rfl | rfl
    · rw [he.2.1]
      by_cases hk0 : k = i
      · subst hk0; simp [hd.2.1, hd.2.2.1]
      · by_cases hk1 : k = i + 1
        · subst hk1; simp [hd.1.symm, hd.2.2.2.2.1, hd.2.2.2.2.2.1]
        · by_cases hk2 : k = i + 2
          · subst hk2; simp [hd.2.1.symm, hd.2.2.2.2.1.symm]
          · by_cases hk3 : k = i + 3
            · subst hk3; simp [hd.2.2.1.symm, hd.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1.symm]
            · simp [hk0, hk1, hk2, hk3]
    · rw [he.2.2.1]
      by_cases hk0 : k = i
      · subst hk0; simp [hd.2.2.1, hd.2.2.2.1]
      · by_cases hk1 : k = i + 1
        · subst hk1; simp [hd.1.symm, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1]
        · by_cases hk3 : k = i + 3
          · subst hk3; simp [hd.2.2.1.symm, hd.2.2.2.2.2.1.symm]
          · by_cases hk4 : k = i + 4
            · subst hk4; simp [hd.2.2.2.1.symm, hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.symm]
            · simp [hk0, hk1, hk3, hk4]
  have hsr : ∀ (a b : ZMod 5), b ≠ a ∧ b ≠ a + 1 ∧ a ≠ b + 1 →
      1 ≤ m b ∧ 1 ≤ m (b + 1) →
      subPair (repPair m a) b = repPair (subPair m b) a := by
    intro a b hab hb
    have hda := zmod5_distinct a
    have hea := zmod5_add_eq a
    ext k; simp only [subPair_apply, repPair_apply]
    rcases disj_index_cases hab with rfl | rfl
    · rw [hea.2.1] at hb ⊢
      by_cases hk0 : k = a
      · subst hk0; simp [hda.2.1, hda.2.2.1]
      · by_cases hk1 : k = a + 1
        · subst hk1; simp [hda.1.symm, hda.2.2.2.2.1, hda.2.2.2.2.2.1]
        · by_cases hk2 : k = a + 2
          · subst hk2; simp [hda.2.1.symm, hda.2.2.2.2.1.symm, hda.2.2.2.2.2.2.2.1]
          · by_cases hk3 : k = a + 3
            · subst hk3; simp [hda.2.2.1.symm, hda.2.2.2.2.2.1.symm, hda.2.2.2.2.2.2.2.1.symm]
              omega
            · simp [hk0, hk1, hk2, hk3]
    · rw [hea.2.2.1] at hb ⊢
      by_cases hk0 : k = a
      · subst hk0; simp [hda.2.2.1, hda.2.2.2.1]
      · by_cases hk1 : k = a + 1
        · subst hk1; simp [hda.1.symm, hda.2.2.2.2.2.1, hda.2.2.2.2.2.2.1]
        · by_cases hk3 : k = a + 3
          · subst hk3; simp [hda.2.2.1.symm, hda.2.2.2.2.2.1.symm]
            omega
          · by_cases hk4 : k = a + 4
            · subst hk4; simp [hda.2.2.2.1.symm, hda.2.2.2.2.2.2.1.symm, hda.2.2.2.2.2.2.2.2.2.symm]
            · simp [hk0, hk1, hk3, hk4]
  have hrr : repPair (repPair m i) j = repPair (repPair m j) i := by
    calc repPair (repPair m i) j
        = subPair (repPair m i) j + Finsupp.single (j + 3) 1 := rfl
      _ = subPair (subPair m j) i + Finsupp.single (i + 3) 1 + Finsupp.single (j + 3) 1 := by
          rw [hsr i j hdisj hj, repPair]
      _ = subPair (subPair m i) j + Finsupp.single (j + 3) 1 + Finsupp.single (i + 3) 1 := by
          rw [hsub_comm, add_right_comm]
      _ = repPair (repPair m j) i := by
          rw [← repPair, ← hsr j i ⟨hdisj.1.symm, hdisj.2.2, hdisj.2.1⟩ hi]; rfl
  refine ⟨hsub_comm, hsr i j hdisj hj,
    (hsr j i ⟨hdisj.1.symm, hdisj.2.2, hdisj.2.1⟩ hi).symm, hrr⟩

/-- Triple overlap exponent identities for `b_i b_{i+1} b_{i+2}`. -/
private theorem overlap_exponents {m : BMon} {i : ZMod 5}
    (h0 : 1 ≤ m i) (h1 : 1 ≤ m (i + 1)) (h2 : 1 ≤ m (i + 2)) :
    (1 ≤ repPair m i (i + 2) ∧ 1 ≤ repPair m i (i + 2 + 1)) ∧
    (1 ≤ repPair m (i + 1) (i + 4) ∧ 1 ≤ repPair m (i + 1) (i + 4 + 1)) ∧
    subPair (repPair m i) (i + 2) = subPair (repPair m (i + 1)) (i + 4) ∧
    repPair (repPair m i) (i + 2) = subPair m (i + 1) ∧
    repPair (repPair m (i + 1)) (i + 4) = subPair m i := by
  have hd := zmod5_distinct i
  have he := zmod5_add_eq i
  have he23 : i + 2 + 3 = i := by rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> decide
  have he43 : i + 4 + 3 = i + 2 := by rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [repPair_apply, subPair_apply]
    simp [hd.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1]; omega
  · rw [he.2.1, repPair_apply, subPair_apply]
    simp [hd.2.2.1.symm, hd.2.2.2.2.2.1.symm]
  · rw [repPair_apply, subPair_apply, he.1, he.2.2.2.2.1]
    simp [hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.1.symm]
  · rw [he.2.2.2.1, repPair_apply, subPair_apply, he.1, he.2.2.2.2.1]
    simp [hd.1, hd.2.1, hd.2.2.2.1]; omega
  · ext k; simp only [subPair_apply, repPair_apply, he.1, he.2.1, he.2.2.2.1, he.2.2.2.2.1]
    by_cases hk0 : k = i
    · subst hk0; simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1]
    · by_cases hk1 : k = i + 1
      · subst hk1; simp [hd.1.symm, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1]
      · by_cases hk2 : k = i + 2
        · subst hk2; simp [hd.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1]
        · by_cases hk3 : k = i + 3
          · subst hk3; simp [hd.2.2.1.symm, hd.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1.symm,
              hd.2.2.2.2.2.2.2.2.2]
          · by_cases hk4 : k = i + 4
            · subst hk4; simp [hd.2.2.2.1.symm, hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.1.symm,
                hd.2.2.2.2.2.2.2.2.2.symm]
            · simp [hk0, hk1, hk2, hk3, hk4]
  · ext k; simp only [repPair_apply, subPair_apply, he.1, he.2.1, he23]
    by_cases hk0 : k = i
    · subst hk0; simp [hd.1, hd.2.1, hd.2.2.1]; omega
    · by_cases hk1 : k = i + 1
      · subst hk1; simp [hd.1.symm, hd.2.2.2.2.1, hd.2.2.2.2.2.1]
      · by_cases hk2 : k = i + 2
        · subst hk2; simp [hd.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1]
        · by_cases hk3 : k = i + 3
          · subst hk3; simp [hd.2.2.1.symm, hd.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1.symm]
          · simp [hk0, hk1, hk2, hk3]
  · ext k; simp only [repPair_apply, subPair_apply, he.1, he.2.2.2.1, he.2.2.2.2.1, he43]
    by_cases hk0 : k = i
    · subst hk0; simp [hd.1, hd.2.1, hd.2.2.2.1]
    · by_cases hk1 : k = i + 1
      · subst hk1; simp [hd.1.symm, hd.2.2.2.2.1, hd.2.2.2.2.2.2.1]
      · by_cases hk2 : k = i + 2
        · subst hk2; simp [hd.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.1]; omega
        · by_cases hk4 : k = i + 4
          · subst hk4; simp [hd.2.2.2.1.symm, hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.1.symm]
          · simp [hk0, hk1, hk2, hk4]

/-- Confluence of `reduce`: any available reduction yields the same normal form. -/
theorem reduce_step (m : BMon) (i : ZMod 5) (hi : 1 ≤ m i ∧ 1 ≤ m (i + 1)) :
    reduce K m =
      (sidePoly K (i - 1) * sidePoly K (i + 1)) • reduce K (subPair m i) +
        sidePoly K i • reduce K (repPair m i) := by
  suffices h : ∀ n : ℕ, ∀ m : BMon, bWeight m = n →
      ∀ i : ZMod 5, 1 ≤ m i ∧ 1 ≤ m (i + 1) →
        reduce K m =
          (sidePoly K (i - 1) * sidePoly K (i + 1)) • reduce K (subPair m i) +
            sidePoly K i • reduce K (repPair m i) from h (bWeight m) m rfl i hi
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hm i hi
    -- Compare reduction at `i` with reduction at `j = findPair m`
    cases hfp : findPair m with
    | none =>
      exfalso
      have hr := findPair_none hfp i
      omega
    | some j =>
      have hj : 1 ≤ m j ∧ 1 ≤ m (j + 1) := findPair_some hfp
      rw [reduce_eq_of_findPair_some K hfp]
      let step (a : ZMod 5) : NFMod K :=
        (sidePoly K (a - 1) * sidePoly K (a + 1)) • reduce K (subPair m a) +
          sidePoly K a • reduce K (repPair m a)
      change step j = step i
      have hoverlap (a : ZMod 5) (h0 : 1 ≤ m a) (h1 : 1 ≤ m (a + 1)) (h2 : 1 ≤ m (a + 2)) :
          step a = step (a + 1) := by
        have ha : 1 ≤ m a ∧ 1 ≤ m (a + 1) := ⟨h0, h1⟩
        have ha1 : 1 ≤ m (a + 1) ∧ 1 ≤ m (a + 1 + 1) := ⟨h1, by rwa [add_assoc]⟩
        obtain ⟨hr1, hr2, hss, hrr1, hrr2⟩ := overlap_exponents h0 h1 h2
        have hl := ih (bWeight (repPair m a)) (hm ▸ bWeight_repPair_lt ha) (repPair m a) rfl
          (a + 2) hr1
        have hr := ih (bWeight (repPair m (a + 1))) (hm ▸ bWeight_repPair_lt ha1)
          (repPair m (a + 1)) rfl (a + 4) hr2
        have hstepL : step a =
            (sidePoly K (a - 1) * sidePoly K (a + 1)) • reduce K (subPair m a) +
            (sidePoly K a * sidePoly K (a + 1) * sidePoly K (a + 3)) •
              reduce K (subPair (repPair m a) (a + 2)) +
            (sidePoly K a * sidePoly K (a + 2)) • reduce K (subPair m (a + 1)) := by
          dsimp only [step]
          rw [hl, hrr1, smul_add, smul_smul, smul_smul]
          have hsub1 : a + 2 - 1 = a + 1 := by ring
          have hadd1 : a + 2 + 1 = a + 3 := by ring
          rw [hsub1, hadd1, ← mul_assoc, add_assoc]
        have hstepR : step (a + 1) =
            (sidePoly K a * sidePoly K (a + 2)) • reduce K (subPair m (a + 1)) +
            (sidePoly K (a + 1) * sidePoly K (a + 3) * sidePoly K a) •
              reduce K (subPair (repPair m (a + 1)) (a + 4)) +
            (sidePoly K (a + 1) * sidePoly K (a + 4)) • reduce K (subPair m a) := by
          dsimp only [step]
          rw [hr, hrr2, smul_add, smul_smul, smul_smul]
          have h1' : a + 1 - 1 = a := by ring
          have h2' : a + 1 + 1 = a + 2 := by ring
          have h3' : a + 4 - 1 = a + 3 := by ring
          have h4' : a + 4 + 1 = a := (zmod5_add_eq a).2.2.2.1
          rw [h1', h2', h3', h4', ← mul_assoc, add_assoc]
        rw [hstepL, hstepR, hss]
        have h4 : a - 1 = a + 4 := (zmod5_add_eq a).2.2.2.2.2
        have hc1 : sidePoly K (a - 1) * sidePoly K (a + 1) =
            sidePoly K (a + 1) * sidePoly K (a + 4) := by rw [h4, mul_comm]
        have hc2 : sidePoly K a * sidePoly K (a + 1) * sidePoly K (a + 3) =
            sidePoly K (a + 1) * sidePoly K (a + 3) * sidePoly K a := by ring
        rw [hc1, hc2]
        abel
      by_cases hij : j = i
      · subst hij; rfl
      · by_cases hji1 : j = i + 1
        · subst hji1
          have h2 : 1 ≤ m (i + 2) := by
            have := hj.2; rwa [add_assoc] at this
          exact (hoverlap i hi.1 hi.2 h2).symm
        · by_cases hij1 : i = j + 1
          · subst hij1
            have h2 : 1 ≤ m (j + 2) := by
              have := hi.2; rwa [add_assoc] at this
            exact hoverlap j hj.1 hj.2 h2
          · -- Disjoint case
            have hdisj : j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 := ⟨hij, hji1, hij1⟩
            have hdi := zmod5_distinct i
            have hei := zmod5_add_eq i
            have hsub_i_j : 1 ≤ subPair m j i ∧ 1 ≤ subPair m j (i + 1) := by
              rw [subPair_apply, subPair_apply]
              rcases disj_index_cases hdisj with rfl | rfl
              · rw [hei.2.1]; simp [hdi.2.1, hdi.2.2.1, hdi.2.2.2.2.1, hdi.2.2.2.2.2.1, hi.1, hi.2]
              · rw [hei.2.2.1]; simp [hdi.2.2.1, hdi.2.2.2.1, hdi.2.2.2.2.2.1, hdi.2.2.2.2.2.2.1,
                  hi.1, hi.2]
            have hrep_i_j : 1 ≤ repPair m j i ∧ 1 ≤ repPair m j (i + 1) := by
              rw [repPair_apply, repPair_apply]
              exact ⟨le_trans hsub_i_j.1 (Nat.le_add_right _ _),
                     le_trans hsub_i_j.2 (Nat.le_add_right _ _)⟩
            have hsub_j_i : 1 ≤ subPair m i j ∧ 1 ≤ subPair m i (j + 1) := by
              rw [subPair_apply, subPair_apply]
              rcases disj_index_cases hdisj with rfl | rfl
              · rw [hei.2.1]; simp [hdi.2.1.symm, hdi.2.2.1.symm, hdi.2.2.2.2.1.symm,
                  hdi.2.2.2.2.2.1.symm, hj.1, by rwa [hei.2.1] at hj]
              · rw [hei.2.2.1]; simp [hdi.2.2.1.symm, hdi.2.2.2.1.symm, hdi.2.2.2.2.2.1.symm,
                  hdi.2.2.2.2.2.2.1.symm, hj.1, by rwa [hei.2.2.1] at hj]
            have hrep_j_i : 1 ≤ repPair m i j ∧ 1 ≤ repPair m i (j + 1) := by
              rw [repPair_apply, repPair_apply]
              exact ⟨le_trans hsub_j_i.1 (Nat.le_add_right _ _),
                     le_trans hsub_j_i.2 (Nat.le_add_right _ _)⟩
            have hl1 := ih (bWeight (subPair m j)) (hm ▸ bWeight_subPair_lt hj)
              (subPair m j) rfl i hsub_i_j
            have hl2 := ih (bWeight (repPair m j)) (hm ▸ bWeight_repPair_lt hj)
              (repPair m j) rfl i hrep_i_j
            have hr1 := ih (bWeight (subPair m i)) (hm ▸ bWeight_subPair_lt hi)
              (subPair m i) rfl j hsub_j_i
            have hr2 := ih (bWeight (repPair m i)) (hm ▸ bWeight_repPair_lt hi)
              (repPair m i) rfl j hrep_j_i
            obtain ⟨hcc, hsr, hrs, hrr⟩ := subPair_disjoint_comm (m := m) hdisj hi hj
            dsimp only [step]
            rw [hl1, hl2, hr1, hr2, hcc, hsr, hrs, hrr]
            simp only [smul_add, smul_smul]
            have hm1 : sidePoly K (j - 1) * sidePoly K (j + 1) *
                (sidePoly K (i - 1) * sidePoly K (i + 1)) =
                sidePoly K (i - 1) * sidePoly K (i + 1) *
                (sidePoly K (j - 1) * sidePoly K (j + 1)) := by ring
            have hm2 : sidePoly K (j - 1) * sidePoly K (j + 1) * sidePoly K i =
                sidePoly K i * (sidePoly K (j - 1) * sidePoly K (j + 1)) := by ring
            have hm3 : sidePoly K j * (sidePoly K (i - 1) * sidePoly K (i + 1)) =
                sidePoly K (i - 1) * sidePoly K (i + 1) * sidePoly K j := by ring
            have hm4 : sidePoly K j * sidePoly K i = sidePoly K i * sidePoly K j := by ring
            rw [hm1, hm2, hm3, hm4]
            abel

/-! ## Free `SPoly K`-module equivalence `Pent K ≃ₗ[SPoly K] NFMod K` -/

/-- `SPoly K`-linear normal-form map on `PentPoly K`. -/
def normPoly : PentPoly K →ₗ[SPoly K] NFMod K where
  toFun f := ∑ m ∈ f.support, f.coeff m • reduce K m
  map_add' f g := by
    classical
    have hsub1 : f.support ⊆ f.support ∪ g.support := Finset.subset_union_left
    have hsub2 : g.support ⊆ f.support ∪ g.support := Finset.subset_union_right
    have hsub3 : (f + g).support ⊆ f.support ∪ g.support := support_add
    rw [Finset.sum_subset hsub3 (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_smul]),
      Finset.sum_subset hsub1 (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_smul]),
      Finset.sum_subset hsub2 (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hadd : (f + g).coeff m = f.coeff m + g.coeff m :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) m
    rw [hadd, add_smul]
  map_smul' s f := by
    classical
    have hsub : (s • f).support ⊆ f.support := Finsupp.support_smul
    rw [RingHom.id_apply, Finset.smul_sum,
      Finset.sum_subset hsub (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_smul])]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsm : (s • f).coeff m = s * f.coeff m :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul s f) m
    rw [hsm, smul_smul]

theorem normPoly_monomial (m : BMon) (s : SPoly K) :
    normPoly K (monomial m s) = s • reduce K m := by
  classical
  change ∑ d ∈ (monomial m s).support, (monomial m s).coeff d • reduce K d = s • reduce K m
  by_cases hs : s = 0
  · subst hs; simp
  · rw [support_monomial, ite_eq_right hs, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

private theorem normPoly_monomial_mul_rel (m : BMon) (s : SPoly K) (i : ZMod 5) :
    normPoly K (monomial m s * pentRel K i) = 0 := by
  let m' : BMon := m + Finsupp.single i 1 + Finsupp.single (i + 1) 1
  have h1 : monomial m s * pentRel K i =
      monomial m' s -
      (monomial m (s * (sidePoly K (i - 1) * sidePoly K (i + 1))) +
       monomial (m + Finsupp.single (i + 3) 1) (s * sidePoly K i)) := by
    rw [pentRel, mul_sub, mul_add]
    have hX (j : ZMod 5) : (X j : PentPoly K) = monomial (Finsupp.single j 1) 1 := rfl
    have hC (r : SPoly K) : (C r : PentPoly K) = monomial 0 r := rfl
    simp only [hX, hC, monomial_mul_monomial, mul_one, add_zero, zero_add, add_assoc, m']
  rw [h1, map_sub, map_add, normPoly_monomial, normPoly_monomial, normPoly_monomial]
  have hpair : 1 ≤ m' i ∧ 1 ≤ m' (i + 1) := by
    refine ⟨?_, ?_⟩
    · simp only [m', Finsupp.add_apply, Finsupp.single_apply, ite_true]; omega
    · simp only [m', Finsupp.add_apply, Finsupp.single_apply, ite_true]; omega
  have hsub : subPair m' i = m := by
    ext k
    simp only [m', subPair_apply, Finsupp.add_apply, Finsupp.single_apply]
    have h10 : (1 : ZMod 5) ≠ 0 := by decide
    by_cases hk1 : k = i
    · subst hk1; simp [h10]
    · by_cases hk2 : k = i + 1
      · subst hk2; simp [h10]
      · simp [hk1, hk2, Ne.symm hk1, Ne.symm hk2]
  have hrep : repPair m' i = m + Finsupp.single (i + 3) 1 := by
    rw [repPair, hsub]
  rw [reduce_step K m' i hpair, hsub, hrep, smul_add, smul_smul, smul_smul, sub_self]

private theorem normPoly_kills_ideal :
    (pentIdeal K).restrictScalars (SPoly K) ≤ LinearMap.ker (normPoly K) := by
  intro x hx
  rw [LinearMap.mem_ker]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := PentPoly K)).mp hx
  rw [← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change normPoly K (c i * pentRel K i) = 0
  induction c i using MvPolynomial.induction_on' with
  | add f g hf hg => rw [add_mul, map_add, hf, hg, add_zero]
  | monomial m s => exact normPoly_monomial_mul_rel K m s i

/-- Descending `normPoly` to `Pent K →ₗ[SPoly K] NFMod K`. -/
def pentToNF : Pent K →ₗ[SPoly K] NFMod K :=
  Submodule.liftQ ((pentIdeal K).restrictScalars (SPoly K)) (normPoly K)
    (normPoly_kills_ideal K)

theorem pentToNF_mk (f : PentPoly K) : pentToNF K (pentMk K f) = normPoly K f := rfl

/-- The monomial `∏ i, b_i ^ (m i)` in `Pent K`. -/
def bMonPent (m : BMon) : Pent K := pentMk K (monomial m 1)

/-- `SPoly K`-linear embedding `NFMod K →ₗ[SPoly K] Pent K`. -/
def nfToPent : NFMod K →ₗ[SPoly K] Pent K :=
  Finsupp.linearCombination (SPoly K) fun u : NF => bMonPent K u.val

theorem nfToPent_single (u : NF) (s : SPoly K) :
    nfToPent K (Finsupp.single u s) = s • bMonPent K u.val :=
  Finsupp.linearCombination_single (SPoly K) s u

theorem nfToPent_reduce (m : BMon) : nfToPent K (reduce K m) = bMonPent K m := by
  suffices h : ∀ n : ℕ, ∀ m : BMon, bWeight m = n → nfToPent K (reduce K m) = bMonPent K m from
    h (bWeight m) m rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hm
    cases hfp : findPair m with
    | none =>
      rw [reduce_of_isReduced K (findPair_none hfp), nfToPent_single, one_smul]
    | some i =>
      have hi := findPair_some hfp
      rw [reduce_eq_of_findPair_some K hfp, map_add, map_smul, map_smul,
        ih _ (hm ▸ bWeight_subPair_lt hi) _ rfl, ih _ (hm ▸ bWeight_repPair_lt hi) _ rfl]
      have hdecomp : m = subPair m i + Finsupp.single i 1 + Finsupp.single (i + 1) 1 := by
        ext k; simp only [subPair_apply, Finsupp.add_apply, Finsupp.single_apply]
        have h10 : (1 : ZMod 5) ≠ 0 := by decide
        by_cases hk1 : k = i
        · subst hk1; simp [h10]; omega
        · by_cases hk2 : k = i + 1
          · subst hk2; simp [h10]; omega
          · simp [hk1, hk2, Ne.symm hk1, Ne.symm hk2]
      have hbm : bMonPent K m = bMonPent K (subPair m i) * (bP K i * bP K (i + 1)) := by
        rw [bMonPent, bMonPent, bP, bP, ← map_mul, ← map_mul]
        congr 1
        have hX (j : ZMod 5) : (X j : PentPoly K) = monomial (Finsupp.single j 1) 1 := rfl
        rw [hX, hX, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, ← add_assoc,
          ← hdecomp]
      have hrep : bMonPent K (repPair m i) = bMonPent K (subPair m i) * bP K (i + 3) := by
        rw [bMonPent, bMonPent, bP, ← map_mul]
        congr 1
        have hX : (X (i + 3) : PentPoly K) = monomial (Finsupp.single (i + 3) 1) 1 := rfl
        rw [hX, monomial_mul_monomial, mul_one, repPair]
      have hsmul (s : SPoly K) (x : Pent K) :
          s • x = algebraMap (SPoly K) (Pent K) s * x := Algebra.smul_def s x
      rw [hbm, pent_rel K i, mul_add, hrep, hsmul, hsmul, map_mul]
      simp only [sP]
      ring

/-- Free `SPoly K`-module equivalence `Pent K ≃ₗ[SPoly K] (NF →₀ SPoly K)`. -/
def pentNFEquiv : Pent K ≃ₗ[SPoly K] NFMod K :=
  LinearEquiv.ofLinearMap (pentToNF K) (nfToPent K)
    (by
      apply Finsupp.lhom_ext'
      intro u
      apply LinearMap.ext
      intro s
      change pentToNF K (nfToPent K (Finsupp.single u s)) = Finsupp.single u s
      rw [nfToPent_single, map_smul, bMonPent, pentToNF_mk, normPoly_monomial, one_smul,
        reduce_of_isReduced K u.prop, Finsupp.smul_single, smul_eq_mul, mul_one])
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective (SPoly K) (pentIdeal K) x
      change nfToPent K (pentToNF K (pentMk K f)) = pentMk K f
      rw [pentToNF_mk]
      induction f using MvPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | monomial m s =>
        rw [normPoly_monomial, map_smul, nfToPent_reduce, bMonPent]
        rw [← map_smul, smul_monomial, smul_eq_mul, mul_one])

/-! ## Nonzerodivisors and extension lemma on `B' K` -/

section Extension
variable [CharP K 2]

/-- Transport `pentNFEquiv` to `B' K ≃ₗ[K] NFMod K`, respecting multiplication by `SPoly K`. -/
def nfEquiv : B' K ≃ₗ[K] NFMod K :=
  (pentEquiv K).toLinearEquiv.trans ((pentNFEquiv K).restrictScalars K)

theorem nfEquiv_smul_sPoly (s : SPoly K) (x : B' K) :
    nfEquiv K (sPolyToB' K s * x) = s • nfEquiv K x := by
  have hs : toPent K (sPolyToB' K s) = algebraMap (SPoly K) (Pent K) s := by
    have h := AlgEquiv.apply_symm_apply (pentEquiv K) (algebraMap (SPoly K) (Pent K) s)
    have hof : (pentEquiv K).symm (algebraMap (SPoly K) (Pent K) s) = sPolyToB' K s := by
      change ofPent K (pentMk K (C s)) = sPolyToB' K s
      exact MvPolynomial.eval₂Hom_C _ _ s
    rwa [hof] at h
  change pentNFEquiv K (toPent K (sPolyToB' K s * x)) = s • pentNFEquiv K (toPent K x)
  rw [map_mul, hs, ← Algebra.smul_def, map_smul]

theorem sPoly_mul_cancel {s : SPoly K} (hs : s ≠ 0) {x y : B' K}
    (h : sPolyToB' K s * x = sPolyToB' K s * y) : x = y := by
  apply (nfEquiv K).injective
  have h' := congrArg (nfEquiv K) h
  rw [nfEquiv_smul_sPoly, nfEquiv_smul_sPoly] at h'
  apply Finsupp.ext; intro u
  have hu := congrArg (fun f : NFMod K => f u) h'
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hu
  exact mul_left_cancel₀ hs hu

/-- The two open-chart elements `s₀ s₁ = v₀ p₀₁` and `s₄ s₂ = v₃ p₁₂` in `B' K`. -/
def f01 : B' K := vB K 0 * pB K 0 1
def f42 : B' K := vB K 3 * pB K 1 2

def s01 : SPoly K := X 0 * X 1
def s42 : SPoly K := X 3 * X 2

omit [CharP K 2] in
theorem sPolyToB'_s01 : sPolyToB' K (s01 K) = f01 K := by
  rw [s01, map_mul, f01]
  exact congrArg₂ (· * ·) (MvPolynomial.aeval_X _ 0) (MvPolynomial.aeval_X _ 1)

omit [CharP K 2] in
theorem sPolyToB'_s42 : sPolyToB' K (s42 K) = f42 K := by
  rw [s42, map_mul, f42]
  exact congrArg₂ (· * ·) (MvPolynomial.aeval_X _ 3) (MvPolynomial.aeval_X _ 2)

omit [CharP K 2] in
theorem s01_ne_zero : s01 K ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)

omit [CharP K 2] in
theorem s42_ne_zero : s42 K ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero 3) (MvPolynomial.X_ne_zero 2)

theorem f01_mul_cancel {x y : B' K} (h : f01 K * x = f01 K * y) : x = y :=
  sPoly_mul_cancel K (s01_ne_zero K) (by rwa [sPolyToB'_s01])

theorem f42_mul_cancel {x y : B' K} (h : f42 K * x = f42 K * y) : x = y :=
  sPoly_mul_cancel K (s42_ne_zero K) (by rwa [sPolyToB'_s42])

theorem f01_pow_cancel (m : ℕ) {x y : B' K} (h : f01 K ^ m * x = f01 K ^ m * y) : x = y := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    apply f01_mul_cancel K
    simpa [pow_succ', mul_assoc] using h

theorem f42_pow_cancel (m : ℕ) {x y : B' K} (h : f42 K ^ m * x = f42 K ^ m * y) : x = y := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    apply f42_mul_cancel K
    simpa [pow_succ', mul_assoc] using h

theorem f01_ne_zero : f01 K ≠ 0 := by
  intro h
  have h1 : f01 K * (1 : B' K) = f01 K * 0 := by rw [h, zero_mul, zero_mul]
  have h10 : (1 : B' K) = 0 := f01_mul_cancel K h1
  have hnf := congrArg (fun x => nfEquiv K x ⟨0, fun _ => Or.inl rfl⟩) h10
  have hone : nfEquiv K 1 ⟨0, fun _ => Or.inl rfl⟩ = 1 := by
    rw [nfEquiv, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply, map_one]
    have h1p : (1 : Pent K) = bMonPent K 0 := rfl
    rw [h1p, bMonPent]
    change normPoly K (monomial 0 1) ⟨0, _⟩ = 1
    rw [normPoly_monomial, one_smul, reduce_of_isReduced K (fun _ => Or.inl rfl),
      Finsupp.single_eq_same]
  rw [hone, map_zero, Finsupp.zero_apply] at hnf
  exact one_ne_zero hnf

theorem f42_ne_zero : f42 K ≠ 0 := by
  intro h
  have h1 : f42 K * (1 : B' K) = f42 K * 0 := by rw [h, zero_mul, zero_mul]
  have h10 : (1 : B' K) = 0 := f42_mul_cancel K h1
  exact f01_ne_zero K (by rw [← mul_one (f01 K), h10, mul_zero])

omit [CharP K 2] in
/-- Coprime monomial divisibility in `SPoly K = K[s₀, s₁, s₂, s₄]`:
if `(s₄ s₂)^k * f = (s₀ s₁)^m * g`, then `(s₀ s₁)^m ∣ f`. -/
theorem sPoly_coprime_dvd {k m : ℕ} {f g : SPoly K}
    (h : s42 K ^ k * f = s01 K ^ m * g) : ∃ q : SPoly K, f = s01 K ^ m * q := by
  let e01 : Fin 4 →₀ ℕ := m • (Finsupp.single 0 1 + Finsupp.single 1 1)
  let e42 : Fin 4 →₀ ℕ := k • (Finsupp.single 3 1 + Finsupp.single 2 1)
  have hs01 : s01 K ^ m = monomial e01 (1 : K) := by
    have h1 : s01 K = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : K) := by
      rw [s01]; change monomial (Finsupp.single 0 1) 1 * monomial (Finsupp.single 1 1) 1 = _
      rw [monomial_mul_monomial, mul_one]
    rw [h1, monomial_pow, one_pow]
  have hs42 : s42 K ^ k = monomial e42 (1 : K) := by
    have h1 : s42 K = monomial (Finsupp.single 3 1 + Finsupp.single 2 1) (1 : K) := by
      rw [s42]; change monomial (Finsupp.single 3 1) 1 * monomial (Finsupp.single 2 1) 1 = _
      rw [monomial_mul_monomial, mul_one]
    rw [h1, monomial_pow, one_pow]
  have hsupp : ∀ d ∈ f.support, e01 ≤ d := by
    intro d hd
    have hne : f.coeff d ≠ 0 := mem_support_iff.mp hd
    have hc : (s42 K ^ k * f).coeff (e42 + d) = f.coeff d := by
      rw [hs42, coeff_monomial_mul', ite_eq_left (le_add_right le_rfl), add_tsub_cancel_left, one_mul]
    rw [h, hs01, coeff_monomial_mul'] at hc
    have hle : e01 ≤ e42 + d := by
      by_contra hnot
      rw [ite_eq_right hnot] at hc
      exact hne hc.symm
    intro i
    have hi := hle i
    fin_cases i
    · have hz : e42 0 = 0 := by simp [e42]
      simpa [hz] using hi
    · have hz : e42 1 = 0 := by simp [e42]
      simpa [hz] using hi
    · change e01 2 ≤ d 2
      have hz : e01 2 = 0 := by simp [e01]
      rw [hz]; exact Nat.zero_le _
    · change e01 3 ≤ d 3
      have hz : e01 3 = 0 := by simp [e01]
      rw [hz]; exact Nat.zero_le _
  refine ⟨∑ d ∈ f.support, monomial (d - e01) (f.coeff d), ?_⟩
  rw [hs01, Finset.mul_sum]
  conv_lhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hsupp d hd)]

/-- Direct extension lemma in `B' K`:
if `(s₄ s₂)^k * a₁ = (s₀ s₁)^m * a₂`, then `a₁ = (s₀ s₁)^m * b` for a unique `b ∈ B' K`. -/
theorem B'_coprime_dvd {k m : ℕ} {a₁ a₂ : B' K}
    (h : f42 K ^ k * a₁ = f01 K ^ m * a₂) : ∃ b : B' K, a₁ = f01 K ^ m * b := by
  have hnf := congrArg (nfEquiv K) h
  have hpow01 (x : B' K) : nfEquiv K (f01 K ^ m * x) = s01 K ^ m • nfEquiv K x := by
    rw [← sPolyToB'_s01, ← map_pow, nfEquiv_smul_sPoly]
  have hpow42 (x : B' K) : nfEquiv K (f42 K ^ k * x) = s42 K ^ k • nfEquiv K x := by
    rw [← sPolyToB'_s42, ← map_pow, nfEquiv_smul_sPoly]
  rw [hpow42, hpow01] at hnf
  have hcoeff (u : NF) : ∃ q : SPoly K, nfEquiv K a₁ u = s01 K ^ m * q := by
    have hu := congrArg (fun f : NFMod K => f u) hnf
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hu
    exact sPoly_coprime_dvd K hu
  choose q hq using hcoeff
  classical
  let qf : NFMod K := Finsupp.onFinset (nfEquiv K a₁).support q fun u hu => by
    rw [Finsupp.mem_support_iff]
    intro hz
    exact hu ((mul_eq_zero.mp (by rw [← hq u, hz])).resolve_left (pow_ne_zero m (s01_ne_zero K)))
  refine ⟨(nfEquiv K).symm qf, ?_⟩
  apply (nfEquiv K).injective
  rw [hpow01, LinearEquiv.apply_symm_apply]
  apply Finsupp.ext; intro u
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, qf, Finsupp.onFinset_apply]
  exact hq u

/-- Localization form of the extension lemma (`degrees.tex`, L564–566):
`B'_{s₀ s₁} ∩ B'_{s₄ s₂} = B'` inside `Localization.Away (f01 * f42)`. -/
theorem extension_lemma_localization :
    ∀ x : Localization.Away (f01 K * f42 K),
      (∃ (a₁ : B' K) (m : ℕ), x * algebraMap (B' K) _ (f01 K ^ m) = algebraMap (B' K) _ a₁) →
      (∃ (a₂ : B' K) (k : ℕ), x * algebraMap (B' K) _ (f42 K ^ k) = algebraMap (B' K) _ a₂) →
      ∃ b : B' K, x = algebraMap (B' K) _ b := by
  intro x ⟨a₁, m, hm⟩ ⟨a₂, k, hk⟩
  have h1 : algebraMap (B' K) (Localization.Away (f01 K * f42 K)) (f42 K ^ k * a₁) =
      algebraMap (B' K) _ (f01 K ^ m * a₂) := by
    rw [map_mul, map_mul, ← hm, ← hk]
    ring
  have hinj : Function.Injective (algebraMap (B' K) (Localization.Away (f01 K * f42 K))) := by
    apply IsLocalization.injective (M := Submonoid.powers (f01 K * f42 K))
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    have heq : f42 K ^ n * (f01 K ^ n * a) = f42 K ^ n * (f01 K ^ n * 0) := by
      rw [mul_zero, mul_zero, ← mul_assoc, ← mul_pow, mul_comm (f42 K), mul_comm _ a]
      exact ha
    exact f01_pow_cancel K n (f42_pow_cancel K n heq)
  obtain ⟨b, hb⟩ := B'_coprime_dvd K (hinj h1)
  refine ⟨b, ?_⟩
  have hu : IsUnit (algebraMap (B' K) (Localization.Away (f01 K * f42 K)) (f01 K ^ m)) := by
    rw [map_pow]
    have hprod : IsUnit (algebraMap (B' K) (Localization.Away (f01 K * f42 K)) (f01 K * f42 K)) :=
      IsLocalization.Away.algebraMap_isUnit (f01 K * f42 K)
    rw [map_mul] at hprod
    exact (isUnit_of_mul_isUnit_left hprod).pow m
  exact hu.mul_right_cancel (by
    rw [hm, hb, map_mul, mul_comm (algebraMap (B' K) (Localization.Away (f01 K * f42 K)) (f01 K ^ m))])

end Extension

end
end CharTwo.Sp4
