import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CharTwo.ExampleSpinPartitions
import CharTwo.DegreeTableA

/-!
# Example 10.8, Case 1: `SL_{2m}` (`A_{2m-1}`, `λ = ω_m`) and the Lower-Left Determinant

For EVERY `m ≥ 1` in type `A_{2m-1}` with middle fundamental weight `λ = ω_m` (`index m - 1`):
* `typeA_isSimplyLaced`: `typeA n` is simply laced for every `n`.
* `typeA_mid_isSelfDualMinuscule`: `ω_m` is self-dual and minuscule in `typeA (2 * m - 1)`.
* `permToPartA`: canonical bijection `Equiv.Perm (Fin m) ≃ ↥(minPartSet (typeA (2 * m - 1)) ω_m)`
  matching the first `m` indices `{0, …, m - 1}` to the last `m` indices `{m, …, 2m - 1}`.
* `typeA_mid_partSet_card`: `(minPartSet (typeA (2 * m - 1)) ω_m).card = m!`.
* `typeA_partPoly_eq_det`: over ANY field `K` of characteristic `2`, the partition polynomial
  `partPoly` equals `Matrix.det` of the lower-left `m × m` block `(c_{e_i - e_{m+j}})`, and the
  same identity holds in `Q_B` (`partPolyQB`) and on `B₁⁻` (`partPolyBorel`).
* `typeA_det_cocycle`, `typeA_det_borel_cocycle`, `typeA_det_U_invariant`, `typeA_det_cascadeEval`:
  the lower-left determinant is a `dQ`-cocycle on full `sl_{2m}` and on `B₁⁻`, `U`-invariant,
  and evaluates to `1` on the Kostant cascade element.
-/
namespace CharTwo.Spin
open CharTwo CharTwo.DegreeTable MvPolynomial
noncomputable section
set_option autoImplicit false

/-- `typeA n` is simply laced for every `n : ℕ`. -/
theorem typeA_isSimplyLaced (n : ℕ) : IsSimplyLaced (typeA n) where
  sym_one _ := rfl
  coroot_eq _ _ := rfl

private theorem wtPair_unitVec_left {n : ℕ} (i : Fin n) (y : Fin n → ℤ) :
    wtPair (unitVec i) y = y i := by
  unfold wtPair unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The middle fundamental weight `ω_m` (`index m - 1`) in `typeA (2 * m - 1)` (`m ≥ 1`). -/
def midWeightA (m : ℕ) (hm : 1 ≤ m) : Fin (2 * m - 1) → ℤ :=
  unitVec ⟨m - 1, by omega⟩

/-- `ω_m` is self-dual and minuscule in `typeA (2 * m - 1)` for every `m ≥ 1`. -/
theorem typeA_mid_isSelfDualMinuscule (m : ℕ) (hm : 1 ≤ m) :
    IsSelfDualMinuscule (typeA (2 * m - 1)) (midWeightA m hm) where
  nonneg i := by
    unfold midWeightA unitVec
    split_ifs <;> omega
  selfDual i := by
    unfold midWeightA unitVec
    change (if oppA (2 * m - 1) i = ⟨m - 1, by omega⟩ then (1 : ℤ) else 0) =
      if i = ⟨m - 1, by omega⟩ then 1 else 0
    have hiff : oppA (2 * m - 1) i = ⟨m - 1, by omega⟩ ↔ i = ⟨m - 1, by omega⟩ := by
      simp only [Fin.ext_iff, oppA, Equiv.coe_fn_mk]
      have hi := i.isLt
      omega
    by_cases h : i = ⟨m - 1, by omega⟩
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  minuscule β hβ := by
    change wtPair (midWeightA m hm) β = 0 ∨ wtPair (midWeightA m hm) β = 1
    rw [midWeightA, wtPair_unitVec_left]
    obtain ⟨a, b, -, -, rfl⟩ := (mem_posRootsA (2 * m - 1) β).mp hβ
    unfold rootA
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Linearity helpers for `vecA`. -/
private theorem vecA_sum (n : ℕ) {ι : Type} (S : Finset ι) (f : ι → Fin n → ℤ)
    (k : Fin (n + 1)) :
    vecA n (∑ x ∈ S, f x) k = ∑ x ∈ S, vecA n (f x) k := by
  unfold vecA
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem typeA_mid_cascadeSupport_eq (m : ℕ) (hm : 1 ≤ m) :
    cascadeSupport (typeA (2 * m - 1)) (midWeightA m hm) =
      (Finset.range m).image (fun j => rootA (2 * m - 1) j (2 * m - 2 - j)) := by
  ext x
  simp only [cascadeSupport, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hcas, _⟩
    have hcas' : x ∈ cascadeA (2 * m - 1) := hcas
    unfold cascadeA at hcas'
    simp only [Finset.mem_image, Finset.mem_range] at hcas'
    obtain ⟨j, hj, rfl⟩ := hcas'
    exact ⟨j, by omega, by rw [show 2 * m - 1 - 1 - j = 2 * m - 2 - j by omega]⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, ?_⟩
    · show rootA (2 * m - 1) j (2 * m - 2 - j) ∈ cascadeA (2 * m - 1)
      unfold cascadeA
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨j, by omega, by rw [show 2 * m - 1 - 1 - j = 2 * m - 2 - j by omega]⟩
    · change wtPair (midWeightA m hm) (rootA (2 * m - 1) j (2 * m - 2 - j)) = 1
      rw [midWeightA, wtPair_unitVec_left]; unfold rootA
      exact ite_eq_left ⟨by dsimp; omega, by dsimp; omega⟩

/-- For `m ≥ 1`, every cascade root of `typeA (2 * m - 1)` pairs to `1` with `ω_m`, so
`cascadeSupport` has cardinality `m`. -/
theorem typeA_mid_cascadeSupport_card (m : ℕ) (hm : 1 ≤ m) :
    (cascadeSupport (typeA (2 * m - 1)) (midWeightA m hm)).card = m := by
  rw [typeA_mid_cascadeSupport_eq m hm, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ h
  simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hv := congrFun (congrArg (vecA (2 * m - 1)) h) ⟨j₁, by omega⟩
  rw [vecA_rootA (2 * m - 1) (by omega) (by omega),
    vecA_rootA (2 * m - 1) (by omega) (by omega)] at hv
  dsimp only at hv
  split_ifs at hv <;> omega

/-- Ambient `ℤ^{2m}` coordinates of `twoLamVec (typeA (2 * m - 1)) (midWeightA m hm)`:
`+1` on the first `m` entries and `-1` on the last `m` entries. -/
theorem vecA_twoLamVec_mid (m : ℕ) (hm : 1 ≤ m) (k : Fin ((2 * m - 1) + 1)) :
    vecA (2 * m - 1) (twoLamVec (typeA (2 * m - 1)) (midWeightA m hm)) k =
      if k.val < m then 1 else -1 := by
  have hinj : Set.InjOn (fun j => rootA (2 * m - 1) j (2 * m - 2 - j))
      (Finset.range m : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hv := congrFun (congrArg (vecA (2 * m - 1)) h) ⟨j₁, by omega⟩
    rw [vecA_rootA (2 * m - 1) (by omega) (by omega),
      vecA_rootA (2 * m - 1) (by omega) (by omega)] at hv
    dsimp only at hv; split_ifs at hv <;> omega
  rw [simplyLaced_twoLamVec_eq_sum_support (typeA_mid_isSelfDualMinuscule m hm)]
  rw [vecA_sum, typeA_mid_cascadeSupport_eq m hm, Finset.sum_image hinj]
  have hterm : ∀ j ∈ Finset.range m,
      vecA (2 * m - 1) (rootA (2 * m - 1) j (2 * m - 2 - j)) k =
        (if k.val = j then 1 else 0) - (if k.val = 2 * m - 1 - j then 1 else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [vecA_rootA (2 * m - 1) (by omega) (by omega)]
    have hsub : 2 * m - 2 - j + 1 = 2 * m - 1 - j := by omega
    rw [hsub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hk_lt := k.isLt
  have hs1 : ∑ j ∈ Finset.range m, (if k.val = j then (1 : ℤ) else 0) = if k.val < m then 1 else 0 := by
    by_cases hk : k.val < m
    · rw [ite_eq_left hk, Finset.sum_eq_single k.val]
      · simp
      · intro j _ hj; rw [ite_eq_right (Ne.symm hj)]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact ite_eq_right (by omega)
  have hs2 : ∑ j ∈ Finset.range m, (if k.val = 2 * m - 1 - j then (1 : ℤ) else 0) =
      if m ≤ k.val then 1 else 0 := by
    by_cases hk : m ≤ k.val
    · rw [ite_eq_left hk, Finset.sum_eq_single (2 * m - 1 - k.val)]
      · exact ite_eq_left (by omega)
      · intro j hj hne
        rw [Finset.mem_range] at hj
        exact ite_eq_right (by omega)
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact ite_eq_right (by omega)
  rw [hs1, hs2]
  split_ifs <;> omega

/-- The positive root `e_i - e_{m+j}` in the lower-left `m × m` block of `A_{2m-1}`. -/
def blockRootA (m : ℕ) (hm : 1 ≤ m) (i j : Fin m) : ↥(typeA (2 * m - 1)).posRoots :=
  ⟨rootA (2 * m - 1) i.val (m - 1 + j.val),
    (mem_posRootsA (2 * m - 1) _).mpr ⟨i.val, m - 1 + j.val, by omega, by omega, rfl⟩⟩

theorem vecA_blockRootA (m : ℕ) (hm : 1 ≤ m) (i j : Fin m) (k : Fin ((2 * m - 1) + 1)) :
    vecA (2 * m - 1) (blockRootA m hm i j).val k =
      (if k.val = i.val then 1 else 0) - (if k.val = m + j.val then 1 else 0) := by
  unfold blockRootA
  rw [vecA_rootA (2 * m - 1) (by omega) (by omega)]
  have hadd : m - 1 + j.val + 1 = m + j.val := by omega
  rw [hadd]

theorem blockRootA_inj (m : ℕ) (hm : 1 ≤ m) {i₁ j₁ i₂ j₂ : Fin m}
    (h : blockRootA m hm i₁ j₁ = blockRootA m hm i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : i₁.val = i₂.val := by
    have hv := congrFun (congrArg (fun β : ↥(typeA (2 * m - 1)).posRoots => vecA (2 * m - 1) β.val) h)
      ⟨i₁.val, by omega⟩
    rw [vecA_blockRootA, vecA_blockRootA] at hv
    dsimp only at hv; split_ifs at hv <;> omega
  have hj : j₁.val = j₂.val := by
    have hv := congrFun (congrArg (fun β : ↥(typeA (2 * m - 1)).posRoots => vecA (2 * m - 1) β.val) h)
      ⟨m + j₁.val, by omega⟩
    rw [vecA_blockRootA, vecA_blockRootA] at hv
    dsimp only at hv; split_ifs at hv <;> omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- The `m`-element root set corresponding to a permutation `σ : Equiv.Perm (Fin m)`. -/
def permSetA (m : ℕ) (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) :
    Finset ↥(typeA (2 * m - 1)).posRoots :=
  Finset.univ.image (fun i : Fin m => blockRootA m hm i (σ i))

theorem permSetA_mem (m : ℕ) (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) :
    permSetA m hm σ ∈ minPartSet (typeA (2 * m - 1)) (midWeightA m hm) := by
  have hinj : Function.Injective (fun i : Fin m => blockRootA m hm i (σ i)) :=
    fun _ _ h => (blockRootA_inj m hm h).1
  rw [minPartSet, partSet, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [permSetA, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      typeA_mid_cascadeSupport_card m hm]
  · apply vecA_injective (2 * m - 1)
    funext k
    rw [vecA_sum, vecA_twoLamVec_mid m hm k, permSetA, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simp_rw [vecA_blockRootA m hm, Finset.sum_sub_distrib]
    have hk_lt := k.isLt
    have hs1 : ∑ i : Fin m, (if k.val = i.val then (1 : ℤ) else 0) = if k.val < m then 1 else 0 := by
      by_cases hk : k.val < m
      · rw [ite_eq_left hk, Finset.sum_eq_single ⟨k.val, hk⟩]
        · simp
        · intro i _ hi; exact ite_eq_right (fun h => hi (Fin.ext h.symm))
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun i _ => ite_eq_right (by have := i.isLt; omega)
    have hs2 : ∑ i : Fin m, (if k.val = m + (σ i).val then (1 : ℤ) else 0) =
        if m ≤ k.val then 1 else 0 := by
      by_cases hk : m ≤ k.val
      · rw [ite_eq_left hk, Finset.sum_eq_single (σ.symm ⟨k.val - m, by omega⟩)]
        · rw [Equiv.apply_symm_apply]; exact ite_eq_left (by dsimp; omega)
        · intro i _ hi
          refine ite_eq_right fun h => hi ?_
          apply σ.injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp; omega)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
    rw [hs1, hs2]
    split_ifs <;> omega

/-- **Canonical Bijection for `SL_{2m}` (`degrees.tex` L413–415):**
For every `m ≥ 1`, the partition sets of `2ω_m` into `m` positive roots of `A_{2m-1}`
biject canonically with `Equiv.Perm (Fin m)`. -/
def permToPartA (m : ℕ) (hm : 1 ≤ m) :
    Equiv.Perm (Fin m) ≃ ↥(minPartSet (typeA (2 * m - 1)) (midWeightA m hm)) :=
  Equiv.ofBijective (fun σ => ⟨permSetA m hm σ, permSetA_mem m hm σ⟩) ⟨
    by
      intro σ₁ σ₂ h
      have hS : permSetA m hm σ₁ = permSetA m hm σ₂ := congrArg Subtype.val h
      ext i
      have hmem : blockRootA m hm i (σ₁ i) ∈ permSetA m hm σ₂ := by
        rw [← hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨i', _, hEq⟩ := Finset.mem_image.mp hmem
      obtain ⟨hi', hj'⟩ := blockRootA_inj m hm hEq
      subst hi'
      exact congrArg Fin.val hj'.symm,
    by
      rintro ⟨S, hS⟩
      have hsl := typeA_isSimplyLaced (2 * m - 1)
      have hmin := typeA_mid_isSelfDualMinuscule m hm
      obtain ⟨hScard, hSsum, hSpair, _⟩ := simplyLaced_part_props hsl hmin hS
      rw [typeA_mid_cascadeSupport_card m hm] at hScard
      -- Every β ∈ S lies in the lower-left m × m block
      have hblock : ∀ β ∈ S, ∃ i j : Fin m, β = blockRootA m hm i j := by
        intro β hβ
        have hp := hSpair β hβ
        change wtPair (midWeightA m hm) β.val = 1 at hp
        rw [midWeightA, wtPair_unitVec_left] at hp
        obtain ⟨a, b, hab, hbn, hval⟩ := (mem_posRootsA (2 * m - 1) β.val).mp β.property
        rw [hval] at hp
        unfold rootA at hp
        dsimp only at hp
        have hab' : a ≤ m - 1 ∧ m - 1 ≤ b := by split_ifs at hp with h <;> first | exact h | omega
        refine ⟨⟨a, by omega⟩, ⟨b - (m - 1), by omega⟩, Subtype.ext ?_⟩
        rw [hval]; unfold blockRootA; dsimp only; congr 1; omega
      -- For each i < m, ∑_{β ∈ S} vecA β e_i = 1, and every term is 0 or 1, so unique β ∈ S has first index i
      have hrow : ∀ i : Fin m, ∃! j : Fin m, blockRootA m hm i j ∈ S := by
        intro i
        have hvec := congrFun (congrArg (vecA (2 * m - 1)) hSsum) ⟨i.val, by omega⟩
        rw [vecA_sum, vecA_twoLamVec_mid m hm, ite_eq_left i.isLt] at hvec
        have hterm : ∀ β ∈ S, vecA (2 * m - 1) β.val ⟨i.val, by omega⟩ =
            if ∃ j : Fin m, β = blockRootA m hm i j then 1 else 0 := by
          intro β hβ
          obtain ⟨i', j', rfl⟩ := hblock β hβ
          rw [vecA_blockRootA m hm i' j' ⟨i.val, by omega⟩]
          dsimp only
          have hne : i.val ≠ m + j'.val := by omega
          rw [ite_eq_right hne, sub_zero]
          by_cases heq : i.val = i'.val
          · have hi' : i' = i := Fin.ext heq.symm
            subst hi'
            rw [ite_eq_left rfl, ite_eq_left ⟨j', rfl⟩]
          · rw [ite_eq_right heq, ite_eq_right]
            rintro ⟨j, hEq⟩
            exact heq (congrArg Fin.val (blockRootA_inj m hm hEq).1).symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole] at hvec
        have hcard1 : (S.filter (fun β => ∃ j : Fin m, β = blockRootA m hm i j)).card = 1 := by omega
        obtain ⟨β, hβeq⟩ := Finset.card_eq_one.mp hcard1
        have hβf : β ∈ S.filter (fun β => ∃ j : Fin m, β = blockRootA m hm i j) := by
          rw [hβeq]; exact Finset.mem_singleton_self β
        obtain ⟨hβS, j, rfl⟩ := Finset.mem_filter.mp hβf
        refine ⟨j, hβS, fun j' hj' => ?_⟩
        have hf' : blockRootA m hm i j' ∈ S.filter (fun β => ∃ j : Fin m, β = blockRootA m hm i j) :=
          Finset.mem_filter.mpr ⟨hj', j', rfl⟩
        rw [hβeq, Finset.mem_singleton] at hf'
        exact (blockRootA_inj m hm hf').2
      -- Similarly for each j < m, ∑_{β ∈ S} vecA β e_{m+j} = -1, giving surjectivity on columns
      have hcol : ∀ j : Fin m, ∃ i : Fin m, blockRootA m hm i j ∈ S := by
        intro j
        have hvec := congrFun (congrArg (vecA (2 * m - 1)) hSsum) ⟨m + j.val, by omega⟩
        rw [vecA_sum, vecA_twoLamVec_mid m hm, ite_eq_right (by dsimp; omega)] at hvec
        have hterm : ∀ β ∈ S, vecA (2 * m - 1) β.val ⟨m + j.val, by omega⟩ =
            if ∃ i : Fin m, β = blockRootA m hm i j then -1 else 0 := by
          intro β hβ
          obtain ⟨i', j', rfl⟩ := hblock β hβ
          rw [vecA_blockRootA m hm i' j' ⟨m + j.val, by omega⟩]
          dsimp only
          have hne : m + j.val ≠ i'.val := by omega
          rw [ite_eq_right hne, zero_sub]
          by_cases heq : m + j.val = m + j'.val
          · have hj' : j' = j := Fin.ext (by omega)
            subst hj'
            rw [ite_eq_left rfl, ite_eq_left ⟨i', rfl⟩]
          · rw [ite_eq_right heq, neg_zero, ite_eq_right]
            rintro ⟨i, hEq⟩
            have := (blockRootA_inj m hm hEq).2
            exact heq (by rw [this])
        rw [Finset.sum_congr rfl hterm] at hvec
        by_contra hnone
        push Not at hnone
        have h0 : ∑ β ∈ S, (if ∃ i : Fin m, β = blockRootA m hm i j then (-1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun β hβ => ite_eq_right ?_
          rintro ⟨i, rfl⟩; exact hnone i hβ
        rw [h0] at hvec; omega
      let f : Fin m → Fin m := fun i => (hrow i).choose
      have hf_mem : ∀ i, blockRootA m hm i (f i) ∈ S := fun i => (hrow i).choose_spec.1
      have hf_surj : Function.Surjective f := by
        intro j
        obtain ⟨i, hi⟩ := hcol j
        exact ⟨i, ((hrow i).choose_spec.2 j hi).symm⟩
      have hf_bij : Function.Bijective f := (Finite.injective_iff_surjective.mpr hf_surj) |> fun hinj => ⟨hinj, hf_surj⟩
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f hf_bij
      refine ⟨σ, Subtype.ext ?_⟩
      change permSetA m hm σ = S
      have hsub : permSetA m hm σ ⊆ S := by
        intro β hβ
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hβ
        exact hf_mem i
      have hcard_eq : (permSetA m hm σ).card = S.card := by
        have hinj : Function.Injective (fun i : Fin m => blockRootA m hm i (σ i)) :=
          fun _ _ h => (blockRootA_inj m hm h).1
        rw [permSetA, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hScard]
      exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge⟩

/-- Cardinality of the partition set for `SL_{2m}` (`λ = ω_m`) is `m!`. -/
theorem typeA_mid_partSet_card (m : ℕ) (hm : 1 ≤ m) :
    (minPartSet (typeA (2 * m - 1)) (midWeightA m hm)).card = Nat.factorial m := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (permToPartA m hm), Fintype.card_perm,
    Fintype.card_fin]

/-- The lower-left `m × m` matrix of coordinates `(c_{e_i - e_{m+j}})` in the full Chevalley
algebra `MvPolynomial (ChevIdx (typeA (2 * m - 1))) K`. -/
def lowerLeftMatrix (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    Matrix (Fin m) (Fin m) (MvPolynomial (ChevIdx (typeA (2 * m - 1))) K) :=
  fun i j => negVar (typeA (2 * m - 1)) K (blockRootA m hm i j)

/-- The lower-left `m × m` matrix of coordinates in `Q_B = MvPolynomial ↥posRoots K`. -/
def lowerLeftMatrixQB (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    Matrix (Fin m) (Fin m) (MvPolynomial ↥(typeA (2 * m - 1)).posRoots K) :=
  fun i j => X (blockRootA m hm i j)

/-- The lower-left `m × m` matrix of coordinates on `B₁⁻`. -/
def lowerLeftMatrixBorel (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    Matrix (Fin m) (Fin m) (MvPolynomial (BorelIdx (typeA (2 * m - 1))) K) :=
  fun i j => X (Sum.inr (blockRootA m hm i j))

/-- Over any commutative ring of characteristic 2, `Matrix.det` equals the permanent
`∑ σ : Perm (Fin m), ∏ i, M i (σ i)`. -/
private theorem det_eq_sum_perm_char2 {R : Type} [CommRing R] [CharP R 2] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    M.det = ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin m, M i (σ i)) = ∏ i : Fin m, M i (σ i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]; simp
  · rw [h]; simp [CharTwo.neg_eq]

/-- Generic equality of a sum over `minPartSet (typeA (2*m-1)) ω_m` with `Matrix.det`
in any characteristic-2 commutative ring `R`. -/
private theorem sum_minPartSetA_eq_det {R : Type} [CommRing R] [CharP R 2]
    (m : ℕ) (hm : 1 ≤ m) (f : ↥(typeA (2 * m - 1)).posRoots → R) :
    ∑ S ∈ minPartSet (typeA (2 * m - 1)) (midWeightA m hm), ∏ β ∈ S, f β =
      Matrix.det (fun i j : Fin m => f (blockRootA m hm i j)) := by
  rw [det_eq_sum_perm_char2 (fun i j : Fin m => f (blockRootA m hm i j))]
  rw [← Finset.sum_attach (minPartSet (typeA (2 * m - 1)) (midWeightA m hm))]
  symm
  refine Fintype.sum_equiv (permToPartA m hm) _ _ fun σ => ?_
  change (∏ i : Fin m, f (blockRootA m hm i (σ i))) = ∏ β ∈ permSetA m hm σ, f β
  have hinj : Function.Injective (fun i : Fin m => blockRootA m hm i (σ i)) :=
    fun _ _ h => (blockRootA_inj m hm h).1
  rw [permSetA, Finset.prod_image (fun _ _ _ _ h => hinj h)]

/-- **Determinant Formula for `SL_{2m}` (`ex:spin`, `degrees.tex` L413–415):**
In characteristic 2, the partition polynomial `p_{ω_m}` equals the determinant of the
lower-left `m × m` block `(c_{e_i - e_{m+j}})` in `Sym(g^*)`, `Q_B`, and `B₁⁻`. -/
theorem typeA_partPoly_eq_det (K : Type) [Field K] [CharP K 2] (m : ℕ) (hm : 1 ≤ m) :
    partPoly (typeA (2 * m - 1)) K (minPartSet (typeA (2 * m - 1)) (midWeightA m hm)) =
      Matrix.det (lowerLeftMatrix K m hm) ∧
    partPolyQB (typeA (2 * m - 1)) K (minPartSet (typeA (2 * m - 1)) (midWeightA m hm)) =
      Matrix.det (lowerLeftMatrixQB K m hm) ∧
    partPolyBorel (typeA (2 * m - 1)) K (minPartSet (typeA (2 * m - 1)) (midWeightA m hm)) =
      Matrix.det (lowerLeftMatrixBorel K m hm) :=
  ⟨sum_minPartSetA_eq_det m hm (negVar (typeA (2 * m - 1)) K),
   sum_minPartSetA_eq_det m hm X,
   sum_minPartSetA_eq_det m hm (fun β => X (Sum.inr β))⟩

/-- **Full `SL_{2m}` Determinant Cocycle, `U`-Invariance, and Cascade Evaluation:**
For every `m ≥ 1` and every characteristic-2 field `K`, the lower-left `m × m` determinant
is a `dQ`-cocycle on full `sl_{2m}` and on `B₁⁻`, is `U`-invariant under every positive
root subgroup `x_α(t)`, and evaluates to `1` on the Kostant cascade element. -/
theorem typeA_det_cocycle (K : Type) [Field K] [CharP K 2] (m : ℕ) (hm : 1 ≤ m) :
    chevDer (typeA (2 * m - 1)) K (Matrix.det (lowerLeftMatrix K m hm)) = 0 ∧
    borelDer (typeA (2 * m - 1)) K (Matrix.det (lowerLeftMatrixBorel K m hm)) = 0 ∧
    (∀ (α : ↥(typeA (2 * m - 1)).posRoots) (t : K),
      posRootAction (typeA (2 * m - 1)) K α t (Matrix.det (lowerLeftMatrixQB K m hm)) =
        Matrix.det (lowerLeftMatrixQB K m hm)) ∧
    cascadeEval (typeA (2 * m - 1)) K (Matrix.det (lowerLeftMatrix K m hm)) = 1 := by
  have hsl := typeA_isSimplyLaced (2 * m - 1)
  have hmin := typeA_mid_isSelfDualMinuscule m hm
  obtain ⟨h1, h2, h3⟩ := typeA_partPoly_eq_det K m hm
  rw [← h1, ← h2, ← h3]
  exact ⟨simplyLaced_partPoly_cocycle hsl hmin,
    simplyLaced_partPoly_borel_cocycle hsl hmin,
    fun α t => simplyLaced_partPoly_U_invariant hsl hmin α t,
    simplyLaced_partPoly_cascadeEval hsl hmin⟩

end
end CharTwo.Spin
