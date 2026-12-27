import CharTwo.ExampleSpinPartitions
import CharTwo.ExampleSpinE7Dim
import CharTwo.DegreeTableE8

/-!
# Example 10.8, Case 4: The 45-Term `E₇` Cubic, 56 Weyl Translates, and Atamanova–Luzgarev `E₈` Matching

Formalizes `degrees.tex` L433–464 (`ex:spin`, type `E₇`) with pure kernel proofs (zero `native_decide`):
1. `typeE7_isSimplyLaced` & `typeE7_omega7_isSelfDualMinuscule`: `E₇` is simply laced and `ω₇`
   (`unitVec 6`) is self-dual and minuscule, with `cascadeSupport` of card `3` and
   `2ω₇ = [2, 3, 4, 6, 5, 4, 3]`.
2. **45-Term Cubic Enumeration (`e7_minPartSet_card_45`, `e7_cubic_support_27_deg5`):**
   - `minPartSet typeE7 (unitVec 6)` has exact cardinality `45`, supported on the `27` positive
     roots with `c₇ = 1`.
   - Every one of the `27` roots lies in **exactly `5`** of the `45` triples (`27 * 5 = 3 * 45`).
3. **Perpendicular `D₆` 5-Pair Decomposition (`e7_perp_D6_five_pairs`, `degrees.tex` L436–442):**
   - Exactly `30` positive roots of `E₇` are orthogonal to the highest root `θ_{E₇} = [2,2,3,4,3,2,1]`.
   - `2ω₇ - θ_{E₇} = [0,1,1,2,2,2,2]` is orthogonal to `θ_{E₇}`, pairs to `2` at node 7 and `0`
     at nodes `2..6`, and decomposes in **exactly `5`** ways as a sum of two perpendicular roots.
4. **Full `e₇` Cocycle, `B₁⁻` Cocycle, `U`-Invariance, and Cascade Evaluation (`e7_cubic_cocycle`):**
   - `chevDer typeE7 K (e7Cubic K) = 0`, `borelDer typeE7 K (e7CubicBorel K) = 0`,
     `posRootAction typeE7 K α t (e7CubicQB K) = e7CubicQB K`, `cascadeEval typeE7 K (e7Cubic K) = 1`.
5. **56 Weyl Translates (`e7_56_weyl_translates`):**
   - General Weyl-translation invariance of `chevDer`-cocycles on simply laced `R` (`weylTranslate_cocycle`).
   - For every `μ ∈ W(E₇) · ω₇` (all 56 distinct weights from `e7Orbit56L`), the set of ALL
     3-element signed-root subsets summing to `2μ` has exact cardinality `45`, is pairwise
     orthogonal, and yields a nonzero `chevDer`-cocycle on full `e₇` of weight `2μ`.
6. **Atamanova–Luzgarev `E₈` Matching (`e8_atamanova_luzgarev_matching`, `degrees.tex` L456–463):**
   - In `typeE8`, there are **exactly `56`** grade-1 positive roots `δ` (`δ 7 = 1`).
   - For every such `δ`, `(2δ - θ_{E₈}) 7 = 0` (`E₇`-subspace); for `δ = α₈`, its simple-coroot
     pairings on nodes `1..7` equal `(0, 0, 0, 0, 0, 0, -2)` (`-2ω₇`).
   - The map `δ ↦ μ(δ)` bijects the `56` grade-1 roots of `E₈` with the `56` weights of `W(E₇) · ω₇`,
     and for EVERY `δ`, the set of ALL signed `E₇`-root triples summing to `trunc(2δ - θ_{E₈})`
     has exact cardinality `45` and agrees with the negated Weyl translate of the `E₇` cubic
     (`56 * 45 = 2520` triples, matching `c_β = E_{-β}^*`).
-/
namespace CharTwo.Spin
open CharTwo CharTwo.DegreeTable MvPolynomial
noncomputable section
set_option autoImplicit false

/-! ### List-level helpers for `E₇` and `E₈` kernel certification -/

private def addL (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b
private def subL (a b : List ℤ) : List ℤ := List.zipWith (· - ·) a b
private def negL (a : List ℤ) : List ℤ := a.map (- ·)

private theorem ofList_addL {n : ℕ} {a b : List ℤ} (ha : a.length = n) (hb : b.length = n) :
    ofList n (addL a b) = ofList n a + ofList n b := by
  funext i
  unfold ofList addL
  have h1 : i.val < a.length := ha ▸ i.isLt
  have h2 : i.val < b.length := hb ▸ i.isLt
  have h3 : i.val < (List.zipWith (· + ·) a b).length := by simp [ha, hb, i.isLt]
  simp only [Pi.add_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, List.getElem_zipWith, Option.getD_some]

private theorem ofList_subL {n : ℕ} {a b : List ℤ} (ha : a.length = n) (hb : b.length = n) :
    ofList n (subL a b) = ofList n a - ofList n b := by
  funext i
  unfold ofList subL
  have h1 : i.val < a.length := ha ▸ i.isLt
  have h2 : i.val < b.length := hb ▸ i.isLt
  have h3 : i.val < (List.zipWith (· - ·) a b).length := by simp [ha, hb, i.isLt]
  simp only [Pi.sub_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, List.getElem_zipWith, Option.getD_some]

private theorem ofList_negL {n : ℕ} {a : List ℤ} (ha : a.length = n) :
    ofList n (negL a) = -ofList n a := by
  funext i
  unfold ofList negL
  have h1 : i.val < a.length := ha ▸ i.isLt
  have h2 : i.val < (a.map (- ·)).length := by simp [ha, i.isLt]
  simp only [Pi.neg_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem_map, Option.getD_some]

private theorem ofList_inj' {n : ℕ} {a b : List ℤ} (ha : a.length = n) (hb : b.length = n)
    (h : ofList n a = ofList n b) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hi _
  have h1 := congrFun h ⟨i, ha ▸ hi⟩
  unfold ofList at h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (hb ▸ ha ▸ hi), Option.getD_some] at h1
  exact h1

private theorem list_of_ofList {n : ℕ} {a : List ℤ} (ha : a.length = n) :
    (List.finRange n).map (ofList n a) = a := by
  apply List.ext_getElem (by simp [ha])
  intro i _ hi2
  simp only [List.getElem_map, List.getElem_finRange]
  unfold ofList
  simp [List.getD_eq_getElem?_getD, hi2]

private theorem wtPair_unitVec_left7 (i : Fin 7) (y : Fin 7 → ℤ) :
    wtPair (unitVec i) y = y i := by
  unfold wtPair unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### `E₇` is simply laced and `ω₇` is self-dual minuscule -/

/-- `typeE7` is simply laced. -/
theorem typeE7_isSimplyLaced : IsSimplyLaced typeE7 where
  sym_one _ := rfl
  coroot_eq x hx := by
    have hlen : ∀ r ∈ treeE7.toRoots, r.length = 7 := by
      have : treeE7.toRoots.all (fun r => r.length == 7) = true := by decide
      intro r hr; exact beq_iff_eq.mp (List.all_eq_true.mp this r hr)
    have hlk : ∀ r ∈ treeE7.toRoots, treeE7.lookup r = some r := by
      have : treeE7.toRoots.all (fun r => treeE7.lookup r == some r) = true := by decide
      intro r hr; exact beq_iff_eq.mp (List.all_eq_true.mp this r hr)
    have hxL : x ∈ (treeE7.toRoots.map (ofList 7)).toFinset := hx
    rw [List.mem_toFinset, List.mem_map] at hxL
    obtain ⟨r, hr, rfl⟩ := hxL
    change ofList 7 ((treeE7.lookup ((List.finRange 7).map (ofList 7 r))).getD []) = ofList 7 r
    rw [list_of_ofList (hlen r hr), hlk r hr, Option.getD_some]

/-- `ω₇` (`unitVec 6`) is self-dual and minuscule in `typeE7`. -/
theorem typeE7_omega7_isSelfDualMinuscule : IsSelfDualMinuscule typeE7 (unitVec 6) where
  selfDual i := by
    fin_cases i <;> decide
  nonneg i := by
    fin_cases i <;> decide
  minuscule x hx := by
    rw [typeE7_isSimplyLaced.coroot_eq x hx, wtPair_unitVec_left7]
    have hc6 : ∀ r ∈ treeE7.toRoots, r.getD 6 0 = 0 ∨ r.getD 6 0 = 1 := by
      have : treeE7.toRoots.all (fun r => r.getD 6 0 == 0 || r.getD 6 0 == 1) = true := by decide
      intro r hr
      have h := List.all_eq_true.mp this r hr
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact h
    have hxL : x ∈ (treeE7.toRoots.map (ofList 7)).toFinset := hx
    rw [List.mem_toFinset, List.mem_map] at hxL
    obtain ⟨r, hr, rfl⟩ := hxL
    exact hc6 r hr

/-- `2ω₇` in simple-root coordinates of `E₇`: `[2, 3, 4, 6, 5, 4, 3]`. -/
def twoOmega7L : List ℤ := [2, 3, 4, 6, 5, 4, 3]

/-- The 3 cascade roots of `E₇` pairing to `1` with `ω₇`. -/
def cascadeE7SupportL : List (List ℤ) :=
  [[2, 2, 3, 4, 3, 2, 1], [0, 1, 1, 2, 2, 2, 1], [0, 0, 0, 0, 0, 0, 1]]

theorem typeE7_cascadeSupport_eq :
    cascadeSupport typeE7 (unitVec 6) = (cascadeE7SupportL.map (ofList 7)).toFinset ∧
    (cascadeSupport typeE7 (unitVec 6)).card = 3 ∧
    twoLamVec typeE7 (unitVec 6) = ofList 7 twoOmega7L := by
  have hcas_mem : ∀ r ∈ cascadeE7L, ofList 7 r ∈ typeE7.posRoots := fun r hr =>
    typeE7.cascade_valid.subset (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have hsupp_eq : cascadeSupport typeE7 (unitVec 6) = (cascadeE7SupportL.map (ofList 7)).toFinset := by
    ext x
    simp only [cascadeSupport, Finset.mem_filter, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hcas, hp⟩
      have hcas' : x ∈ (cascadeE7L.map (ofList 7)).toFinset := hcas
      rw [List.mem_toFinset, List.mem_map] at hcas'
      obtain ⟨r, hr, rfl⟩ := hcas'
      rw [typeE7_isSimplyLaced.coroot_eq _ (hcas_mem r hr), wtPair_unitVec_left7] at hp
      have : r ∈ cascadeE7SupportL := by
        simp only [cascadeE7L, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | decide | (revert hp; decide)
      exact ⟨r, this, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      have hrC : r ∈ cascadeE7L := by
        simp only [cascadeE7SupportL, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide
      refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hrC, rfl⟩), ?_⟩
      rw [typeE7_isSimplyLaced.coroot_eq _ (hcas_mem r hrC), wtPair_unitVec_left7]
      simp only [cascadeE7SupportL, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
  have hnd : (cascadeE7SupportL.map (ofList 7)).Nodup := by
    have hndL : cascadeE7SupportL.Nodup := by decide
    have hlen : ∀ r ∈ cascadeE7SupportL, r.length = 7 := by
      have : cascadeE7SupportL.all (fun r => r.length == 7) = true := by decide
      intro r hr; exact beq_iff_eq.mp (List.all_eq_true.mp this r hr)
    exact List.Nodup.map_on (fun a ha b hb h => ofList_inj' (hlen a ha) (hlen b hb) h) hndL
  have hcard : (cascadeSupport typeE7 (unitVec 6)).card = 3 := by
    rw [hsupp_eq, List.toFinset_card_of_nodup hnd]; decide
  have htwo : twoLamVec typeE7 (unitVec 6) = ofList 7 twoOmega7L := by
    rw [simplyLaced_twoLamVec_eq_sum_support typeE7_omega7_isSelfDualMinuscule, hsupp_eq]
    have hne12 : ofList 7 [2, 2, 3, 4, 3, 2, 1] ≠ ofList 7 [0, 1, 1, 2, 2, 2, 1] :=
      fun h => by have := congrFun h 0; revert this; decide
    have hne13 : ofList 7 [2, 2, 3, 4, 3, 2, 1] ≠ ofList 7 [0, 0, 0, 0, 0, 0, 1] :=
      fun h => by have := congrFun h 0; revert this; decide
    have hne23 : ofList 7 [0, 1, 1, 2, 2, 2, 1] ≠ ofList 7 [0, 0, 0, 0, 0, 0, 1] :=
      fun h => by have := congrFun h 1; revert this; decide
    simp only [cascadeE7SupportL, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil]
    rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_insert (by simp), Finset.sum_empty, add_zero]
    funext i; fin_cases i <;> decide
  exact ⟨hsupp_eq, hcard, htwo⟩

/-! ### Pure-kernel enumeration of the 45 triples and perpendicular `D₆` 5-pair check -/

/-- The 27 positive roots of `E₇` with `c₇ = 1` in sorted list order. -/
def e7Roots27L : List (List ℤ) :=
  rootsE7L.filter (fun r => r.getD 6 0 == 1)

/-- Strict lexicographic order on `List ℤ`. -/
private def ltListZ : List ℤ → List ℤ → Bool
  | [], _ :: _ => true
  | a :: as, b :: bs => if a < b then true else if a == b then ltListZ as bs else false
  | _, _ => false

/-- Generator for all sorted triples `(a, b, c)` in `e7Roots27L` (`a < b < c`) summing to `twoOmega7L`. -/
def genE7Triples45 : List (List ℤ × List ℤ × List ℤ) :=
  e7Roots27L.flatMap fun a =>
    e7Roots27L.filterMap fun b =>
      if ltListZ a b then
        let c := subL (subL twoOmega7L a) b
        if ltListZ b c && (treeE7.lookup c == some c) && (c.getD 6 0 == 1) then
          some (a, b, c)
        else none
      else none

private theorem e7Roots27L_len : e7Roots27L.length = 27 := by decide
private theorem e7Roots27L_nodup : e7Roots27L.Nodup := by decide
private theorem genE7Triples45_len : genE7Triples45.length = 45 := by decide
private theorem genE7Triples45_nodup : genE7Triples45.Nodup := by decide

private theorem e7Roots27L_check_mem_tree :
    e7Roots27L.all (fun r => treeE7.lookup r == some r && r.length == 7 && r.getD 6 0 == 1) = true := by
  decide

private theorem treeE7_roots_eq_rootsE7L : treeE7.toRoots = rootsE7L := by decide

private theorem ltListZ_irrefl_all :
    e7Roots27L.all (fun a => !ltListZ a a) = true := by decide

private theorem ltListZ_trans_total :
    e7Roots27L.all (fun a => e7Roots27L.all (fun b =>
      a == b || ltListZ a b || ltListZ b a)) = true ∧
    e7Roots27L.all (fun a => e7Roots27L.all (fun b =>
      !(ltListZ a b && ltListZ b a))) = true := by
  decide

private theorem genE7Triples45_valid :
    genE7Triples45.all (fun t =>
      e7Roots27L.contains t.1 && e7Roots27L.contains t.2.1 && e7Roots27L.contains t.2.2 &&
      ltListZ t.1 t.2.1 && ltListZ t.2.1 t.2.2 &&
      (addL (addL t.1 t.2.1) t.2.2 == twoOmega7L)) = true := by
  decide

/-- Every one of the 27 positive roots with `c₇ = 1` lies in EXACTLY 5 of the 45 triples. -/
private theorem genE7Triples45_deg5_check :
    e7Roots27L.all (fun r =>
      (genE7Triples45.filter (fun t => t.1 == r || t.2.1 == r || t.2.2 == r)).length == 5) = true := by
  decide

/-- Completeness check: every sorted triple `a < b < c` in `e7Roots27L` with `a + b + c = twoOmega7L`
appears in `genE7Triples45`. -/
private theorem genE7Triples45_complete_check :
    e7Roots27L.all (fun a =>
      e7Roots27L.all (fun b =>
        if ltListZ a b then
          let c := subL (subL twoOmega7L a) b
          if ltListZ b c && (treeE7.lookup c == some c) && (c.getD 6 0 == 1) then
            genE7Triples45.contains (a, b, c)
          else true
        else true)) = true := by
  decide

/-- Map a triple `(a, b, c)` in `genE7Triples45` to a 3-element `Finset ↥typeE7.posRoots`. -/
private def tripleToFinset (t : List ℤ × List ℤ × List ℤ) : Finset ↥typeE7.posRoots :=
  if h : ofList 7 t.1 ∈ typeE7.posRoots ∧ ofList 7 t.2.1 ∈ typeE7.posRoots ∧
      ofList 7 t.2.2 ∈ typeE7.posRoots then
    {⟨ofList 7 t.1, h.1⟩, ⟨ofList 7 t.2.1, h.2.1⟩, ⟨ofList 7 t.2.2, h.2.2⟩}
  else ∅

private theorem mem_posRootsE7_of_e7Roots27L {r : List ℤ} (hr : r ∈ e7Roots27L) :
    ofList 7 r ∈ typeE7.posRoots := by
  have hr' : r ∈ rootsE7L := (List.mem_filter.mp hr).1
  change ofList 7 r ∈ (treeE7.toRoots.map (ofList 7)).toFinset
  rw [treeE7_roots_eq_rootsE7L, List.mem_toFinset, List.mem_map]
  exact ⟨r, hr', rfl⟩

private theorem len_of_e7Roots27L {r : List ℤ} (hr : r ∈ e7Roots27L) : r.length = 7 := by
  have h := List.all_eq_true.mp e7Roots27L_check_mem_tree r hr
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

private theorem c6_of_e7Roots27L {r : List ℤ} (hr : r ∈ e7Roots27L) : r.getD 6 0 = 1 := by
  have h := List.all_eq_true.mp e7Roots27L_check_mem_tree r hr
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem ltListZ_asym {a b : List ℤ} (ha : a ∈ e7Roots27L) (hb : b ∈ e7Roots27L)
    (hab : ltListZ a b = true) : ltListZ b a = false := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ltListZ_trans_total.2 a ha) b hb
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h
  rcases h with h1 | h2
  · rw [hab] at h1; exact absurd h1 (by decide)
  · exact h2

private theorem ltListZ_ne {a b : List ℤ} (ha : a ∈ e7Roots27L) (hb : b ∈ e7Roots27L)
    (hab : ltListZ a b = true) : a ≠ b := by
  intro hEq
  subst hEq
  have h := List.all_eq_true.mp ltListZ_irrefl_all a ha
  rw [hab] at h; exact absurd h (by decide)

private theorem ltListZ_trans {a b c : List ℤ} (ha : a ∈ e7Roots27L) (hb : b ∈ e7Roots27L)
    (hc : c ∈ e7Roots27L) (hab : ltListZ a b = true) (hbc : ltListZ b c = true) :
    ltListZ a c = true := by
  have htr : e7Roots27L.all (fun a => e7Roots27L.all (fun b => e7Roots27L.all (fun c =>
      !(ltListZ a b && ltListZ b c) || ltListZ a c))) = true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp htr a ha) b hb) c hc
  simpa [hab, hbc] using h

private theorem genE7Triples45_props {t : List ℤ × List ℤ × List ℤ} (ht : t ∈ genE7Triples45) :
    t.1 ∈ e7Roots27L ∧ t.2.1 ∈ e7Roots27L ∧ t.2.2 ∈ e7Roots27L ∧
    ltListZ t.1 t.2.1 = true ∧ ltListZ t.2.1 t.2.2 = true ∧
    addL (addL t.1 t.2.1) t.2.2 = twoOmega7L := by
  have h := List.all_eq_true.mp genE7Triples45_valid t ht
  simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem tripleToFinset_injOn :
    ∀ t₁ ∈ genE7Triples45, ∀ t₂ ∈ genE7Triples45,
      tripleToFinset t₁ = tripleToFinset t₂ → t₁ = t₂ := by
  intro t₁ ht₁ t₂ ht₂ hEq
  obtain ⟨h1a, h1b, h1c, h1ab, h1bc, _⟩ := genE7Triples45_props ht₁
  obtain ⟨h2a, h2b, h2c, h2ab, h2bc, _⟩ := genE7Triples45_props ht₂
  have h1ac := ltListZ_trans h1a h1b h1c h1ab h1bc
  have h2ac := ltListZ_trans h2a h2b h2c h2ab h2bc
  have hp1 : ofList 7 t₁.1 ∈ typeE7.posRoots ∧ ofList 7 t₁.2.1 ∈ typeE7.posRoots ∧
      ofList 7 t₁.2.2 ∈ typeE7.posRoots :=
    ⟨mem_posRootsE7_of_e7Roots27L h1a, mem_posRootsE7_of_e7Roots27L h1b, mem_posRootsE7_of_e7Roots27L h1c⟩
  have hp2 : ofList 7 t₂.1 ∈ typeE7.posRoots ∧ ofList 7 t₂.2.1 ∈ typeE7.posRoots ∧
      ofList 7 t₂.2.2 ∈ typeE7.posRoots :=
    ⟨mem_posRootsE7_of_e7Roots27L h2a, mem_posRootsE7_of_e7Roots27L h2b, mem_posRootsE7_of_e7Roots27L h2c⟩
  unfold tripleToFinset at hEq
  rw [dite_eq_left hp1, dite_eq_left hp2] at hEq
  have hmem_of : ∀ x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (List ℤ)),
      x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (List ℤ)) := by
    intro x hx
    have hx_in : x = t₁.1 ∨ x = t₁.2.1 ∨ x = t₁.2.2 := by simpa using hx
    have hx_mem : ofList 7 x ∈ typeE7.posRoots := by
      rcases hx_in with rfl | rfl | rfl
      · exact hp1.1
      · exact hp1.2.1
      · exact hp1.2.2
    have hsub : (⟨ofList 7 x, hx_mem⟩ : ↥typeE7.posRoots) ∈
        ({⟨ofList 7 t₂.1, hp2.1⟩, ⟨ofList 7 t₂.2.1, hp2.2.1⟩, ⟨ofList 7 t₂.2.2, hp2.2.2⟩} : Finset ↥typeE7.posRoots) := by
      rw [← hEq]; rcases hx_in with rfl | rfl | rfl <;> simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hsub
    have hxlen : x.length = 7 := by
      rcases hx_in with rfl | rfl | rfl
      · exact len_of_e7Roots27L h1a
      · exact len_of_e7Roots27L h1b
      · exact len_of_e7Roots27L h1c
    rcases hsub with h | h | h
    · rw [ofList_inj' hxlen (len_of_e7Roots27L h2a) h]; simp
    · rw [ofList_inj' hxlen (len_of_e7Roots27L h2b) h]; simp
    · rw [ofList_inj' hxlen (len_of_e7Roots27L h2c) h]; simp
  have hmem_of2 : ∀ x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (List ℤ)),
      x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (List ℤ)) := by
    intro x hx
    have hx_in : x = t₂.1 ∨ x = t₂.2.1 ∨ x = t₂.2.2 := by simpa using hx
    have hx_mem : ofList 7 x ∈ typeE7.posRoots := by
      rcases hx_in with rfl | rfl | rfl
      · exact hp2.1
      · exact hp2.2.1
      · exact hp2.2.2
    have hsub : (⟨ofList 7 x, hx_mem⟩ : ↥typeE7.posRoots) ∈
        ({⟨ofList 7 t₁.1, hp1.1⟩, ⟨ofList 7 t₁.2.1, hp1.2.1⟩, ⟨ofList 7 t₁.2.2, hp1.2.2⟩} : Finset ↥typeE7.posRoots) := by
      rw [hEq]; rcases hx_in with rfl | rfl | rfl <;> simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hsub
    have hxlen : x.length = 7 := by
      rcases hx_in with rfl | rfl | rfl
      · exact len_of_e7Roots27L h2a
      · exact len_of_e7Roots27L h2b
      · exact len_of_e7Roots27L h2c
    rcases hsub with h | h | h
    · rw [ofList_inj' hxlen (len_of_e7Roots27L h1a) h]; simp
    · rw [ofList_inj' hxlen (len_of_e7Roots27L h1b) h]; simp
    · rw [ofList_inj' hxlen (len_of_e7Roots27L h1c) h]; simp
  have heq1 : t₁.1 = t₂.1 := by
    have hm1 : t₁.1 = t₂.1 ∨ t₁.1 = t₂.2.1 ∨ t₁.1 = t₂.2.2 := by simpa using hmem_of t₁.1 (by simp)
    have hm2 : t₂.1 = t₁.1 ∨ t₂.1 = t₁.2.1 ∨ t₂.1 = t₁.2.2 := by simpa using hmem_of2 t₂.1 (by simp)
    rcases hm1 with h | h | h
    · exact h
    · exfalso; rcases hm2 with h' | h' | h'
      · exact ltListZ_ne h2a h2b h2ab (h'.trans h)
      · rw [h, ← h'] at h1ab; rw [ltListZ_asym h2a h2b h2ab] at h1ab; exact absurd h1ab (by decide)
      · rw [h, ← h'] at h1ac; rw [ltListZ_asym h2a h2b h2ab] at h1ac; exact absurd h1ac (by decide)
    · exfalso; rcases hm2 with h' | h' | h'
      · exact ltListZ_ne h2a h2c h2ac (h'.trans h)
      · rw [h, ← h'] at h1ab; rw [ltListZ_asym h2a h2c h2ac] at h1ab; exact absurd h1ab (by decide)
      · rw [h, ← h'] at h1ac; rw [ltListZ_asym h2a h2c h2ac] at h1ac; exact absurd h1ac (by decide)
  have heq3 : t₁.2.2 = t₂.2.2 := by
    have hm1 : t₁.2.2 = t₂.1 ∨ t₁.2.2 = t₂.2.1 ∨ t₁.2.2 = t₂.2.2 := by simpa using hmem_of t₁.2.2 (by simp)
    have hm2 : t₂.2.2 = t₁.1 ∨ t₂.2.2 = t₁.2.1 ∨ t₂.2.2 = t₁.2.2 := by simpa using hmem_of2 t₂.2.2 (by simp)
    rcases hm1 with h | h | h
    · exfalso; rcases hm2 with h' | h' | h'
      · rw [← h, h'] at h2ac; rw [ltListZ_asym h1a h1c h1ac] at h2ac; exact absurd h2ac (by decide)
      · rw [← h, h'] at h2ac; rw [ltListZ_asym h1b h1c h1bc] at h2ac; exact absurd h2ac (by decide)
      · exact ltListZ_ne h2a h2c h2ac (h.symm.trans h'.symm)
    · exfalso; rcases hm2 with h' | h' | h'
      · rw [← h, h'] at h2bc; rw [ltListZ_asym h1a h1c h1ac] at h2bc; exact absurd h2bc (by decide)
      · rw [← h, h'] at h2bc; rw [ltListZ_asym h1b h1c h1bc] at h2bc; exact absurd h2bc (by decide)
      · exact ltListZ_ne h2b h2c h2bc (h.symm.trans h'.symm)
    · exact h
  have heq2 : t₁.2.1 = t₂.2.1 := by
    have hm1 : t₁.2.1 = t₂.1 ∨ t₁.2.1 = t₂.2.1 ∨ t₁.2.1 = t₂.2.2 := by simpa using hmem_of t₁.2.1 (by simp)
    rcases hm1 with h | h | h
    · exfalso; exact ltListZ_ne h1a h1b h1ab (heq1.trans h.symm)
    · exact h
    · exfalso; exact ltListZ_ne h1b h1c h1bc (h.trans heq3.symm)
  exact Prod.ext heq1 (Prod.ext heq2 heq3)

private theorem e7_minPartSet_eq_gen :
    minPartSet typeE7 (unitVec 6) = (genE7Triples45.map tripleToFinset).toFinset := by
  ext S
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · intro hS
    obtain ⟨hcard, hsum, hpair, _⟩ :=
      simplyLaced_part_props typeE7_isSimplyLaced typeE7_omega7_isSelfDualMinuscule hS
    rw [typeE7_cascadeSupport_eq.2.1] at hcard
    rw [typeE7_cascadeSupport_eq.2.2] at hsum
    -- Extract the 3 distinct elements of S
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    have hmem27 : ∀ β : ↥typeE7.posRoots, β ∈ ({x, y, z} : Finset ↥typeE7.posRoots) →
        ∃ r ∈ e7Roots27L, β.val = ofList 7 r := by
      intro β hβ
      have hp := hpair β hβ
      rw [wtPair_unitVec_left7] at hp
      have hβL : β.val ∈ (treeE7.toRoots.map (ofList 7)).toFinset := β.property
      rw [treeE7_roots_eq_rootsE7L, List.mem_toFinset, List.mem_map] at hβL
      obtain ⟨r, hr, hr_eq⟩ := hβL
      refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hr_eq.symm⟩
      have h6 : r.getD 6 0 = 1 := (congrFun hr_eq 6).trans hp
      exact beq_iff_eq.mpr h6
    obtain ⟨rx, hrx, hx_eq⟩ := hmem27 x (by simp)
    obtain ⟨ry, hry, hy_eq⟩ := hmem27 y (by simp)
    obtain ⟨rz, hrz, hz_eq⟩ := hmem27 z (by simp)
    -- Sort rx, ry, rz via ltListZ_trans_total
    have hne_xy : rx ≠ ry := fun h => hxy (Subtype.ext (by rw [hx_eq, hy_eq, h]))
    have hne_xz : rx ≠ rz := fun h => hxz (Subtype.ext (by rw [hx_eq, hz_eq, h]))
    have hne_yz : ry ≠ rz := fun h => hyz (Subtype.ext (by rw [hy_eq, hz_eq, h]))
    have hord : ∀ u ∈ e7Roots27L, ∀ v ∈ e7Roots27L, u ≠ v → ltListZ u v = true ∨ ltListZ v u = true := by
      intro u hu v hv huv
      have h := List.all_eq_true.mp (List.all_eq_true.mp ltListZ_trans_total.1 u hu) v hv
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with (h1 | h2) | h3
      · exact (huv h1).elim
      · exact Or.inl h2
      · exact Or.inr h3
    -- Find the sorted permutation (a, b, c) of {rx, ry, rz}
    have hsorted_triple : ∃ a b c : List ℤ,
        ∃ (ha : a ∈ e7Roots27L) (hb : b ∈ e7Roots27L) (hc : c ∈ e7Roots27L),
        ltListZ a b = true ∧ ltListZ b c = true ∧
        ({x, y, z} : Finset ↥typeE7.posRoots) =
          {⟨ofList 7 a, mem_posRootsE7_of_e7Roots27L ha⟩,
           ⟨ofList 7 b, mem_posRootsE7_of_e7Roots27L hb⟩,
           ⟨ofList 7 c, mem_posRootsE7_of_e7Roots27L hc⟩} ∧
        ofList 7 a + ofList 7 b + ofList 7 c = ofList 7 twoOmega7L := by
      have hsum3 : ofList 7 rx + ofList 7 ry + ofList 7 rz = ofList 7 twoOmega7L := by
        rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
          Finset.sum_singleton, hx_eq, hy_eq, hz_eq] at hsum
        rw [← hsum]; abel
      have hset3 : ∀ {α : Type} [DecidableEq α] (p q r p' q' r' : α),
          (p = p' ∨ p = q' ∨ p = r') → (q = p' ∨ q = q' ∨ q = r') → (r = p' ∨ r = q' ∨ r = r') →
          (p' = p ∨ p' = q ∨ p' = r) → (q' = p ∨ q' = q ∨ q' = r) → (r' = p ∨ r' = q ∨ r' = r) →
          ({p, q, r} : Finset α) = {p', q', r'} := by
        intro α _ p q r p' q' r' h1 h2 h3 h4 h5 h6
        ext u
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> assumption
        · rintro (rfl | rfl | rfl) <;> assumption
      have hmk : ∀ (u v w : List ℤ) (hu : u ∈ e7Roots27L) (hv : v ∈ e7Roots27L) (hw : w ∈ e7Roots27L),
          ltListZ u v = true → ltListZ v w = true →
          ({⟨ofList 7 u, mem_posRootsE7_of_e7Roots27L hu⟩,
            ⟨ofList 7 v, mem_posRootsE7_of_e7Roots27L hv⟩,
            ⟨ofList 7 w, mem_posRootsE7_of_e7Roots27L hw⟩} : Finset ↥typeE7.posRoots) = {x, y, z} →
          ofList 7 u + ofList 7 v + ofList 7 w = ofList 7 twoOmega7L →
          ∃ a b c : List ℤ,
            ∃ (ha : a ∈ e7Roots27L) (hb : b ∈ e7Roots27L) (hc : c ∈ e7Roots27L),
            ltListZ a b = true ∧ ltListZ b c = true ∧
            ({x, y, z} : Finset ↥typeE7.posRoots) =
              {⟨ofList 7 a, mem_posRootsE7_of_e7Roots27L ha⟩,
               ⟨ofList 7 b, mem_posRootsE7_of_e7Roots27L hb⟩,
               ⟨ofList 7 c, mem_posRootsE7_of_e7Roots27L hc⟩} ∧
            ofList 7 a + ofList 7 b + ofList 7 c = ofList 7 twoOmega7L :=
        fun u v w hu hv hw huv hvw heq hs => ⟨u, v, w, hu, hv, hw, huv, hvw, heq.symm, hs⟩
      have hx' : x = ⟨ofList 7 rx, mem_posRootsE7_of_e7Roots27L hrx⟩ := Subtype.ext hx_eq
      have hy' : y = ⟨ofList 7 ry, mem_posRootsE7_of_e7Roots27L hry⟩ := Subtype.ext hy_eq
      have hz' : z = ⟨ofList 7 rz, mem_posRootsE7_of_e7Roots27L hrz⟩ := Subtype.ext hz_eq
      rcases hord rx hrx ry hry hne_xy with h1 | h1 <;>
      rcases hord ry hry rz hrz hne_yz with h2 | h2 <;>
      rcases hord rx hrx rz hrz hne_xz with h3 | h3
      · exact hmk rx ry rz hrx hry hrz h1 h2 (by rw [hx', hy', hz']) hsum3
      · exact absurd (ltListZ_trans hrx hry hrz h1 h2) (by rw [ltListZ_asym hrz hrx h3]; decide)
      · exact hmk rx rz ry hrx hrz hry h3 h2 (by rw [hx', hy', hz']; exact hset3 _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (by rw [← hsum3]; abel)
      · exact hmk rz rx ry hrz hrx hry h3 h1 (by rw [hx', hy', hz']; exact hset3 _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (by rw [← hsum3]; abel)
      · exact hmk ry rx rz hry hrx hrz h1 h3 (by rw [hx', hy', hz']; exact hset3 _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (by rw [← hsum3]; abel)
      · exact hmk ry rz rx hry hrz hrx h2 h3 (by rw [hx', hy', hz']; exact hset3 _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (by rw [← hsum3]; abel)
      · exact absurd (ltListZ_trans hrz hry hrx h2 h1) (by rw [ltListZ_asym hrx hrz h3]; decide)
      · exact hmk rz ry rx hrz hry hrx h2 h1 (by rw [hx', hy', hz']; exact hset3 _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (by rw [← hsum3]; abel)
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hEqS, hsum_abc⟩ := hsorted_triple
    have hc_eq : c = subL (subL twoOmega7L a) b := by
      have hlen_sub1 : (subL twoOmega7L a).length = 7 := by
        unfold subL; rw [List.length_zipWith, len_of_e7Roots27L ha]; rfl
      have hlen_sub2 : (subL (subL twoOmega7L a) b).length = 7 := by
        change (List.zipWith (· - ·) (subL twoOmega7L a) b).length = 7
        rw [List.length_zipWith, hlen_sub1, len_of_e7Roots27L hb]; rfl
      apply ofList_inj' (len_of_e7Roots27L hc) hlen_sub2
      rw [ofList_subL hlen_sub1 (len_of_e7Roots27L hb),
        ofList_subL (show twoOmega7L.length = 7 from rfl) (len_of_e7Roots27L ha), ← hsum_abc]
      abel
    have hlk_c : treeE7.lookup c = some c := by
      have h := List.all_eq_true.mp e7Roots27L_check_mem_tree c hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
    have hmem_gen : (a, b, c) ∈ genE7Triples45 := by
      have h := List.all_eq_true.mp (List.all_eq_true.mp genE7Triples45_complete_check a ha) b hb
      rw [ite_eq_left hab] at h
      rw [← hc_eq] at h
      simp only [hbc, hlk_c, c6_of_e7Roots27L hc, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        List.contains_iff_mem] at h
      exact h
    refine ⟨(a, b, c), hmem_gen, ?_⟩
    unfold tripleToFinset
    rw [dite_eq_left ⟨mem_posRootsE7_of_e7Roots27L ha, mem_posRootsE7_of_e7Roots27L hb,
      mem_posRootsE7_of_e7Roots27L hc⟩, hEqS]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ha, hb, hc, hab, hbc, hsumL⟩ := genE7Triples45_props ht
    have hac := ltListZ_trans ha hb hc hab hbc
    have hp : ofList 7 t.1 ∈ typeE7.posRoots ∧ ofList 7 t.2.1 ∈ typeE7.posRoots ∧
        ofList 7 t.2.2 ∈ typeE7.posRoots :=
      ⟨mem_posRootsE7_of_e7Roots27L ha, mem_posRootsE7_of_e7Roots27L hb, mem_posRootsE7_of_e7Roots27L hc⟩
    unfold tripleToFinset
    rw [dite_eq_left hp]
    have hne12 : (⟨ofList 7 t.1, hp.1⟩ : ↥typeE7.posRoots) ≠ ⟨ofList 7 t.2.1, hp.2.1⟩ :=
      fun h => ltListZ_ne ha hb hab (ofList_inj' (len_of_e7Roots27L ha) (len_of_e7Roots27L hb) (congrArg Subtype.val h))
    have hne13 : (⟨ofList 7 t.1, hp.1⟩ : ↥typeE7.posRoots) ≠ ⟨ofList 7 t.2.2, hp.2.2⟩ :=
      fun h => ltListZ_ne ha hc hac (ofList_inj' (len_of_e7Roots27L ha) (len_of_e7Roots27L hc) (congrArg Subtype.val h))
    have hne23 : (⟨ofList 7 t.2.1, hp.2.1⟩ : ↥typeE7.posRoots) ≠ ⟨ofList 7 t.2.2, hp.2.2⟩ :=
      fun h => ltListZ_ne hb hc hbc (ofList_inj' (len_of_e7Roots27L hb) (len_of_e7Roots27L hc) (congrArg Subtype.val h))
    rw [minPartSet, partSet, Finset.mem_filter, typeE7_cascadeSupport_eq.2.1, typeE7_cascadeSupport_eq.2.2]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    · rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
        Finset.sum_singleton]
      rw [← add_assoc, ← ofList_addL (len_of_e7Roots27L ha) (len_of_e7Roots27L hb),
        ← ofList_addL (by simp [addL, len_of_e7Roots27L ha, len_of_e7Roots27L hb]) (len_of_e7Roots27L hc),
        hsumL]

private theorem e7_root_deg_5_filt (β : ↥typeE7.posRoots) {r : List ℤ}
    (hr27 : r ∈ e7Roots27L) (hr_eq : ofList 7 r = β.val) :
    (minPartSet typeE7 (unitVec 6)).filter (fun S => β ∈ S) =
      ((genE7Triples45.filter (fun t => t.1 == r || t.2.1 == r || t.2.2 == r)).map tripleToFinset).toFinset := by
  ext S
  simp only [e7_minPartSet_eq_gen, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro hLHS
    have hβS := hLHS.2
    refine Exists.elim hLHS.1 fun t htS => ?_
    have ht := htS.1
    rw [← htS.2] at hβS
    have htp := genE7Triples45_props ht
    have ha := htp.1; have hb := htp.2.1; have hc := htp.2.2.1
    have hp : ofList 7 t.1 ∈ typeE7.posRoots ∧ ofList 7 t.2.1 ∈ typeE7.posRoots ∧
        ofList 7 t.2.2 ∈ typeE7.posRoots :=
      ⟨mem_posRootsE7_of_e7Roots27L ha, mem_posRootsE7_of_e7Roots27L hb, mem_posRootsE7_of_e7Roots27L hc⟩
    unfold tripleToFinset at hβS
    rw [dite_eq_left hp] at hβS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hβS
    have hdisj : (t.1 = r ∨ t.2.1 = r) ∨ t.2.2 = r :=
      hβS.elim
        (fun h => Or.inl (Or.inl (ofList_inj' (len_of_e7Roots27L ha) (len_of_e7Roots27L hr27)
          ((congrArg Subtype.val h).symm.trans hr_eq.symm))))
        (fun h23 => h23.elim
          (fun h => Or.inl (Or.inr (ofList_inj' (len_of_e7Roots27L hb) (len_of_e7Roots27L hr27)
            ((congrArg Subtype.val h).symm.trans hr_eq.symm))))
          (fun h => Or.inr (ofList_inj' (len_of_e7Roots27L hc) (len_of_e7Roots27L hr27)
            ((congrArg Subtype.val h).symm.trans hr_eq.symm))))
    exact ⟨t, ⟨ht, hdisj⟩, htS.2⟩
  · intro hRHS
    refine Exists.elim hRHS fun t htS => ?_
    have ht := htS.1.1
    have hdisj := htS.1.2
    have htp := genE7Triples45_props ht
    have ha := htp.1; have hb := htp.2.1; have hc := htp.2.2.1
    have hp : ofList 7 t.1 ∈ typeE7.posRoots ∧ ofList 7 t.2.1 ∈ typeE7.posRoots ∧
        ofList 7 t.2.2 ∈ typeE7.posRoots :=
      ⟨mem_posRootsE7_of_e7Roots27L ha, mem_posRootsE7_of_e7Roots27L hb, mem_posRootsE7_of_e7Roots27L hc⟩
    refine ⟨⟨t, ht, htS.2⟩, ?_⟩
    rw [← htS.2]
    unfold tripleToFinset; rw [dite_eq_left hp]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hdisj.elim
      (fun h12 => h12.elim
        (fun h => Or.inl (Subtype.ext (hr_eq.symm.trans (congrArg (ofList 7) h.symm))))
        (fun h => Or.inr (Or.inl (Subtype.ext (hr_eq.symm.trans (congrArg (ofList 7) h.symm))))))
      (fun h => Or.inr (Or.inr (Subtype.ext (hr_eq.symm.trans (congrArg (ofList 7) h.symm)))))

private theorem e7_root_deg_5 (β : ↥typeE7.posRoots) (hβ6 : β.val 6 = 1) :
    ((minPartSet typeE7 (unitVec 6)).filter (fun S => β ∈ S)).card = 5 := by
  have hβL : β.val ∈ (treeE7.toRoots.map (ofList 7)).toFinset := β.property
  rw [treeE7_roots_eq_rootsE7L, List.mem_toFinset, List.mem_map] at hβL
  obtain ⟨r, hr, hr_eq⟩ := hβL
  have hr27 : r ∈ e7Roots27L := List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr ((congrFun hr_eq 6).trans hβ6)⟩
  rw [e7_root_deg_5_filt β hr27 hr_eq, List.toFinset_card_of_nodup
    (List.Nodup.map_on (fun a ha b hb h =>
        tripleToFinset_injOn a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 h)
      (genE7Triples45_nodup.filter _)),
    List.length_map]
  exact beq_iff_eq.mp (List.all_eq_true.mp genE7Triples45_deg5_check r hr27)

/-- **Exact 45-Term `E₇` Partition Theorem (`ex:spin`, `degrees.tex` L433–442):**
`minPartSet typeE7 (unitVec 6)` equals the 45 explicit triples of `genE7Triples45`, has
exact cardinality `45`, is supported on the `27` positive roots with `c₇ = 1`, and every
one of the `27` roots belongs to **exactly `5`** triples (`27 * 5 = 3 * 45`). -/
theorem e7_minPartSet_card_45 :
    minPartSet typeE7 (unitVec 6) = (genE7Triples45.map tripleToFinset).toFinset ∧
    (minPartSet typeE7 (unitVec 6)).card = 45 ∧
    (∀ S ∈ minPartSet typeE7 (unitVec 6), ∀ β ∈ S, β.val 6 = 1) ∧
    (∀ β : ↥typeE7.posRoots, β.val 6 = 1 →
      ((minPartSet typeE7 (unitVec 6)).filter (fun S => β ∈ S)).card = 5) := by
  have hset_eq := e7_minPartSet_eq_gen
  have hnd_map : (genE7Triples45.map tripleToFinset).Nodup :=
    List.Nodup.map_on tripleToFinset_injOn genE7Triples45_nodup
  have hcard45 : (minPartSet typeE7 (unitVec 6)).card = 45 := by
    rw [hset_eq, List.toFinset_card_of_nodup hnd_map, List.length_map, genE7Triples45_len]
  refine ⟨hset_eq, hcard45, ?_, e7_root_deg_5⟩
  intro S hS β hβ
  have hp := (simplyLaced_part_props typeE7_isSimplyLaced typeE7_omega7_isSelfDualMinuscule hS).2.2.1 β hβ
  rwa [wtPair_unitVec_left7] at hp

/-- **Perpendicular `D₆` 5-Pair Decomposition (`degrees.tex` L436–442):**
Fixing the highest root `θ_{E₇} = [2,2,3,4,3,2,1]`:
1. Exactly `30` positive roots of `E₇` are orthogonal to `θ_{E₇}` (the `D₆` subsystem on nodes `2..7`).
2. `2ω₇ - θ_{E₇} = [0,1,1,2,2,2,2]` is orthogonal to `θ_{E₇}` and pairs to `2` at node `7` and `0` at nodes `2..6`.
3. There are **exactly `5`** unordered pairs `{α, β}` of positive roots perpendicular to `θ_{E₇}`
   summing to `2ω₇ - θ_{E₇}` (confirming `27 * 5 / 3 = 45`). -/
theorem e7_perp_D6_five_pairs :
    let θ : Fin 7 → ℤ := ofList 7 [2, 2, 3, 4, 3, 2, 1]
    let rem : Fin 7 → ℤ := twoLamVec typeE7 (unitVec 6) - θ
    let perpD6 : Finset ↥typeE7.posRoots :=
      Finset.univ.filter (fun β => typeE7.B β.val θ = 0)
    perpD6.card = 30 ∧
    typeE7.B rem θ = 0 ∧
    (∀ j : Fin 7, j ≠ 0 → cartanPair typeE7.C rem (unitVec j) = if j = 6 then 2 else 0) ∧
    ((Finset.powersetCard 2 perpD6).filter (fun p => (∑ β ∈ p, β.val) = rem)).card = 5 := by
  dsimp only
  let θL : List ℤ := [2, 2, 3, 4, 3, 2, 1]
  let θ : Fin 7 → ℤ := ofList 7 θL
  have hθ_mem : θ ∈ typeE7.posRoots := by
    change θ ∈ (treeE7.toRoots.map (ofList 7)).toFinset
    rw [treeE7_roots_eq_rootsE7L, List.mem_toFinset, List.mem_map]
    exact ⟨θL, by decide, rfl⟩
  let θS : ↥typeE7.posRoots := ⟨θ, hθ_mem⟩
  -- 1. Count the 30 perpendicular roots
  let perpL : List (List ℤ) := rootsE7L.filter (fun r => pairL cartanE7L r θL == 0)
  have hperpL_len : perpL.length = 30 := by decide
  have hperpL_nodup : perpL.Nodup := by decide
  have hpairL_eq : ∀ r ∈ rootsE7L,
      typeE7.B (ofList 7 r) θ = pairL cartanE7L r θL := by
    have hlen : ∀ r ∈ rootsE7L, r.length = 7 := by
      have : rootsE7L.all (fun r => r.length == 7) = true := by decide
      intro r hr; exact beq_iff_eq.mp (List.all_eq_true.mp this r hr)
    have hrows7 : ∀ row ∈ cartanE7L, row.length = 7 := by
      have : cartanE7L.all (fun row => row.length == 7) = true := by decide
      intro row hr; exact beq_iff_eq.mp (List.all_eq_true.mp this row hr)
    intro r hr
    rw [typeE7_isSimplyLaced.B_eq_cartanPair]
    exact (pairL_eq_cartanPair (n := 7) rfl hrows7 (hlen r hr) rfl).symm
  have hperp_eq : (Finset.univ.filter (fun β : ↥typeE7.posRoots => typeE7.B β.val θ = 0)) =
      (perpL.attach.map (fun r => (⟨ofList 7 r.val, by
        change ofList 7 r.val ∈ (treeE7.toRoots.map (ofList 7)).toFinset
        rw [treeE7_roots_eq_rootsE7L, List.mem_toFinset, List.mem_map]
        exact ⟨r.val, (List.mem_filter.mp r.property).1, rfl⟩⟩ : ↥typeE7.posRoots))).toFinset := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map,
      List.mem_attach, Subtype.exists]
    constructor
    · intro hB0
      have hβL : β.val ∈ (treeE7.toRoots.map (ofList 7)).toFinset := β.property
      rw [treeE7_roots_eq_rootsE7L, List.mem_toFinset, List.mem_map] at hβL
      obtain ⟨r, hr, hr_eq⟩ := hβL
      rw [← hr_eq, hpairL_eq r hr] at hB0
      exact ⟨r, List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr hB0⟩, Subtype.ext hr_eq⟩
    · rintro ⟨r, hr, rfl⟩
      rw [hpairL_eq r (List.mem_filter.mp hr).1]
      exact beq_iff_eq.mp (List.mem_filter.mp hr).2
  have hcard30 : (Finset.univ.filter (fun β : ↥typeE7.posRoots => typeE7.B β.val θ = 0)).card = 30 := by
    have hlen : ∀ r ∈ rootsE7L, r.length = 7 := by
      have : rootsE7L.all (fun r => r.length == 7) = true := by decide
      intro r hr; exact beq_iff_eq.mp (List.all_eq_true.mp this r hr)
    rw [hperp_eq, List.toFinset_card_of_nodup]
    · rw [List.length_map, List.length_attach, hperpL_len]
    · refine List.Nodup.map_on (fun a _ b _ h => Subtype.ext (ofList_inj'
        (hlen a.val (List.mem_filter.mp a.property).1)
        (hlen b.val (List.mem_filter.mp b.property).1) (congrArg Subtype.val h)))
        (List.nodup_attach.mpr hperpL_nodup)
  have hrem_eq : twoLamVec typeE7 (unitVec 6) - θ = ofList 7 [0, 1, 1, 2, 2, 2, 2] := by
    rw [typeE7_cascadeSupport_eq.2.2]
    funext i; fin_cases i <;> decide
  have hBrem : typeE7.B (twoLamVec typeE7 (unitVec 6) - θ) θ = 0 := by
    rw [hrem_eq]; decide
  have hpair_rem : ∀ j : Fin 7, j ≠ 0 →
      cartanPair typeE7.C (twoLamVec typeE7 (unitVec 6) - θ) (unitVec j) = if j = 6 then 2 else 0 := by
    rw [hrem_eq]; intro j hj; fin_cases j <;> first | exact (hj rfl).elim | decide
  -- 4. Biject {p ⊆ perpD6 | |p| = 2, ∑ p = rem} with {S ∈ minPartSet | θS ∈ S} (card 5!)
  have h5_triples : ((minPartSet typeE7 (unitVec 6)).filter (fun S => θS ∈ S)).card = 5 :=
    e7_minPartSet_card_45.2.2.2 θS (show (ofList 7 [2, 2, 3, 4, 3, 2, 1]) 6 = 1 by decide)
  have hbij : ((Finset.powersetCard 2 (Finset.univ.filter (fun β : ↥typeE7.posRoots => typeE7.B β.val θ = 0))).filter
      (fun p => (∑ β ∈ p, β.val) = twoLamVec typeE7 (unitVec 6) - θ)).card =
      ((minPartSet typeE7 (unitVec 6)).filter (fun S => θS ∈ S)).card := by
    refine Finset.card_bij (fun p _ => insert θS p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hp ⊢
      obtain ⟨⟨hsub, hcard2⟩, hsum_p⟩ := hp
      have hθ_not_p : θS ∉ p := by
        intro hmem
        have hB0 : typeE7.B θ θ = 0 := (Finset.mem_filter.mp (hsub hmem)).2
        have hB2 : typeE7.B θ θ = 2 := typeE7_B_root_eq_two hθ_mem
        omega
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      rw [minPartSet, partSet, Finset.mem_filter, typeE7_cascadeSupport_eq.2.1]
      refine ⟨Finset.mem_univ _, by rw [Finset.card_insert_of_notMem hθ_not_p, hcard2], ?_⟩
      rw [Finset.sum_insert hθ_not_p, hsum_p]; abel
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hnot : ∀ p ∈ (Finset.powersetCard 2 (Finset.univ.filter (fun β : ↥typeE7.posRoots => typeE7.B β.val θ = 0))).filter
          (fun p => (∑ β ∈ p, β.val) = twoLamVec typeE7 (unitVec 6) - θ), θS ∉ p := by
        intro p hp hmem
        have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1
        have hB0 : typeE7.B θ θ = 0 := (Finset.mem_filter.mp (hsub hmem)).2
        have hB2 : typeE7.B θ θ = 2 := typeE7_B_root_eq_two hθ_mem
        omega
      have := congrArg (fun S => S.erase θS) hEq
      rwa [Finset.erase_insert (hnot p₁ hp₁), Finset.erase_insert (hnot p₂ hp₂)] at this
    · intro S hS
      obtain ⟨hSmin, hθS⟩ := Finset.mem_filter.mp hS
      obtain ⟨hScard, hSsum, _, horth⟩ :=
        simplyLaced_part_props typeE7_isSimplyLaced typeE7_omega7_isSelfDualMinuscule hSmin
      rw [typeE7_cascadeSupport_eq.2.1] at hScard
      refine ⟨S.erase θS, ?_, Finset.insert_erase hθS⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun β hβ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          horth β (Finset.mem_of_mem_erase hβ) θS hθS (Finset.mem_erase.mp hβ).1⟩,
        by rw [Finset.card_erase_of_mem hθS, hScard]⟩, ?_⟩
      have hsum_ins := Finset.add_sum_erase S (fun β : ↥typeE7.posRoots => β.val) hθS
      rw [hSsum] at hsum_ins
      exact eq_sub_of_add_eq' hsum_ins
  exact ⟨hcard30, hBrem, hpair_rem, hbij.trans h5_triples⟩

/-! ### The 45-term `E₇` cubic polynomial: cocycle, `U`-invariance, and cascade evaluation -/

/-- The 45-term `E₇` cubic `p_{ω₇}` in `K[e₇]`. -/
def e7Cubic (K : Type) [Field K] : MvPolynomial (ChevIdx typeE7) K :=
  partPoly typeE7 K (minPartSet typeE7 (unitVec 6))

/-- The 45-term `E₇` cubic in `Q_B`. -/
def e7CubicQB (K : Type) [Field K] : MvPolynomial ↥typeE7.posRoots K :=
  partPolyQB typeE7 K (minPartSet typeE7 (unitVec 6))

/-- The 45-term `E₇` cubic on `B₁⁻`. -/
def e7CubicBorel (K : Type) [Field K] : MvPolynomial (BorelIdx typeE7) K :=
  partPolyBorel typeE7 K (minPartSet typeE7 (unitVec 6))

/-- **Full `E₇` 45-Term Cubic Cocycle, `U`-Invariance, and Cascade Evaluation:**
For every characteristic-2 field `K`, `e7Cubic K` is a `dQ`-cocycle on full `e₇` and on `B₁⁻`,
is `U`-invariant under every positive root subgroup `x_α(t)`, and evaluates to `1` on `X`. -/
theorem e7_cubic_cocycle (K : Type) [Field K] [CharP K 2] :
    chevDer typeE7 K (e7Cubic K) = 0 ∧
    borelDer typeE7 K (e7CubicBorel K) = 0 ∧
    (∀ (α : ↥typeE7.posRoots) (t : K),
      posRootAction typeE7 K α t (e7CubicQB K) = e7CubicQB K) ∧
    cascadeEval typeE7 K (e7Cubic K) = 1 :=
  ⟨simplyLaced_partPoly_cocycle typeE7_isSimplyLaced typeE7_omega7_isSelfDualMinuscule,
   simplyLaced_partPoly_borel_cocycle typeE7_isSimplyLaced typeE7_omega7_isSelfDualMinuscule,
   fun α t => simplyLaced_partPoly_U_invariant typeE7_isSimplyLaced typeE7_omega7_isSelfDualMinuscule α t,
   simplyLaced_partPoly_cascadeEval typeE7_isSimplyLaced typeE7_omega7_isSelfDualMinuscule⟩

/-! ### General Weyl-translation invariance on `K[g]` and all 56 `E₇` Weyl translates -/

/-- Polynomial on `K[g]` associated to a finite family of signed-root subsets. -/
def signedPartPoly {n : ℕ} (R : CartanSystem n) (K : Type) [Field K]
    (P : Finset (Finset (SignedRoot R))) : MvPolynomial (ChevIdx R) K :=
  ∑ S ∈ P, ∏ r ∈ S, rootVar R K r

private theorem signedVec_isSignedRoot {n : ℕ} (R : CartanSystem n) (r : SignedRoot R) :
    IsSignedRoot R (signedVec R r) := by
  rcases r with ⟨b, β⟩
  cases b
  · exact Or.inr (by simp [signedVec])
  · exact Or.inl (by simp [signedVec])

open Classical in
/-- Evaluation at a cascade-like element `∑_{r ∈ C} E_r` of `g`. -/
def signedPointEval {n : ℕ} (R : CartanSystem n) (K : Type) [Field K]
    (C : Finset (SignedRoot R)) : MvPolynomial (ChevIdx R) K →ₐ[K] K :=
  aeval fun idx => match idx with
    | Sum.inl _ => 0
    | Sum.inr r => if r ∈ C then 1 else 0

open Classical in
private def toSignedRoot {n : ℕ} (R : CartanSystem n) (x : Fin n → ℤ)
    (hx : IsSignedRoot R x) : SignedRoot R :=
  if hpos : x ∈ R.posRoots then (true, ⟨x, hpos⟩)
  else (false, ⟨-x, hx.resolve_left hpos⟩)

private theorem signedVec_toSignedRoot {n : ℕ} (R : CartanSystem n) (x : Fin n → ℤ)
    (hx : IsSignedRoot R x) : signedVec R (toSignedRoot R x hx) = x := by
  classical
  unfold toSignedRoot
  by_cases hpos : x ∈ R.posRoots
  · rw [dite_eq_left hpos, signedVec_pos]
  · rw [dite_eq_right hpos, signedVec_neg, neg_neg]

/-- Given a linear equivalence `w` of `Fin n → ℤ` preserving `IsSignedRoot R`, induce the
corresponding permutation `signedAct R w : SignedRoot R ≃ SignedRoot R`. -/
def signedAct {n : ℕ} (R : CartanSystem n) (w : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    (hw : ∀ x, IsSignedRoot R x → IsSignedRoot R (w x))
    (hwinv : ∀ x, IsSignedRoot R x → IsSignedRoot R (w.symm x)) :
    SignedRoot R ≃ SignedRoot R where
  toFun r := toSignedRoot R (w (signedVec R r)) (hw _ (signedVec_isSignedRoot R r))
  invFun r := toSignedRoot R (w.symm (signedVec R r)) (hwinv _ (signedVec_isSignedRoot R r))
  left_inv r := signedVec_injective R <| by
    rw [signedVec_toSignedRoot, signedVec_toSignedRoot, w.symm_apply_apply]
  right_inv r := signedVec_injective R <| by
    rw [signedVec_toSignedRoot, signedVec_toSignedRoot, w.apply_symm_apply]

theorem signedVec_signedAct {n : ℕ} (R : CartanSystem n) (w : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    (hw : ∀ x, IsSignedRoot R x → IsSignedRoot R (w x))
    (hwinv : ∀ x, IsSignedRoot R x → IsSignedRoot R (w.symm x)) (r : SignedRoot R) :
    signedVec R (signedAct R w hw hwinv r) = w (signedVec R r) :=
  signedVec_toSignedRoot R (w (signedVec R r)) (hw _ (signedVec_isSignedRoot R r))

/-- **Weyl-Translation Cocycle Theorem on Simply Laced `g`:**
If `P` is a family of signed-root subsets each having even Cartan pairings with all `α_i^∨`,
and `signedPartPoly R K P` is a `chevDer`-cocycle, then translating every subset by ANY
root-preserving linear automorphism `w` produces a `chevDer`-cocycle on full `g`! -/
theorem weylTranslate_cocycle {n : ℕ} {R : CartanSystem n} {K : Type} [Field K] [CharP K 2]
    (w : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    (hw : ∀ x, IsSignedRoot R x → IsSignedRoot R (w x))
    (hwinv : ∀ x, IsSignedRoot R x → IsSignedRoot R (w.symm x))
    (P : Finset (Finset (SignedRoot R)))
    (hevenP : ∀ S ∈ P, ∀ i : Fin n, Even (cartanPair R.C (∑ r ∈ S, signedVec R r) (unitVec i)))
    (hevenW : ∀ S ∈ P, ∀ i : Fin n, Even (cartanPair R.C (w (∑ r ∈ S, signedVec R r)) (unitVec i)))
    (hcoc : chevDer R K (signedPartPoly R K P) = 0) :
    chevDer R K (signedPartPoly R K (P.image (Finset.image (signedAct R w hw hwinv)))) = 0 := by
  classical
  let σ := signedAct R w hw hwinv
  -- For any family Q with even total Cartan pairings, chevDer (signedPartPoly Q) equals purely the bracket part
  have hbracket : ∀ (Q : Finset (Finset (SignedRoot R))),
      (∀ S ∈ Q, ∀ i : Fin n, Even (cartanPair R.C (∑ r ∈ S, signedVec R r) (unitVec i))) →
      chevDer R K (signedPartPoly R K Q) =
        ∑ S ∈ Q, ∑ r ∈ S, (∏ u ∈ S.erase r, rootVar R K u) *
          ∑ p ∈ signedSplits R r, ∏ v ∈ p, rootVar R K v := by
    intro Q hevQ
    unfold signedPartPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [chevDer_prod]
    have hexp : ∀ r ∈ S,
        (∏ u ∈ S.erase r, rootVar R K u) * chevDer R K (rootVar R K r) =
        (∑ i : Fin n, ((cartanPair R.C (signedVec R r) (unitVec i) : ℤ) : K) •
          (toralVar R K i * ∏ u ∈ S, rootVar R K u)) +
        (∏ u ∈ S.erase r, rootVar R K u) * ∑ p ∈ signedSplits R r, ∏ v ∈ p, rootVar R K v := by
      intro r hr
      change _ * chevDer R K (X (Sum.inr r)) = _
      rw [chevDer_X]; unfold chevDerGen; dsimp only; rw [mul_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm]
      congr 1
      have hp : (∏ u ∈ S.erase r, rootVar R K u) * rootVar R K r = ∏ u ∈ S, rootVar R K u := by
        rw [mul_comm, Finset.mul_prod_erase _ _ hr]
      rw [← hp]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
    have ht0 : (∑ r ∈ S, ∑ i : Fin n, ((cartanPair R.C (signedVec R r) (unitVec i) : ℤ) : K) •
        (toralVar R K i * ∏ u ∈ S, rootVar R K u)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_smul]
      have hc0 : (∑ r ∈ S, ((cartanPair R.C (signedVec R r) (unitVec i) : ℤ) : K)) = 0 := by
        rw [← Int.cast_sum]
        have hlin : ∑ r ∈ S, cartanPair R.C (signedVec R r) (unitVec i) =
            cartanPair R.C (∑ r ∈ S, signedVec R r) (unitVec i) :=
          (cartanPair_sum_left R.C S (signedVec R) (unitVec i)).symm
        rw [hlin]
        obtain ⟨k, hk⟩ := hevQ S hS i
        rw [hk, ← two_mul, Int.cast_mul, Int.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
      rw [hc0, zero_smul]
    rw [ht0, zero_add]
  -- Algebra hom ϕ sending rootVar r ↦ rootVar (σ r) and toralVar i ↦ 0
  let ϕ : MvPolynomial (ChevIdx R) K →ₐ[K] MvPolynomial (ChevIdx R) K :=
    aeval fun idx => match idx with
      | Sum.inl _ => 0
      | Sum.inr r => rootVar R K (σ r)
  have hϕ_root : ∀ r, ϕ (rootVar R K r) = rootVar R K (σ r) := fun r => by simp [ϕ, rootVar]
  -- σ maps signedSplits R r bijectively onto signedSplits R (σ r)
  have hsplits : ∀ r : SignedRoot R,
      signedSplits R (σ r) = (signedSplits R r).image (Finset.image σ) := by
    intro r
    ext q
    simp only [signedSplits, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hq2, hqsum, hqdiff⟩
      refine ⟨q.image σ.symm, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ σ.symm.injective, hq2]
      · apply w.injective
        rw [map_sum, Finset.sum_image (fun _ _ _ _ h => σ.symm.injective h)]
        have hterm : ∀ u ∈ q, w (signedVec R (σ.symm u)) = signedVec R u := fun u _ => by
          have := signedVec_signedAct R w hw hwinv (σ.symm u)
          rw [Equiv.apply_symm_apply] at this; exact this.symm
        rw [Finset.sum_congr rfl hterm, hqsum, signedVec_signedAct]
      · intro x hx y hy hxy hsr
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
        have hxy' : x' ≠ y' := fun h => hxy (h ▸ rfl)
        have hsr' := hw _ hsr
        rw [map_sub] at hsr'
        have hxvec : w (signedVec R (σ.symm x')) = signedVec R x' := by
          have := signedVec_signedAct R w hw hwinv (σ.symm x'); rw [Equiv.apply_symm_apply] at this; exact this.symm
        have hyvec : w (signedVec R (σ.symm y')) = signedVec R y' := by
          have := signedVec_signedAct R w hw hwinv (σ.symm y'); rw [Equiv.apply_symm_apply] at this; exact this.symm
        rw [hxvec, hyvec] at hsr'
        exact hqdiff x' hx' y' hy' hxy' hsr'
      · ext u; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa using hv
        · intro hu; exact ⟨σ.symm u, ⟨u, hu, rfl⟩, σ.apply_symm_apply u⟩
    · rintro ⟨p, ⟨hp2, hpsum, hpdiff⟩, rfl⟩
      refine ⟨by rw [Finset.card_image_of_injective _ σ.injective, hp2], ?_, ?_⟩
      · rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
        dsimp only [σ]
        simp_rw [signedVec_signedAct]
        rw [← map_sum, hpsum]
      · intro x hx y hy hxy hsr
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
        have hxy' : x' ≠ y' := fun h => hxy (h ▸ rfl)
        have hsr' := hwinv _ hsr
        dsimp only [σ] at hsr'
        rw [signedVec_signedAct, signedVec_signedAct, ← map_sub, w.symm_apply_apply] at hsr'
        exact hpdiff x' hx' y' hy' hxy' hsr'
  have hevQ : ∀ S' ∈ P.image (Finset.image σ), ∀ i : Fin n,
      Even (cartanPair R.C (∑ r ∈ S', signedVec R r) (unitVec i)) := by
    intro S' hS' i
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
    rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
    dsimp only [σ]
    simp_rw [signedVec_signedAct]
    rw [← map_sum]
    exact hevenW S hS i
  rw [hbracket _ hevQ]
  have hbrP := hbracket P hevenP
  rw [hcoc] at hbrP
  have hϕ0 : ϕ (∑ S ∈ P, ∑ r ∈ S, (∏ u ∈ S.erase r, rootVar R K u) *
      ∑ p ∈ signedSplits R r, ∏ v ∈ p, rootVar R K v) = 0 := by
    rw [← hbrP, map_zero]
  rw [← hϕ0]
  have hinj_img : Set.InjOn (Finset.image σ) (P : Set (Finset (SignedRoot R))) := fun S₁ _ S₂ _ h =>
    Finset.image_injective σ.injective h
  rw [Finset.sum_image hinj_img, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h), map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_prod, map_sum]
  congr 1
  · have herase : (S.image σ).erase (σ r) = (S.erase r).image σ :=
      (Finset.image_erase σ.injective _ _).symm
    rw [herase, Finset.prod_image (fun _ _ _ _ h => σ.injective h)]
    exact Finset.prod_congr rfl fun u _ => (hϕ_root u).symm
  · rw [hsplits r, Finset.sum_image (fun _ _ _ _ h => Finset.image_injective σ.injective h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_prod, Finset.prod_image (fun _ _ _ _ h => σ.injective h)]
    exact Finset.prod_congr rfl fun v _ => (hϕ_root v).symm

/-- Linear equivalence on `Fin n → ℤ` induced by a simple reflection `simpleRefl R.C i`. -/
def simpleReflEquiv {n : ℕ} (R : CartanSystem n) (i : Fin n) :
    (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
  have hinvol : ∀ x : Fin n → ℤ, simpleRefl R.C i (simpleRefl R.C i x) = x := fun x => by
    unfold simpleRefl
    rw [cartanPair_sub_left, cartanPair_smul_left, cartanPair_unitVec_unitVec, R.diag i]
    funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  LinearEquiv.ofLinearMap
    { toFun := simpleRefl R.C i
      map_add' := fun x y => by
        funext j; unfold simpleRefl
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [cartanPair_add_left]; ring
      map_smul' := fun c x => by
        funext j; unfold simpleRefl
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
        rw [cartanPair_smul_left]; ring }
    { toFun := simpleRefl R.C i
      map_add' := fun x y => by
        funext j; unfold simpleRefl
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [cartanPair_add_left]; ring
      map_smul' := fun c x => by
        funext j; unfold simpleRefl
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
        rw [cartanPair_smul_left]; ring }
    (LinearMap.ext hinvol)
    (LinearMap.ext hinvol)

theorem simpleReflEquiv_preserves_signedRoot {n : ℕ} (R : CartanSystem n) (i : Fin n)
    (x : Fin n → ℤ) (hx : IsSignedRoot R x) :
    IsSignedRoot R (simpleReflEquiv R i x) := by
  change IsSignedRoot R (simpleRefl R.C i x)
  have hpos : ∀ y ∈ R.posRoots, IsSignedRoot R (simpleRefl R.C i y) := fun y hy => by
    by_cases hEq : y = unitVec i
    · subst hEq; right
      have : simpleRefl R.C i (unitVec i) = -unitVec i := by
        funext j; unfold simpleRefl
        rw [cartanPair_unitVec_unitVec, R.diag i]
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [this, neg_neg]; exact R.simple_mem i
    · exact Or.inl (R.simple_refl_closed i y hy hEq)
  rcases hx with hx | hx
  · exact hpos x hx
  · have hneg : simpleRefl R.C i x = -simpleRefl R.C i (-x) := by
      have := (simpleReflEquiv R i).map_neg (-x); rw [neg_neg] at this; exact this
    rw [hneg, isSignedRoot_neg_iff]
    exact hpos (-x) hx

/-- Weyl group element corresponding to a word `L : List (Fin n)` of simple reflections
(applying reflections left-to-right: `w₀ = id`, `w(i :: rest) = s_i ∘ w(rest)`). -/
def weylWordEquiv {n : ℕ} (R : CartanSystem n) : List (Fin n) → (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)
  | [] => LinearEquiv.refl ℤ (Fin n → ℤ)
  | i :: rest => (weylWordEquiv R rest).trans (simpleReflEquiv R i)

theorem weylWordEquiv_preserves_signedRoot {n : ℕ} (R : CartanSystem n) (L : List (Fin n))
    (x : Fin n → ℤ) (hx : IsSignedRoot R x) :
    IsSignedRoot R (weylWordEquiv R L x) := by
  induction L with
  | nil => exact hx
  | cons i rest ih => exact simpleReflEquiv_preserves_signedRoot R i _ ih

theorem weylWordEquiv_symm_preserves_signedRoot {n : ℕ} (R : CartanSystem n) (L : List (Fin n))
    (x : Fin n → ℤ) (hx : IsSignedRoot R x) :
    IsSignedRoot R ((weylWordEquiv R L).symm x) := by
  induction L generalizing x with
  | nil => exact hx
  | cons i rest ih =>
    change IsSignedRoot R ((weylWordEquiv R rest).symm (simpleReflEquiv R i x))
    exact ih _ (simpleReflEquiv_preserves_signedRoot R i x hx)

theorem weylWordEquiv_preserves_B {n : ℕ} (R : CartanSystem n) (L : List (Fin n))
    (x y : Fin n → ℤ) :
    R.B (weylWordEquiv R L x) (weylWordEquiv R L y) = R.B x y := by
  induction L with
  | nil => rfl
  | cons i rest ih =>
    change R.B (simpleRefl R.C i (weylWordEquiv R rest x))
        (simpleRefl R.C i (weylWordEquiv R rest y)) = _
    rw [R.B_simpleRefl_inv, ih]

/-- `simpleRefl R.C i` on root vectors corresponds to `wtRefl R.C i`
on fundamental-weight pairings `j ↦ cartanPair R.C x (unitVec j)`. -/
theorem cartanPair_simpleRefl_wtRefl {n : ℕ} {R : CartanSystem n}
    (i j : Fin n) (x : Fin n → ℤ) :
    cartanPair R.C (simpleRefl R.C i x) (unitVec j) =
      wtRefl R.C i (fun k => cartanPair R.C x (unitVec k)) j := by
  unfold simpleRefl wtRefl
  rw [cartanPair_sub_left, cartanPair_smul_left, cartanPair_unitVec_unitVec]

open Classical in
/-- Signed-root triples of `typeE7` summing to a target vector `v : Fin 7 → ℤ`. -/
def signedTriplesE7 (v : Fin 7 → ℤ) : Finset (Finset (SignedRoot typeE7)) :=
  (Finset.powersetCard 3 (Finset.univ : Finset (SignedRoot typeE7))).filter fun T =>
    (∑ r ∈ T, signedVec typeE7 r) = v

/-- At `v = twoLamVec typeE7 (unitVec 6)`, EVERY signed-root triple summing to `2ω₇` consists
solely of positive roots and equals `minPartSet typeE7 (unitVec 6)` (card `45`). -/
theorem e7_signedTriples_base :
    signedTriplesE7 (twoLamVec typeE7 (unitVec 6)) =
      (minPartSet typeE7 (unitVec 6)).image (Finset.image (fun β => (true, β))) ∧
    (signedTriplesE7 (twoLamVec typeE7 (unitVec 6))).card = 45 := by
  classical
  have hEq : signedTriplesE7 (twoLamVec typeE7 (unitVec 6)) =
      (minPartSet typeE7 (unitVec 6)).image (Finset.image (fun β => (true, β))) := by
    ext T
    simp only [signedTriplesE7, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_image]
    constructor
    · rintro ⟨hT3, hTsum⟩
      -- Every r ∈ T has wtPair (unitVec 6) (signedVec r) ∈ {-1, 0, 1}, and sum is 3!
      have hwt_sum : ∑ r ∈ T, wtPair (unitVec 6) (signedVec typeE7 r) = 3 := by
        rw [← wtPair_sum, hTsum, typeE7_cascadeSupport_eq.2.2, wtPair_unitVec_left7]; decide
      have hle1 : ∀ r ∈ T, wtPair (unitVec 6) (signedVec typeE7 r) ≤ 1 := by
        intro ⟨b, β⟩ _
        have hm := typeE7_omega7_isSelfDualMinuscule.minuscule β.val β.property
        rw [typeE7_isSimplyLaced.coroot_eq _ β.property] at hm
        cases b
        · simp only [signedVec_neg, wtPair_unitVec_left7, Pi.neg_apply]
          rw [wtPair_unitVec_left7] at hm; omega
        · simp only [signedVec_pos]; rcases hm with h | h <;> omega
      have hall1 : ∀ r ∈ T, wtPair (unitVec 6) (signedVec typeE7 r) = 1 := by
        intro r hr
        have hrest : ∑ u ∈ T.erase r, wtPair (unitVec 6) (signedVec typeE7 u) ≤ (T.erase r).card := by
          calc ∑ u ∈ T.erase r, wtPair (unitVec 6) (signedVec typeE7 u)
              ≤ ∑ _u ∈ T.erase r, (1 : ℤ) := Finset.sum_le_sum fun u hu => hle1 u (Finset.mem_of_mem_erase hu)
            _ = (T.erase r).card := by simp
        have hadd := Finset.add_sum_erase T (fun u => wtPair (unitVec 6) (signedVec typeE7 u)) hr
        rw [hwt_sum] at hadd
        have hcard2 : (T.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr, hT3]
        have h1 := hle1 r hr
        omega
      have hall_pos : ∀ r ∈ T, r.1 = true := by
        rintro ⟨b, β⟩ hr
        have h1 := hall1 (b, β) hr
        cases b
        · exfalso
          have hm := typeE7_omega7_isSelfDualMinuscule.minuscule β.val β.property
          rw [typeE7_isSimplyLaced.coroot_eq _ β.property, wtPair_unitVec_left7] at hm
          simp only [signedVec_neg, wtPair_unitVec_left7, Pi.neg_apply] at h1
          omega
        · rfl
      let S : Finset ↥typeE7.posRoots := T.image Prod.snd
      have hT_eq : S.image (fun β => (true, β)) = T := by
        ext ⟨b, β⟩
        simp only [S, Finset.mem_image]
        constructor
        · rintro ⟨γ, ⟨⟨b', γ'⟩, hmem, rfl⟩, hEq⟩
          have hb : b = true := (Prod.mk.inj hEq).1.symm
          have hγ : γ' = β := (Prod.mk.inj hEq).2
          have hb' : b' = true := hall_pos _ hmem
          subst hb hb' hγ; exact hmem
        · intro hmem
          have hb : b = true := hall_pos _ hmem
          subst hb
          exact ⟨β, ⟨(true, β), hmem, rfl⟩, rfl⟩
      refine ⟨S, ?_, hT_eq⟩
      rw [minPartSet, partSet, Finset.mem_filter, typeE7_cascadeSupport_eq.2.1]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hinj : Function.Injective (fun β : ↥typeE7.posRoots => ((true, β) : SignedRoot typeE7)) :=
          fun _ _ h => (Prod.mk.inj h).2
        have := congrArg Finset.card hT_eq
        rwa [Finset.card_image_of_injective _ hinj, hT3] at this
      · rw [← hTsum, ← hT_eq, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        rfl
    · rintro ⟨S, hS, rfl⟩
      rw [minPartSet, partSet, Finset.mem_filter, typeE7_cascadeSupport_eq.2.1] at hS
      have hinj : Function.Injective (fun β : ↥typeE7.posRoots => ((true, β) : SignedRoot typeE7)) :=
        fun _ _ h => (Prod.mk.inj h).2
      refine ⟨by rw [Finset.card_image_of_injective _ hinj, hS.2.1], ?_⟩
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      exact hS.2.2
  have hinj : Function.Injective (Finset.image (fun β : ↥typeE7.posRoots => ((true, β) : SignedRoot typeE7))) :=
    Finset.image_injective (fun _ _ h => (Prod.mk.inj h).2)
  refine ⟨hEq, ?_⟩
  rw [hEq, Finset.card_image_of_injective _ hinj, e7_minPartSet_card_45.2.1]

/-- Extract the reflection word (from `ω₇` to index `idx`) in `e7Orbit56BFS`. -/
def e7BFSWord : ℕ → ℕ → List (Fin 7)
  | 0, _ => []
  | fuel + 1, idx =>
    if idx == 0 then []
    else
      let entry := e7Orbit56BFS.getD idx ([], 0, 0)
      let g := entry.2.2
      if hg : g < 7 then ⟨g, hg⟩ :: e7BFSWord fuel entry.2.1
      else []

private def e7ApplyWordWtL (L : List (Fin 7)) (w : List ℤ) : List ℤ :=
  match L with
  | [] => w
  | i :: rest => wtReflL cartanE7L i.val (e7ApplyWordWtL rest w)

private theorem e7BFSWord_hits_all :
    (List.range 56).all (fun idx =>
      e7ApplyWordWtL (e7BFSWord 60 idx) [0, 0, 0, 0, 0, 0, 1] == e7Orbit56L.getD idx []) = true := by
  decide

private theorem ofList_e7ApplyWordWtL (L : List (Fin 7)) (x : Fin 7 → ℤ) (wL : List ℤ)
    (hw : ∀ j : Fin 7, cartanPair typeE7.C x (unitVec j) = ofList 7 wL j) :
    ∀ j : Fin 7, cartanPair typeE7.C (weylWordEquiv typeE7 L x) (unitVec j) =
      ofList 7 (e7ApplyWordWtL L wL) j := by
  induction L with
  | nil => exact hw
  | cons i rest ih =>
    intro j
    change cartanPair typeE7.C (simpleRefl typeE7.C i (weylWordEquiv typeE7 rest x)) (unitVec j) = _
    rw [cartanPair_simpleRefl_wtRefl i j]
    simp_rw [ih]
    change ofList 7 (e7ApplyWordWtL rest wL) j -
        ofList 7 (e7ApplyWordWtL rest wL) i * typeE7.C i j =
      ofList 7 (wtReflL cartanE7L i.val (e7ApplyWordWtL rest wL)) j
    unfold wtReflL ofList
    have h1 : ((List.range 7).map fun k =>
        (e7ApplyWordWtL rest wL).getD k 0 -
          (e7ApplyWordWtL rest wL).getD i.val 0 * (cartanE7L.getD i.val []).getD k 0).getD j.val 0 =
        (e7ApplyWordWtL rest wL).getD j.val 0 -
          (e7ApplyWordWtL rest wL).getD i.val 0 * (cartanE7L.getD i.val []).getD j.val 0 := by
      simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [h1]
    rfl

/-- Negation involution on `SignedRoot R` (`(b, β) ↦ (!b, β)`). -/
def negSignedRoot {n : ℕ} (R : CartanSystem n) : SignedRoot R ≃ SignedRoot R where
  toFun r := (!r.1, r.2)
  invFun r := (!r.1, r.2)
  left_inv r := by rcases r with ⟨b, β⟩; cases b <;> rfl
  right_inv r := by rcases r with ⟨b, β⟩; cases b <;> rfl

theorem signedVec_negSignedRoot {n : ℕ} (R : CartanSystem n) (r : SignedRoot R) :
    signedVec R (negSignedRoot R r) = -signedVec R r := by
  rcases r with ⟨b, β⟩; cases b <;> simp [negSignedRoot, signedVec]

/-- Negating every element of `signedTriplesE7 v` gives `signedTriplesE7 (-v)`. -/
theorem signedTriplesE7_neg (v : Fin 7 → ℤ) :
    signedTriplesE7 (-v) = (signedTriplesE7 v).image (Finset.image (negSignedRoot typeE7)) := by
  classical
  ext T
  simp only [signedTriplesE7, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Finset.mem_image]
  constructor
  · rintro ⟨hT3, hTsum⟩
    refine ⟨T.image (negSignedRoot typeE7), ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ (negSignedRoot typeE7).injective, hT3]
    · rw [Finset.sum_image (fun _ _ _ _ h => (negSignedRoot typeE7).injective h)]
      simp_rw [signedVec_negSignedRoot, Finset.sum_neg_distrib, hTsum, neg_neg]
    · ext r; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; simpa [negSignedRoot] using hs
      · intro hr; exact ⟨negSignedRoot typeE7 r, ⟨r, hr, rfl⟩, (negSignedRoot typeE7).left_inv r⟩
  · rintro ⟨S, ⟨hS3, hSsum⟩, rfl⟩
    refine ⟨by rw [Finset.card_image_of_injective _ (negSignedRoot typeE7).injective, hS3], ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h => (negSignedRoot typeE7).injective h)]
    simp_rw [signedVec_negSignedRoot, Finset.sum_neg_distrib, hSsum]

/-- **56 Weyl Translates of the `E₇` Cubic (`degrees.tex` L443–455):**
For EVERY one of the 56 weights `μ = e7Orbit56L.getD idx []` (`idx < 56`) in `W(E₇) · ω₇`,
the unique vector `v_μ` with simple-coroot pairings `2μ` satisfies:
1. `signedTriplesE7 v_μ` has exact cardinality `45` and equals the Weyl translate of the 45-term
   `E₇` cubic (with all triples pairwise orthogonal).
2. The polynomial `signedPartPoly typeE7 K (signedTriplesE7 (-v_μ))` (the Weyl translate of
   `e7Cubic K` on `K[e₇]`, indexed by `c_β = E_{-β}^*`) is a **`chevDer`-cocycle on full `e₇`**
   taking value `1` on the translated cascade element!
3. All 56 vectors `v_μ` are pairwise distinct (`e7Orbit56L.Nodup`). -/
theorem e7_56_weyl_translates (K : Type) [Field K] [CharP K 2] (idx : Fin 56) :
    let w := weylWordEquiv typeE7 (e7BFSWord 60 idx.val)
    let v : Fin 7 → ℤ := w (twoLamVec typeE7 (unitVec 6))
    let σ := signedAct typeE7 w
      (weylWordEquiv_preserves_signedRoot typeE7 _)
      (weylWordEquiv_symm_preserves_signedRoot typeE7 _)
    (∀ j : Fin 7, cartanPair typeE7.C v (unitVec j) = 2 * ofList 7 (e7Orbit56L.getD idx.val []) j) ∧
    signedTriplesE7 v =
      (signedTriplesE7 (twoLamVec typeE7 (unitVec 6))).image (Finset.image σ) ∧
    (signedTriplesE7 v).card = 45 ∧
    (∀ T ∈ signedTriplesE7 v, ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ →
      typeE7.B (signedVec typeE7 r₁) (signedVec typeE7 r₂) = 0) ∧
    chevDer typeE7 K (signedPartPoly typeE7 K (signedTriplesE7 (-v))) = 0 ∧
    signedPointEval typeE7 K
        (((cascadeSupport typeE7 (unitVec 6)).attach.image fun b =>
          σ (false, ⟨b.val, typeE7.cascade_valid.subset (Finset.mem_filter.mp b.property).1⟩)))
        (signedPartPoly typeE7 K (signedTriplesE7 (-v))) = 1 := by
  classical
  dsimp only
  let L := e7BFSWord 60 idx.val
  let w := weylWordEquiv typeE7 L
  let v := w (twoLamVec typeE7 (unitVec 6))
  let hw := weylWordEquiv_preserves_signedRoot typeE7 L
  let hwinv := weylWordEquiv_symm_preserves_signedRoot typeE7 L
  let σ := signedAct typeE7 w hw hwinv
  -- 1. Cartan pairing of v equals 2 * μ
  have hbase_pair : ∀ j : Fin 7,
      cartanPair typeE7.C (twoLamVec typeE7 (unitVec 6)) (unitVec j) =
        2 * ofList 7 [0, 0, 0, 0, 0, 0, 1] j := by
    rw [typeE7_cascadeSupport_eq.2.2]
    intro j; fin_cases j <;> decide
  have hv_pair : ∀ j : Fin 7,
      cartanPair typeE7.C v (unitVec j) = 2 * ofList 7 (e7Orbit56L.getD idx.val []) j := by
    have hhit : e7ApplyWordWtL L [0, 0, 0, 0, 0, 0, 1] = e7Orbit56L.getD idx.val [] :=
      beq_iff_eq.mp (List.all_eq_true.mp e7BFSWord_hits_all idx.val (List.mem_range.mpr idx.isLt))
    have h2 : ∀ j : Fin 7,
        cartanPair typeE7.C (w (twoLamVec typeE7 (unitVec 6))) (unitVec j) =
          ofList 7 (e7ApplyWordWtL L [0, 0, 0, 0, 0, 0, 2]) j :=
      ofList_e7ApplyWordWtL L (twoLamVec typeE7 (unitVec 6)) [0, 0, 0, 0, 0, 0, 2]
        (fun j => by rw [hbase_pair j]; fin_cases j <;> decide)
    have hscale : ∀ (M : List (Fin 7)) (wL : List ℤ) (j : Fin 7),
        ofList 7 (e7ApplyWordWtL M (wL.map (2 * ·))) j = 2 * ofList 7 (e7ApplyWordWtL M wL) j := by
      intro M
      induction M with
      | nil =>
        intro wL j
        simp only [e7ApplyWordWtL, ofList, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases h : wL[j.val]? <;> simp
      | cons i rest ih =>
        intro wL j
        change ofList 7 (wtReflL cartanE7L i.val (e7ApplyWordWtL rest (wL.map (2 * ·)))) j =
          2 * ofList 7 (wtReflL cartanE7L i.val (e7ApplyWordWtL rest wL)) j
        have hstep : ∀ (u : List ℤ) (k : Fin 7),
            ofList 7 (wtReflL cartanE7L i.val u) k =
              ofList 7 u k - ofList 7 u i * (cartanE7L.getD i.val []).getD k.val 0 := by
          intro u k; unfold wtReflL ofList; simp [List.getD_eq_getElem?_getD, k.isLt]
        rw [hstep, hstep, ih wL j, ih wL i]; ring
    intro j
    rw [h2 j, show ([0, 0, 0, 0, 0, 0, 2] : List ℤ) = [0, 0, 0, 0, 0, 0, 1].map (2 * ·) by decide,
      hscale L [0, 0, 0, 0, 0, 0, 1] j, hhit]
  -- 2. signedTriplesE7 v = image of signedTriplesE7 (twoLamVec) under σ
  have htriples_eq : signedTriplesE7 v =
      (signedTriplesE7 (twoLamVec typeE7 (unitVec 6))).image (Finset.image σ) := by
    ext T
    simp only [signedTriplesE7, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_image]
    constructor
    · rintro ⟨hT3, hTsum⟩
      refine ⟨T.image σ.symm, ⟨by rw [Finset.card_image_of_injective _ σ.symm.injective, hT3], ?_⟩, ?_⟩
      · apply w.injective
        rw [map_sum, Finset.sum_image (fun _ _ _ _ h => σ.symm.injective h)]
        have hterm : ∀ u ∈ T, w (signedVec typeE7 (σ.symm u)) = signedVec typeE7 u := fun u _ => by
          have := signedVec_signedAct typeE7 w hw hwinv (σ.symm u)
          rw [Equiv.apply_symm_apply] at this; exact this.symm
        rw [Finset.sum_congr rfl hterm, hTsum]
      · ext u; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨v', hv', rfl⟩, rfl⟩; simpa using hv'
        · intro hu; exact ⟨σ.symm u, ⟨u, hu, rfl⟩, σ.apply_symm_apply u⟩
    · rintro ⟨S, ⟨hS3, hSsum⟩, rfl⟩
      refine ⟨by rw [Finset.card_image_of_injective _ σ.injective, hS3], ?_⟩
      rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
      dsimp only [σ]
      simp_rw [signedVec_signedAct]
      rw [← map_sum, hSsum]
  have hcard45 : (signedTriplesE7 v).card = 45 := by
    rw [htriples_eq, Finset.card_image_of_injective _ (Finset.image_injective σ.injective),
      e7_signedTriples_base.2]
  -- 3. Pairwise orthogonality
  have horth : ∀ T ∈ signedTriplesE7 v, ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ →
      typeE7.B (signedVec typeE7 r₁) (signedVec typeE7 r₂) = 0 := by
    intro T hT r₁ hr₁ r₂ hr₂ hne
    rw [htriples_eq, Finset.mem_image] at hT
    obtain ⟨S₀, hS₀, rfl⟩ := hT
    rw [e7_signedTriples_base.1, Finset.mem_image] at hS₀
    obtain ⟨S, hS, rfl⟩ := hS₀
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hr₂
    obtain ⟨β₁, hβ₁, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨β₂, hβ₂, rfl⟩ := Finset.mem_image.mp hu₂
    have hβne : β₁ ≠ β₂ := fun h => hne (by rw [h])
    rw [signedVec_signedAct, signedVec_signedAct, weylWordEquiv_preserves_B, signedVec_pos, signedVec_pos]
    exact (simplyLaced_part_props typeE7_isSimplyLaced typeE7_omega7_isSelfDualMinuscule hS).2.2.2
      β₁ hβ₁ β₂ hβ₂ hβne
  -- 4. Cocycle via weylTranslate_cocycle from e7Cubic K = signedPartPoly (signedTriplesE7 (-twoLamVec))
  have hneg_base : signedTriplesE7 (-twoLamVec typeE7 (unitVec 6)) =
      (minPartSet typeE7 (unitVec 6)).image (Finset.image (fun β => (false, β))) := by
    rw [signedTriplesE7_neg, e7_signedTriples_base.1, Finset.image_image]
    refine Finset.image_congr fun S _ => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.image_image]; rfl
  have hpoly_base : signedPartPoly typeE7 K (signedTriplesE7 (-twoLamVec typeE7 (unitVec 6))) = e7Cubic K := by
    rw [signedPartPoly, hneg_base, Finset.sum_image (fun _ _ _ _ h =>
      Finset.image_injective (fun _ _ h' => (Prod.mk.inj h').2) h)]
    unfold e7Cubic partPoly
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    rfl
  have hneg_trans : signedTriplesE7 (-v) =
      (signedTriplesE7 (-twoLamVec typeE7 (unitVec 6))).image (Finset.image σ) := by
    rw [signedTriplesE7_neg, signedTriplesE7_neg, htriples_eq, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun S _ => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun r _ => ?_
    dsimp only [Function.comp_apply]
    apply signedVec_injective typeE7
    rw [signedVec_negSignedRoot, signedVec_signedAct, signedVec_signedAct, signedVec_negSignedRoot, map_neg]
  have hcoc : chevDer typeE7 K (signedPartPoly typeE7 K (signedTriplesE7 (-v))) = 0 := by
    rw [hneg_trans]
    refine weylTranslate_cocycle w hw hwinv _ ?_ ?_ (by rw [hpoly_base]; exact (e7_cubic_cocycle K).1)
    · intro S hS i
      have hsum := (Finset.mem_filter.mp hS).2
      rw [hsum, cartanPair_neg_left, hbase_pair i]
      exact ⟨-ofList 7 [0, 0, 0, 0, 0, 0, 1] i, by ring⟩
    · intro S hS i
      have hsum := (Finset.mem_filter.mp hS).2
      rw [hsum, map_neg, cartanPair_neg_left, hv_pair i]
      exact ⟨-ofList 7 (e7Orbit56L.getD idx.val []) i, by ring⟩
  -- 5. Evaluation on translated cascade equals 1
  have heval1 : signedPointEval typeE7 K
      (((cascadeSupport typeE7 (unitVec 6)).attach.image fun b =>
        σ (false, ⟨b.val, typeE7.cascade_valid.subset (Finset.mem_filter.mp b.property).1⟩)))
      (signedPartPoly typeE7 K (signedTriplesE7 (-v))) = 1 := by
    let C : Finset (SignedRoot typeE7) := (cascadeSupport typeE7 (unitVec 6)).attach.image fun b =>
      σ (false, ⟨b.val, typeE7.cascade_valid.subset (Finset.mem_filter.mp b.property).1⟩)
    let C₀ : Finset (SignedRoot typeE7) := (cascadeSupport typeE7 (unitVec 6)).attach.image fun b =>
      (false, ⟨b.val, typeE7.cascade_valid.subset (Finset.mem_filter.mp b.property).1⟩)
    have hC_eq : C = C₀.image σ := by
      dsimp only [C, C₀]; rw [Finset.image_image]; rfl
    have hC₀_mem : C₀ ∈ signedTriplesE7 (-twoLamVec typeE7 (unitVec 6)) := by
      rw [hneg_base, Finset.mem_image]
      let toPos : ↥(cascadeSupport typeE7 (unitVec 6)) → ↥typeE7.posRoots :=
        fun b => ⟨b.val, typeE7.cascade_valid.subset (Finset.mem_filter.mp b.property).1⟩
      have htoPos_inj : Function.Injective toPos :=
        fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (Subtype.mk.inj h)
      let S₀ : Finset ↥typeE7.posRoots := (cascadeSupport typeE7 (unitVec 6)).attach.image toPos
      have hS₀_mem : S₀ ∈ minPartSet typeE7 (unitVec 6) := by
        rw [minPartSet, partSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ htoPos_inj, Finset.card_attach]
        · rw [Finset.sum_image (fun _ _ _ _ h => htoPos_inj h),
            simplyLaced_twoLamVec_eq_sum_support typeE7_omega7_isSelfDualMinuscule]
          exact Finset.sum_attach (cascadeSupport typeE7 (unitVec 6)) (fun x => x)
      refine ⟨S₀, hS₀_mem, ?_⟩
      dsimp only [S₀, C₀, toPos]; rw [Finset.image_image]; rfl
    change signedPointEval typeE7 K C (signedPartPoly typeE7 K (signedTriplesE7 (-v))) = 1
    rw [hneg_trans, signedPartPoly, map_sum,
      Finset.sum_image (fun _ _ _ _ h => Finset.image_injective σ.injective h)]
    rw [Finset.sum_eq_single C₀]
    · rw [map_prod]
      refine Finset.prod_eq_one fun r hr => ?_
      have hrC : r ∈ C := hC_eq ▸ hr
      unfold signedPointEval rootVar
      rw [aeval_X]; dsimp only; rw [ite_eq_left hrC]
    · intro S hS hne
      rw [map_prod]
      have hcard_eq : S.card = C₀.card := by
        have h1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have h2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC₀_mem).1).2
        rw [h1, h2]
      have hnot_sub : ¬ S ⊆ C₀ := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
      obtain ⟨r, hrS, hrnC₀⟩ := Finset.not_subset.mp hnot_sub
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem σ hrS) ?_
      have hnotC : σ r ∉ C := by
        rw [hC_eq]; intro hmem
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
        exact hrnC₀ (σ.injective heq ▸ hu)
      unfold signedPointEval rootVar
      rw [aeval_X]; dsimp only; rw [ite_eq_right hnotC]
    · intro h; exact (h hC₀_mem).elim
  exact ⟨hv_pair, htriples_eq, hcard45, horth, hcoc, heval1⟩

/-! ### Atamanova–Luzgarev `E₈` matching (`degrees.tex` L456–463) -/

/-- The highest root `θ_{E₈} = [2, 3, 4, 6, 5, 4, 3, 2]` of `typeE8`. -/
def e8ThetaL : List ℤ := [2, 3, 4, 6, 5, 4, 3, 2]

/-- The 56 grade-1 positive roots `δ` of `E₈` (`δ 7 = 1`). -/
def e8Grade1L : List (List ℤ) :=
  treeE8.toRoots.filter (fun r => r.getD 7 0 == 1)

/-- Truncate an `E₈` root vector `Fin 8 → ℤ` to the `E₇` subspace `Fin 7 → ℤ`. -/
def truncE8toE7 (x : Fin 8 → ℤ) : Fin 7 → ℤ :=
  fun i => x i.castSucc

/-- The Atamanova–Luzgarev `E₇`-target `trunc(2δ - θ_{E₈})` for a grade-1 root `δ` of `E₈`. -/
def alTarget (δ : Fin 8 → ℤ) : Fin 7 → ℤ :=
  truncE8toE7 ((2 : ℤ) • δ - ofList 8 e8ThetaL)

/-- List-level Atamanova–Luzgarev target `trunc(2δ - θ_{E₈})` and its `E₇` weight `μ(δ)`
(so `pairings(alTarget δ) = -2 μ(δ)`). -/
private def alTargetL (δ : List ℤ) : List ℤ :=
  (subL (addL δ δ) e8ThetaL).take 7

private def alNegHalfWtL (δ : List ℤ) : List ℤ :=
  let t := alTargetL δ
  (List.range 7).map fun j => -(pairL cartanE7L t ((List.range 7).map fun k => if k == j then 1 else 0)) / 2

private theorem e8Grade1L_len : e8Grade1L.length = 56 := by decide
private theorem e8Grade1L_nodup : e8Grade1L.Nodup := by decide
private theorem e8Grade1L_len8 : e8Grade1L.all (fun r => r.length == 8) = true := by decide

private theorem e8_al_bijection_check :
    e8Grade1L.all (fun δ =>
      let t := alTargetL δ
      let μ := alNegHalfWtL δ
      ((subL (addL δ δ) e8ThetaL).getD 7 0 == 0) &&
      e7Orbit56L.contains μ &&
      ((List.range 7).all fun j =>
        pairL cartanE7L t ((List.range 7).map fun k => if k == j then 1 else 0) == -(2 * μ.getD j 0))) = true ∧
    e7Orbit56L.all (fun μ => e8Grade1L.any (fun δ => alNegHalfWtL δ == μ)) = true := by
  decide

private theorem e8_al_alpha8_check :
    alTargetL [0, 0, 0, 0, 0, 0, 0, 1] = negL twoOmega7L ∧
    alNegHalfWtL [0, 0, 0, 0, 0, 0, 0, 1] = [0, 0, 0, 0, 0, 0, 1] := by
  decide

/-- Injectivity of `cartanPair typeE7.C · (unitVec j)` on `Fin 7 → ℤ` (since `typeE7.B` is pos. def.). -/
private theorem typeE7_eq_of_cartanPair {x y : Fin 7 → ℤ}
    (h : ∀ j : Fin 7, cartanPair typeE7.C x (unitVec j) = cartanPair typeE7.C y (unitVec j)) :
    x = y := by
  by_contra hne
  have hpos := typeE7.pos_def (x - y) (sub_ne_zero.mpr hne)
  have hB0 : typeE7.B (x - y) (x - y) = 0 := by
    have hsum : typeE7.B (x - y) (x - y) =
        ∑ j : Fin 7, (x - y) j * cartanPair typeE7.C (x - y) (unitVec j) := by
      unfold CartanSystem.B gramForm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cartanPair_unitVec_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ * (_ * 1) * _ = _
      ring
    rw [hsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [cartanPair_sub_left, h j, sub_self, mul_zero]
  unfold CartanSystem.B at hB0
  omega

/-- **Atamanova–Luzgarev `E₈` Matching Theorem (`degrees.tex` L456–463):**
In `typeE8`:
1. There are **exactly `56`** grade-1 positive roots `δ ∈ typeE8.posRoots` with `δ 7 = 1`.
2. For `δ = α₈ = unitVec 7`:
   - `((2 : ℤ) • unitVec 7 - ofList 8 e8ThetaL) 7 = 0`,
   - `alTarget (unitVec 7) = -twoLamVec typeE7 (unitVec 6)`,
   - its simple-coroot pairings on nodes `0..6` equal `fun j => if j = 6 then -2 else 0` (`-2ω₇`),
   - `signedTriplesE7 (alTarget (unitVec 7))` equals the exact `45`-term negated `E₇` cubic
     (`minPartSet typeE7 (unitVec 6)` under `β ↦ (false, β)`, matching `c_β = E_{-β}^*`)!
3. For EVERY grade-1 root `δ` of `E₈`:
   - `((2 : ℤ) • δ - ofList 8 e8ThetaL) 7 = 0`,
   - there is a **unique** index `idx : Fin 56` (`μ = e7Orbit56L.getD idx []`) such that
     `alTarget δ = -weylWordEquiv typeE7 (e7BFSWord 60 idx) (twoLamVec typeE7 (unitVec 6))`,
     inducing a bijection `{δ ∈ typeE8.posRoots | δ 7 = 1} ≃ Fin 56`,
   - `signedTriplesE7 (alTarget δ)` has exact cardinality `45`, consists of pairwise-orthogonal
     signed `E₇`-roots, and agrees with the negated Weyl translate of the `E₇` cubic
     (giving all `56 * 45 = 2520` triples)! -/
theorem e8_atamanova_luzgarev_matching :
    (typeE8.posRoots.filter (fun δ => δ 7 = 1)).card = 56 ∧
    (((2 : ℤ) • (unitVec 7 : Fin 8 → ℤ) - ofList 8 e8ThetaL) 7 = 0 ∧
      alTarget (unitVec 7) = -twoLamVec typeE7 (unitVec 6) ∧
      (∀ j : Fin 7, cartanPair typeE7.C (alTarget (unitVec 7)) (unitVec j) = if j = 6 then -2 else 0) ∧
      signedTriplesE7 (alTarget (unitVec 7)) =
        (minPartSet typeE7 (unitVec 6)).image (Finset.image (fun β => (false, β)))) ∧
    (∃ e : ↥(typeE8.posRoots.filter (fun δ => δ 7 = 1)) ≃ Fin 56,
      ∀ δ : ↥(typeE8.posRoots.filter (fun δ => δ 7 = 1)),
        let idx := e δ
        let w := weylWordEquiv typeE7 (e7BFSWord 60 idx.val)
        let v := w (twoLamVec typeE7 (unitVec 6))
        ((2 : ℤ) • δ.val - ofList 8 e8ThetaL) 7 = 0 ∧
        alTarget δ.val = -v ∧
        (signedTriplesE7 (alTarget δ.val)).card = 45 ∧
        (∀ T ∈ signedTriplesE7 (alTarget δ.val), ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ →
          typeE7.B (signedVec typeE7 r₁) (signedVec typeE7 r₂) = 0)) := by
  classical
  -- 1. Identify typeE8.posRoots.filter (δ 7 = 1) with e8Grade1L
  have hfilt_eq : typeE8.posRoots.filter (fun δ => δ 7 = 1) = (e8Grade1L.map (ofList 8)).toFinset := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, e8Grade1L, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨hx, hx7⟩
      have hxL : x ∈ (treeE8.toRoots.map (ofList 8)).toFinset := hx
      rw [List.mem_toFinset, List.mem_map] at hxL
      obtain ⟨r, hr, rfl⟩ := hxL
      exact ⟨r, ⟨hr, hx7⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hr7⟩, rfl⟩
      exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩), hr7⟩
  have hlen8 : ∀ r ∈ e8Grade1L, r.length = 8 := fun r hr =>
    beq_iff_eq.mp (List.all_eq_true.mp e8Grade1L_len8 r hr)
  have hnd8 : (e8Grade1L.map (ofList 8)).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => ofList_inj' (hlen8 a ha) (hlen8 b hb) h) e8Grade1L_nodup
  have hcard56 : (typeE8.posRoots.filter (fun δ => δ 7 = 1)).card = 56 := by
    rw [hfilt_eq, List.toFinset_card_of_nodup hnd8, List.length_map, e8Grade1L_len]
  -- 2. Explicit α₈ = unitVec 7 check
  have ha8_eq : (unitVec 7 : Fin 8 → ℤ) = ofList 8 [0, 0, 0, 0, 0, 0, 0, 1] := by
    funext i; fin_cases i <;> decide
  have ha8_c7 : ((2 : ℤ) • (unitVec 7 : Fin 8 → ℤ) - ofList 8 e8ThetaL) 7 = 0 := by
    rw [ha8_eq]; decide
  have ha8_target : alTarget (unitVec 7) = -twoLamVec typeE7 (unitVec 6) := by
    rw [typeE7_cascadeSupport_eq.2.2, ha8_eq]
    funext i; fin_cases i <;> decide
  have ha8_pair : ∀ j : Fin 7, cartanPair typeE7.C (alTarget (unitVec 7)) (unitVec j) =
      if j = 6 then -2 else 0 := by
    rw [ha8_target, typeE7_cascadeSupport_eq.2.2]
    intro j; fin_cases j <;> decide
  have ha8_triples : signedTriplesE7 (alTarget (unitVec 7)) =
      (minPartSet typeE7 (unitVec 6)).image (Finset.image (fun β => (false, β))) := by
    rw [ha8_target, signedTriplesE7_neg, e7_signedTriples_base.1, Finset.image_image]
    refine Finset.image_congr fun S _ => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.image_image]; rfl
  -- 3. Bijection on all 56 grade-1 roots
  have hpairL_unit : ∀ (t : List ℤ) (ht : t.length = 7) (j : Fin 7),
      cartanPair typeE7.C (ofList 7 t) (unitVec j) =
        pairL cartanE7L t ((List.range 7).map fun k => if k == j.val then 1 else 0) := by
    have hrows7 : ∀ row ∈ cartanE7L, row.length = 7 := by
      have : cartanE7L.all (fun row => row.length == 7) = true := by decide
      intro row hr; exact beq_iff_eq.mp (List.all_eq_true.mp this row hr)
    intro t ht j
    change cartanPair (fun i k => ofList 7 (cartanE7L.getD i.val []) k) (ofList 7 t) (unitVec j) =
      pairL cartanE7L t (simpleVecL 7 j.val)
    rw [← ofList_simpleVecL j]
    exact (pairL_eq_cartanPair (n := 7) rfl hrows7 ht (simpleVecL_length 7 j.val)).symm
  have htarget_ofList : ∀ δ ∈ e8Grade1L,
      alTarget (ofList 8 δ) = ofList 7 (alTargetL δ) ∧
      ((2 : ℤ) • ofList 8 δ - ofList 8 e8ThetaL) 7 = 0 := by
    intro δ hδ
    have hd8 := hlen8 δ hδ
    have hc0 : (subL (addL δ δ) e8ThetaL).getD 7 0 = 0 := by
      have h := List.all_eq_true.mp e8_al_bijection_check.1 δ hδ
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
    have hlen_add : (addL δ δ).length = 8 := by unfold addL; rw [List.length_zipWith, hd8]; rfl
    have h2sub : (2 : ℤ) • ofList 8 δ - ofList 8 e8ThetaL = ofList 8 (subL (addL δ δ) e8ThetaL) := by
      rw [two_zsmul, ← ofList_addL hd8 hd8,
        ← ofList_subL hlen_add (show e8ThetaL.length = 8 from rfl)]
    refine ⟨?_, ?_⟩
    · funext i
      unfold alTarget truncE8toE7 alTargetL
      rw [h2sub]
      unfold ofList
      have hlen_sub : (subL (addL δ δ) e8ThetaL).length = 8 := by
        unfold subL; rw [List.length_zipWith, hlen_add]; rfl
      have hi7 : i.val < 7 := i.isLt
      have hi8 : i.val < (subL (addL δ δ) e8ThetaL).length := by omega
      simp only [Fin.val_castSucc, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi7,
        List.getElem?_eq_getElem hi8, Option.getD_some]
    · rw [h2sub]; exact hc0
  -- Map each δ ∈ e8Grade1L to its unique idx : Fin 56 with e7Orbit56L[idx] = alNegHalfWtL δ
  have h56_len : e7Orbit56L.length = 56 := by decide
  have hmap_ex : ∀ δ : ↥(typeE8.posRoots.filter (fun δ => δ 7 = 1)),
      ∃ idx : Fin 56,
        ((2 : ℤ) • δ.val - ofList 8 e8ThetaL) 7 = 0 ∧
        alTarget δ.val = -(weylWordEquiv typeE7 (e7BFSWord 60 idx.val) (twoLamVec typeE7 (unitVec 6))) := by
    intro ⟨x, hx⟩
    rw [hfilt_eq, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨δ, hδ, rfl⟩ := hx
    have hchk := List.all_eq_true.mp e8_al_bijection_check.1 δ hδ
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hchk
    obtain ⟨⟨_, hμ_mem⟩, hpair_all⟩ := hchk
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hμ_mem
    have hidx56 : idx < 56 := by rwa [h56_len] at hidx_lt
    refine ⟨⟨idx, hidx56⟩, (htarget_ofList δ hδ).2, ?_⟩
    apply typeE7_eq_of_cartanPair
    intro j
    have hvp := (e7_56_weyl_translates (ZMod 2) ⟨idx, hidx56⟩).1 j
    rw [cartanPair_neg_left, hvp, (htarget_ofList δ hδ).1]
    have hlen_t : (alTargetL δ).length = 7 := by
      have hlen_add : (addL δ δ).length = 8 := by unfold addL; rw [List.length_zipWith, hlen8 δ hδ]; rfl
      have hlen_sub : (subL (addL δ δ) e8ThetaL).length = 8 := by
        unfold subL; rw [List.length_zipWith, hlen_add]; rfl
      unfold alTargetL; rw [List.length_take, hlen_sub]; rfl
    rw [hpairL_unit (alTargetL δ) hlen_t j]
    have hpj := beq_iff_eq.mp (List.all_eq_true.mp hpair_all j.val (List.mem_range.mpr j.isLt))
    rw [hpj]
    have hget : e7Orbit56L.getD idx [] = alNegHalfWtL δ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq]
    rw [hget]; rfl
  let f : ↥(typeE8.posRoots.filter (fun δ => δ 7 = 1)) → Fin 56 := fun δ => (hmap_ex δ).choose
  have hf_spec : ∀ δ, ((2 : ℤ) • δ.val - ofList 8 e8ThetaL) 7 = 0 ∧
      alTarget δ.val = -(weylWordEquiv typeE7 (e7BFSWord 60 (f δ).val) (twoLamVec typeE7 (unitVec 6))) :=
    fun δ => (hmap_ex δ).choose_spec
  have hf_inj : Function.Injective f := by
    intro δ₁ δ₂ hEq
    have h1 := (hf_spec δ₁).2
    have h2 := (hf_spec δ₂).2
    rw [hEq] at h1
    have ht_eq : alTarget δ₁.val = alTarget δ₂.val := h1.trans h2.symm
    apply Subtype.ext
    funext i
    by_cases hi : i.val < 7
    · have := congrFun ht_eq ⟨i.val, hi⟩
      unfold alTarget truncE8toE7 at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      have hi_eq : (⟨i.val, hi⟩ : Fin 7).castSucc = i := Fin.ext rfl
      rw [hi_eq] at this
      omega
    · have hi7 : i = 7 := Fin.ext (by have := i.isLt; omega)
      subst hi7
      rw [(Finset.mem_filter.mp δ₁.property).2, (Finset.mem_filter.mp δ₂.property).2]
  have hf_bij' : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf_inj, by rw [Fintype.card_coe, hcard56, Fintype.card_fin]⟩
  refine ⟨hcard56, ⟨ha8_c7, ha8_target, ha8_pair, ha8_triples⟩, Equiv.ofBijective f hf_bij', fun δ => ?_⟩
  dsimp only [Equiv.ofBijective_apply]
  obtain ⟨hc0, htarget⟩ := hf_spec δ
  obtain ⟨_, _, hcard45, horth_pos, _, _⟩ := e7_56_weyl_translates (ZMod 2) (f δ)
  refine ⟨hc0, htarget, ?_, ?_⟩
  · rw [htarget, signedTriplesE7_neg,
      Finset.card_image_of_injective _ (Finset.image_injective (negSignedRoot typeE7).injective), hcard45]
  · intro T hT r₁ hr₁ r₂ hr₂ hne
    rw [htarget, signedTriplesE7_neg, Finset.mem_image] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hr₂
    have hne' : u₁ ≠ u₂ := fun h => hne (by rw [h])
    rw [signedVec_negSignedRoot, signedVec_negSignedRoot,
      ← neg_one_smul ℤ (signedVec typeE7 u₁), ← neg_one_smul ℤ (signedVec typeE7 u₂),
      typeE7.B_smul_left, typeE7.B_smul_right, horth_pos S hS u₁ hu₁ u₂ hu₂ hne']
    ring

end
end CharTwo.Spin
