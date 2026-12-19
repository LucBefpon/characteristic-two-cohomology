import CharTwo.DegreeTableE7
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas

/-!
# Type `E₇` Example (`inputs/source/degrees.tex`, lines 114–123)

Formalizes every claim of the `E₇` example in `degrees.tex`:
- Degree 1 vanishes (`G.FirstExtq 1 = ⊥ ∧ G.Hq 1 = ⊥`).
- `ω₇` (0-indexed `6 : Fin 7`) is the unique dominant weight of degree 3.
- The 63-factor Weyl dimension product `∏_{α ∈ Φ⁺} ⟨ρ + ω₇, α^∨⟩ / ⟨ρ, α^∨⟩` cancels
  via three telescoping chains (`1..17`, `5..13`, `9..9`) to `(10 · 14 · 18) / (1 · 5 · 9) = 56`.
- For ANY simply connected reductive group `G` of type `E₇`, `Untwist.sub (G.FirstExtq 3)`
  and `Untwist.sub (G.Hq 3)` are `G`-equivariantly isomorphic to `d.nabla (sc.omega 6)`.
- `h(ω₇) = 27` is odd, so `ω₇` lies outside the root lattice and in any adjoint group of type `E₇`
  it is excluded by the parity test and all odd cohomology vanishes.
-/

namespace CharTwo.DegreeTable
section

set_option autoImplicit false

open CharTwo.AffineGroup
open CharTwo.AffineGroup.Flag

/-! ### Degree 1 vanishing and uniqueness of `ω₇` in degree 3 -/

/-- No dominant weight of `E₇` has degree 1. -/
theorem e7_no_degree_one (c : Fin 7 → ℕ) :
    (∑ i : Fin 7, (c i : ℤ) * typeE7.fundDegree i) ≠ 1 := by
  rw [Fin.sum_univ_seven]
  simp only [typeE7_fundDegree, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

/-- `ω₇` (0-indexed `6 : Fin 7`) is the unique dominant weight of `E₇` of degree 3. -/
theorem e7_unique_degree_three (c : Fin 7 → ℕ) :
    (∑ i : Fin 7, (c i : ℤ) * typeE7.fundDegree i) = 3 ↔
      c = fun i => if i = 6 then 1 else 0 := by
  constructor
  · intro h
    rw [Fin.sum_univ_seven] at h
    simp only [typeE7_fundDegree, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have h1 : c 1 = 0 := by omega
    have h2 : c 2 = 0 := by omega
    have h3 : c 3 = 0 := by omega
    have h4 : c 4 = 0 := by omega
    have h5 : c 5 = 0 := by omega
    have hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 1 := by omega
    funext i
    fin_cases i
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2.1
    · exact hc.2.2.2.2.1
    · exact hc.2.2.2.2.2.1
    · exact hc.2.2.2.2.2.2
  · rintro rfl
    rw [Fin.sum_univ_seven]
    simp only [typeE7_fundDegree, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    decide

/-! ### Exact 63-factor Weyl dimension product and telescoping cancellation -/

/-- Telescoping product along a consecutive integer chain `a, a+1, ..., a+k-1`. -/
private theorem prod_telescoping (a : ℕ) (ha : 0 < a) :
    ∀ k : ℕ,
      ((List.range k).map fun t => (((a + t + 1 : ℕ) : ℚ) / ((a + t : ℕ) : ℚ))).prod =
        ((a + k : ℕ) : ℚ) / (a : ℚ)
  | 0 => by
    simp only [List.range_zero, List.map_nil, List.prod_nil, add_zero]
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self ha0).symm
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_telescoping a ha k]
    simp only [List.map_singleton, List.prod_singleton]
    have h1 : ((a + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h1, h2]
    push_cast; ring

/-- Height of a positive root vector `r : List ℤ` as a natural number (sum of coordinates). -/
private def rootHeightNat (r : List ℤ) : ℕ := r.sum.toNat

/-- Helper: rational Weyl factor `((h + 1 : ℕ) : ℚ) / (h : ℚ)`. -/
private def weylFactor (h : ℕ) : ℚ := ((h + 1 : ℕ) : ℚ) / (h : ℚ)

/-- The three telescoping height chains for the 27 roots of `E₇` with `⟨ω₇, α^∨⟩ = 1`:
`1..17` (length 17), `5..13` (length 9), and `9..9` (length 1). -/
private def e7HeightChains : List ℕ :=
  (List.range 17).map (fun t => 1 + t) ++
  (List.range 9).map (fun t => 5 + t) ++
  (List.range 1).map (fun t => 9 + t)

/-- The 36 roots with `c₆ = 0` and 27 roots with `c₆ = 1`, whose heights are a permutation
of the three chains `(1..17) ++ (5..13) ++ (9..9)`. -/
theorem e7_roots_height_chains :
    (treeE7.toRoots.filter (fun r => r.getD 6 0 == 0)).length = 36 ∧
    (treeE7.toRoots.filter (fun r => r.getD 6 0 == 1)).length = 27 ∧
    List.Perm
      ((treeE7.toRoots.filter (fun r => r.getD 6 0 == 1)).map rootHeightNat)
      e7HeightChains := by
  refine ⟨by decide, by decide, ?_⟩
  rw [List.perm_iff_count]
  have hlt20 : ∀ h ∈ (treeE7.toRoots.filter (fun r => r.getD 6 0 == 1)).map rootHeightNat, h < 20 := by
    have : (((treeE7.toRoots.filter (fun r => r.getD 6 0 == 1)).map rootHeightNat).all
        (fun h => decide (h < 20))) = true := by decide
    intro h hh
    exact of_decide_eq_true (List.all_eq_true.mp this h hh)
  have hlt20' : ∀ h ∈ e7HeightChains, h < 20 := by
    have : (e7HeightChains.all (fun h => decide (h < 20))) = true := by decide
    intro h hh
    exact of_decide_eq_true (List.all_eq_true.mp this h hh)
  have hcnt : ∀ k ∈ List.range 20,
      ((treeE7.toRoots.filter (fun r => r.getD 6 0 == 1)).map rootHeightNat).count k =
        e7HeightChains.count k := by
    have : ((List.range 20).all fun k =>
        ((treeE7.toRoots.filter (fun r => r.getD 6 0 == 1)).map rootHeightNat).count k ==
          e7HeightChains.count k) = true := by decide
    intro k hk
    exact beq_iff_eq.mp (List.all_eq_true.mp this k hk)
  intro k
  by_cases hk : k < 20
  · exact hcnt k (List.mem_range.mpr hk)
  · rw [List.count_eq_zero.mpr (fun h => hk (hlt20 k h)),
        List.count_eq_zero.mpr (fun h => hk (hlt20' k h))]

private theorem e7_coroot_ofList {r : List ℤ} (hr : r ∈ treeE7.toRoots) :
    typeE7.coroot (ofList 7 r) = ofList 7 r := by
  have hlen : ∀ u ∈ treeE7.toRoots, u.length = 7 := by
    have : treeE7.toRoots.all (fun u => u.length == 7) = true := by decide
    intro u hu; exact beq_iff_eq.mp (List.all_eq_true.mp this u hu)
  have hlk : ∀ u ∈ treeE7.toRoots, treeE7.lookup u = some u := by
    have : treeE7.toRoots.all (fun u => treeE7.lookup u == some u) = true := by decide
    intro u hu; exact beq_iff_eq.mp (List.all_eq_true.mp this u hu)
  have hlist : (List.finRange 7).map (ofList 7 r) = r := by
    apply List.ext_getElem (by simp [hlen r hr])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange]
    unfold ofList
    simp [List.getD_eq_getElem?_getD, hi2]
  change ofList 7 ((treeE7.lookup ((List.finRange 7).map (ofList 7 r))).getD []) = ofList 7 r
  rw [hlist, hlk r hr, Option.getD_some]

private theorem coordSum_ofList7 {r : List ℤ} (hr : r.length = 7) :
    coordSum (ofList 7 r) = r.sum := by
  have haux : ∀ (l : List ℤ) (h : l.length = 7), coordSum (ofList 7 l) = l.sum := by
    intro l h
    match l, h with
    | [a0, a1, a2, a3, a4, a5, a6], _ =>
      unfold coordSum ofList
      rw [Fin.sum_univ_seven]
      simp [List.getD]
      ring
  exact haux r hr

/-- Full 63-factor Weyl dimension product for `ω₇` in `E₇`:
1. The 36 roots with `⟨ω₇, α^∨⟩ = 0` contribute `1`, and the 27 roots with `⟨ω₇, α^∨⟩ = 1`
   telescopingly cancel along the chains `1..17`, `5..13`, `9..9` to `(10 * 14 * 18) / (1 * 5 * 9)`.
2. Its exact value is `56`. -/
theorem e7_weyl_dim_product :
    (∏ α ∈ typeE7.posRoots,
      (((coordSum (typeE7.coroot α) + (typeE7.coroot α) 6 : ℤ) : ℚ) /
       ((coordSum (typeE7.coroot α) : ℤ) : ℚ))) =
      (10 * 14 * 18 : ℚ) / (1 * 5 * 9) ∧
    (∏ α ∈ typeE7.posRoots,
      (((coordSum (typeE7.coroot α) + (typeE7.coroot α) 6 : ℤ) : ℚ) /
       ((coordSum (typeE7.coroot α) : ℤ) : ℚ))) = 56 := by
  have hlen : ∀ r ∈ treeE7.toRoots, r.length = 7 := by
    have : treeE7.toRoots.all (fun r => r.length == 7) = true := by decide
    intro r hr; exact beq_iff_eq.mp (List.all_eq_true.mp this r hr)
  have hpos_sum : ∀ r ∈ treeE7.toRoots, 0 < r.sum := by
    have : treeE7.toRoots.all (fun r => decide (0 < r.sum)) = true := by decide
    intro r hr; exact of_decide_eq_true (List.all_eq_true.mp this r hr)
  have hc6_01 : ∀ r ∈ treeE7.toRoots, r.getD 6 0 = 0 ∨ r.getD 6 0 = 1 := by
    have : treeE7.toRoots.all (fun r => r.getD 6 0 == 0 || r.getD 6 0 == 1) = true := by decide
    intro r hr
    have h := List.all_eq_true.mp this r hr
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact h
  have hnd_roots : treeE7.toRoots.Nodup := by
    have hbnd : treeE7.isBounded none none = true := by decide
    exact RTree.toRoots_nodup hbnd
  have hnd_map : (treeE7.toRoots.map (ofList 7)).Nodup := by
    refine List.Nodup.map_on ?_ hnd_roots
    intro r₁ hr₁ r₂ hr₂ heq
    exact ofList_inj (hlen r₁ hr₁) (hlen r₂ hr₂) heq
  -- Rewrite the Finset product as a List product over `treeE7.toRoots`
  let f : List ℤ → ℚ := fun r => (((r.sum + r.getD 6 0 : ℤ) : ℚ) / ((r.sum : ℤ) : ℚ))
  have hprod_list :
      (∏ α ∈ typeE7.posRoots,
        (((coordSum (typeE7.coroot α) + (typeE7.coroot α) 6 : ℤ) : ℚ) /
         ((coordSum (typeE7.coroot α) : ℤ) : ℚ))) =
      (treeE7.toRoots.map f).prod := by
    change (∏ α ∈ (treeE7.toRoots.map (ofList 7)).toFinset, _) = _
    rw [List.prod_toFinset _ hnd_map, List.map_map]
    apply congrArg List.prod
    refine List.map_congr_left fun r hr => ?_
    dsimp only [Function.comp_apply, f]
    rw [e7_coroot_ofList hr, coordSum_ofList7 (hlen r hr)]
    rfl
  -- Split `treeE7.toRoots` into `c₆ = 1` and `c₆ = 0` via `List.Perm`
  have hperm_split : List.Perm treeE7.toRoots
      (treeE7.toRoots.filter (fun r => r.getD 6 0 == 1) ++
       treeE7.toRoots.filter (fun r => !(r.getD 6 0 == 1))) := by
    have aux : ∀ (l : List (List ℤ)) (p : List ℤ → Bool),
        List.Perm l (l.filter p ++ l.filter (fun x => !p x)) := by
      intro l p
      induction l with
      | nil => exact List.Perm.nil
      | cons a as ih =>
        cases hp : p a
        · simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact (List.Perm.cons a ih).trans List.perm_middle.symm
        · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.cons_append]
          exact List.Perm.cons a ih
    exact aux treeE7.toRoots (fun r => r.getD 6 0 == 1)
  have hprod_split : (treeE7.toRoots.map f).prod =
      ((treeE7.toRoots.filter (fun r => r.getD 6 0 == 1)).map f).prod *
      ((treeE7.toRoots.filter (fun r => !(r.getD 6 0 == 1))).map f).prod := by
    rw [(hperm_split.map f).prod_eq, List.map_append, List.prod_append]
  have hprod_zero : ((treeE7.toRoots.filter (fun r => !(r.getD 6 0 == 1))).map f).prod = 1 := by
    refine List.prod_eq_one fun q hq => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hrM, hrnot⟩ := List.mem_filter.mp hr
    have hne1 : r.getD 6 0 ≠ 1 := by
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hrnot; exact hrnot
    have hc0 : r.getD 6 0 = 0 := (hc6_01 r hrM).resolve_right hne1
    have hsnz : ((r.sum : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (hpos_sum r hrM).ne'
    dsimp only [f]
    rw [hc0, add_zero, div_self hsnz]
  have hprod_one : ((treeE7.toRoots.filter (fun r => r.getD 6 0 == 1)).map f).prod =
      (((treeE7.toRoots.filter (fun r => r.getD 6 0 == 1)).map rootHeightNat).map weylFactor).prod := by
    rw [List.map_map]
    apply congrArg List.prod
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨hrM, hr1⟩ := List.mem_filter.mp hr
    have hc1 : r.getD 6 0 = 1 := beq_iff_eq.mp hr1
    have hsp : 0 ≤ r.sum := (hpos_sum r hrM).le
    have hnat : ((rootHeightNat r : ℕ) : ℤ) = r.sum := Int.toNat_of_nonneg hsp
    dsimp only [Function.comp_apply, f, weylFactor]
    rw [hc1, ← hnat]
    push_cast
    rfl
  have hprod_chains : (e7HeightChains.map weylFactor).prod = (10 * 14 * 18 : ℚ) / (1 * 5 * 9) := by
    unfold e7HeightChains
    simp only [List.map_append, List.prod_append, List.map_map]
    have hc1 : ((List.range 17).map (weylFactor ∘ fun t => 1 + t)).prod = ((1 + 17 : ℕ) : ℚ) / (1 : ℕ) :=
      prod_telescoping 1 (by omega) 17
    have hc2 : ((List.range 9).map (weylFactor ∘ fun t => 5 + t)).prod = ((5 + 9 : ℕ) : ℚ) / (5 : ℕ) :=
      prod_telescoping 5 (by omega) 9
    have hc3 : ((List.range 1).map (weylFactor ∘ fun t => 9 + t)).prod = ((9 + 1 : ℕ) : ℚ) / (9 : ℕ) :=
      prod_telescoping 9 (by omega) 1
    rw [hc1, hc2, hc3]
    norm_num
  have hratio :
      (∏ α ∈ typeE7.posRoots,
        (((coordSum (typeE7.coroot α) + (typeE7.coroot α) 6 : ℤ) : ℚ) /
         ((coordSum (typeE7.coroot α) : ℤ) : ℚ))) =
      (10 * 14 * 18 : ℚ) / (1 * 5 * 9) := by
    rw [hprod_list, hprod_split, hprod_zero, mul_one, hprod_one,
      (e7_roots_height_chains.2.2.map weylFactor).prod_eq, hprod_chains]
  exact ⟨hratio, by rw [hratio]; norm_num⟩

/-! ### Simply connected & adjoint `E₇` theorems bridged to `CharTwo` -/

/-- For ANY simply connected reductive group `G` of type `E₇`:
- Degree 1 vanishes (`G.FirstExtq 1 = ⊥ ∧ G.Hq 1 = ⊥`).
- Degree 3 is nonzero (`G.FirstExtq 3 ≠ ⊥ ∧ G.Hq 3 ≠ ⊥`).
- Both `Untwist.sub (G.FirstExtq 3)` and `Untwist.sub (G.Hq 3)` are `G`-equivariantly
  isomorphic to the single induced module `d.nabla (sc.omega 6)` (i.e. `∇(ω₇)`). -/
theorem e7_simply_connected_example {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (ht : HasType d typeE7) (sc : SimplyConnected ht) :
    (G.FirstExtq 1 = ⊥ ∧ G.Hq 1 = ⊥) ∧
    (G.FirstExtq 3 ≠ ⊥ ∧ G.Hq 3 ≠ ⊥) ∧
    (∃ φ : ↥(Untwist.sub (G.FirstExtq 3)) ≃ₗ[K] ↥(d.nabla (sc.omega 6)),
      ∀ (g : G.Point K) (x : ↥(Untwist.sub (G.FirstExtq 3))),
        φ ⟨(G.extUntwist red.smooth).act g x.val,
            ((G.extUntwist red.smooth).act_rep g x.val).symm ▸
              Data.ext_parity_stable red 3 g x.val x.property⟩ =
          inducedAct d.weights (sc.omega 6) g (φ x)) ∧
    (∃ ψ : ↥(Untwist.sub (G.Hq 3)) ≃ₗ[K] ↥(d.nabla (sc.omega 6)),
      ∀ (g : G.Point K) (x : ↥(Untwist.sub (G.Hq 3))),
        ψ ⟨(G.cupUntwist red.smooth).act g x.val,
            ((G.cupUntwist red.smooth).act_rep g x.val).symm ▸
              Data.cup_parity_stable red 3 g x.val x.property⟩ =
          inducedAct d.weights (sc.omega 6) g (ψ x)) := by
  let c₀ : Fin 7 → ℕ := fun i => if i = 6 then 1 else 0
  have hsd₀ : typeE7.DomSelfDual c₀ := fun i => by rw [typeE7_opp]
  have hi₀_mem : sc.omega 6 ∈ d.Λ := by
    rw [sc.mem_Λ_iff red]
    refine ⟨fun i => by rw [typeE7_opp], fun k => ?_⟩
    rw [sc.weightEquiv_omega]; unfold unitVec; split_ifs <;> omega
  let i₀ : d.Λ := ⟨sc.omega 6, hi₀_mem⟩
  have huniq : ∀ i : d.Λ, d.degree i.val = (3 : ℤ) ↔ i = i₀ := by
    intro i
    constructor
    · intro hdeg
      have hsum : ∑ k : Fin 7, (((sc.ΛEquiv red i).val k : ℤ) * typeE7.fundDegree k) = 3 := by
        rw [sc.degree_eq_weightDegree red i.val] at hdeg
        unfold CartanSystem.weightDegree at hdeg
        have heq : ∑ k : Fin 7, (((sc.ΛEquiv red i).val k : ℤ) * typeE7.fundDegree k) =
            ∑ k : Fin 7, sc.weightEquiv i.val k * typeE7.fundDegree k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hnn := ((sc.mem_Λ_iff red i.val).mp i.property).2 k
          change ((sc.weightEquiv i.val k).toNat : ℤ) * _ = _
          rw [Int.toNat_of_nonneg hnn]
        rw [heq, hdeg]
      have hc := (e7_unique_degree_three (sc.ΛEquiv red i).val).mp hsum
      apply Subtype.ext
      apply sc.weightEquiv.injective
      rw [sc.weightEquiv_omega]
      funext k
      have hnn := ((sc.mem_Λ_iff red i.val).mp i.property).2 k
      have hck := congrFun hc k
      change (sc.weightEquiv i.val k).toNat = if k = 6 then 1 else 0 at hck
      unfold unitVec
      rw [← Int.toNat_of_nonneg hnn, hck]
      split_ifs <;> simp
    · rintro rfl
      change d.degree (sc.omega 6) = 3
      rw [sc.degree_omega red, typeE7_fundDegree]
      rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hext : G.FirstExtq 1 = ⊥ := by
      by_contra hne
      obtain ⟨c, _, hdeg⟩ := (sc.ext_degree_support red 1).mp hne
      exact e7_no_degree_one c hdeg
    exact ⟨hext, (Data.parity_zero_iff G 1).mp hext⟩
  · have hext : G.FirstExtq 3 ≠ ⊥ := by
      rw [sc.ext_degree_support red 3]
      exact ⟨c₀, hsd₀, (e7_unique_degree_three c₀).mpr rfl⟩
    exact ⟨hext, fun h => hext ((Data.parity_zero_iff G 3).mpr h)⟩
  · exact unique_weight_ext_iso red d 3 i₀ (by simpa using huniq)
  · exact unique_weight_cup_iso red d 3 i₀ (by simpa using huniq)

/-- In type `E₇`, `ω₇` has odd height `h(ω₇) = 27`, so `ω₇` does not belong to the root lattice.
In any adjoint group of type `E₇` (either `IsAdjoint d` or `G.SchemeCenterless`), all odd
cohomology vanishes — in particular `G.Hq 3 = ⊥` and `G.FirstExtq 3 = ⊥`. -/
theorem e7_adjoint_parity_exclusion {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (ht : HasType d typeE7) :
    typeE7.fundHeight 6 = 27 ∧ Odd (typeE7.fundHeight 6) ∧
    (∀ (sc : SimplyConnected ht),
      d.height (sc.omega 6) = 27 ∧
      sc.omega 6 ∉ Submodule.span ℤ (d.roots : Set F.P)) ∧
    (IsAdjoint d →
      (∀ q : ℕ, Odd q → G.Hq q = ⊥ ∧ G.FirstExtq q = ⊥) ∧
      G.Hq 3 = ⊥ ∧ G.FirstExtq 3 = ⊥) ∧
    (G.SchemeCenterless →
      (∀ q : ℕ, Odd q → G.Hq q = ⊥ ∧ G.FirstExtq q = ⊥) ∧
      G.Hq 3 = ⊥ ∧ G.FirstExtq 3 = ⊥) := by
  have h27 : typeE7.fundHeight 6 = 27 := by rw [typeE7_fundHeight]; rfl
  have hodd27 : Odd (typeE7.fundHeight 6) := by rw [h27]; exact ⟨13, by norm_num⟩
  refine ⟨h27, hodd27, ?_, ?_, ?_⟩
  · intro sc
    have hh : d.height (sc.omega 6) = 27 := by rw [sc.height_omega red, h27]
    refine ⟨hh, not_mem_root_lattice_of_odd_height red (by rw [hh]; exact ⟨13, by norm_num⟩)⟩
  · intro hadj
    obtain ⟨h1, h2⟩ := IsAdjoint.odd_vanish red hadj
    exact ⟨fun q hq => ⟨h1 q hq, h2 q hq⟩, h1 3 ⟨1, by norm_num⟩, h2 3 ⟨1, by norm_num⟩⟩
  · intro hcl
    obtain ⟨h1, h2⟩ := G.adjoint_odd red hcl
    exact ⟨fun q hq => ⟨h1 q hq, h2 q hq⟩, h1 3 ⟨1, by norm_num⟩, h2 3 ⟨1, by norm_num⟩⟩

end
end CharTwo.DegreeTable
