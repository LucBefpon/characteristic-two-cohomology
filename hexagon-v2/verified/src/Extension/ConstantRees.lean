import CharTwo.DirectA
import CharTwo.FamilyFlat
import CharTwo.SymbolCanonicalInternal
import CharTwo.FieldsComparison
import CharTwo.BarGradedScalar
import CharTwo.ScalarEquiv

/-!
# Multiplicative splitting specification, constant extended Rees theorem (`eq:constant`),
and scalar-extension / descent criteria

This module defines the exact strengthened Theorem A splitting predicate `IsSplitting`
(`thm:main`, `cor:intrinsic` Part 2, `cor:field`) over **every** field `K` of characteristic two
and proves:

1. `IsSplitting.mem_F_iff`: A multiplicative splitting is automatically a filtered isomorphism,
   mapping `⨁_{j ≥ q} G.FirstExtq j` onto `G.F q` for every `q : ℕ`.
2. `IsSplitting.constantReesEquiv` (`thm:relative`, `eq:constant`): Over every characteristic-two
   field `K`, any splitting `φ : G.FirstExt ≃ₐ[K] G.T` induces an explicit `Polynomial K`-algebra
   isomorphism `Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees` sending homogeneous
   `a ∈ G.FirstExtq q` to `φ(a) · t^{-q}` and `Polynomial.X` to `Family.t K G.F`.
3. `IsSplitting.baseChange`, `IsSplitting.unique_of_extend`, and `IsSplitting.descend`:
   Scalar extension preserves `IsSplitting`; uniqueness descends along every field extension
   `L / K`; and any splitting over `L / K` mapping `G.FirstExt` into `G.T` descends to a
   `G`-equivariant splitting over `K`.
-/

namespace CharTwo.Extension.ConstantRees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Family CharTwo.Canonical Frontier.Tate
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1200000

section Definitions

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A) (red : G.Reductive)

/-- The exact Theorem A splitting predicate (`thm:main`, `cor:intrinsic` Part 2):
a `G`-equivariant `K`-algebra isomorphism `φ : G.FirstExt ≃ₐ[K] G.T` sending each homogeneous
class `x ∈ G.FirstExtq q` to an element of `G.F q` whose degree-`q` symbol under
`(Direct.maps red).symbol` is `x` itself. -/
structure IsSplitting (φ : G.FirstExt ≃ₐ[K] G.T) : Prop where
  equivariant : RationalIso G.extAction G.tateAction φ
  lifts : ∀ (q : ℕ) (x : G.FirstExt), x ∈ G.FirstExtq q →
    ∃ hx : φ x ∈ G.F q,
      (Direct.maps red).symbol
        (G.orderTerm (q : ℤ) (φ x) ((G.orderAt_nat q).symm ▸ hx)) = x

/-- `G.extInternal.proj i` is `K`-linear. -/
theorem extInternal_proj_smul (i : ℤ) (c : K) (x : G.FirstExt) :
    G.extInternal.proj i (c • x) = c • G.extInternal.proj i x := by
  obtain ⟨T, hT⟩ := G.extInternal.decompose x
  have hc : ∑ j ∈ T, c • G.extInternal.proj j x = c • x := by
    rw [← Finset.smul_sum, hT]
  rw [← hc, map_sum]
  have hterm : ∀ j ∈ T,
      G.extInternal.proj i (c • G.extInternal.proj j x) =
        if i = j then c • G.extInternal.proj j x else 0 := fun j _ =>
    G.extInternal.on_pure (Submodule.smul_mem _ c (G.extInternal.homogeneous j x)) i
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : i ∈ T
  · rw [Finset.sum_ite_eq T i, ite_eq_left hmem]
  · rw [Finset.sum_ite_eq T i, ite_eq_right hmem]
    have hzero : G.extInternal.proj i x = 0 := by
      conv_lhs => rw [← hT]
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [G.extInternal.on_pure (G.extInternal.homogeneous j x) i,
        ite_eq_right (fun h : i = j => hmem (h ▸ hj))]
    rw [hzero, smul_zero]

/-- The filtration `⨁_{j ≥ q} G.FirstExtq j` on `G.FirstExt`, characterized via
the internal grading projections `G.extInternal.proj`. -/
def extTail (q : ℕ) : Submodule K G.FirstExt where
  carrier := {x | ∀ j : ℕ, j < q → G.extInternal.proj (j : ℤ) x = 0}
  zero_mem' j _ := map_zero _
  add_mem' {x y} hx hy j hj := by
    rw [map_add, hx j hj, hy j hj, add_zero]
  smul_mem' c x hx j hj := by
    rw [extInternal_proj_smul, hx j hj, smul_zero]

end Definitions

section Properties

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {red : G.Reductive}
  {φ : G.FirstExt ≃ₐ[K] G.T}

theorem extInternal_proj_mem_FirstExtq (q : ℕ) (x : G.FirstExt) :
    G.extInternal.proj (q : ℤ) x ∈ G.FirstExtq q := by
  have h := G.extInternal.homogeneous (q : ℤ) x
  simpa [AffineGroup.extGrading, AffineGroup.extDegree_nat] using h

theorem extInternal_proj_neg (i : ℤ) (hi : i < 0) (x : G.FirstExt) :
    G.extInternal.proj i x = 0 :=
  G.extInternal.positive hi (G.extInternal.homogeneous i x)

/-- Every element of `G.FirstExt` is a finite sum of its nonnegative homogeneous components. -/
theorem extInternal_decompose_nat (x : G.FirstExt) :
    ∃ S : Finset ℕ, ∑ q ∈ S, G.extInternal.proj (q : ℤ) x = x := by
  obtain ⟨T, hT⟩ := G.extInternal.decompose x
  classical
  let S : Finset ℕ := (T.filter (fun i : ℤ => 0 ≤ i)).image Int.toNat
  refine ⟨S, ?_⟩
  have h1 : ∑ q ∈ S, G.extInternal.proj (q : ℤ) x =
      ∑ i ∈ T.filter (fun i : ℤ => 0 ≤ i), G.extInternal.proj i x := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Int.toNat_of_nonneg (Finset.mem_filter.mp hi).2]
    · intro i hi j hj hij
      have hi0 := (Finset.mem_filter.mp hi).2
      have hj0 := (Finset.mem_filter.mp hj).2
      omega
  rw [h1]
  have hneg : ∑ i ∈ T.filter (fun i : ℤ => ¬ 0 ≤ i), G.extInternal.proj i x = 0 :=
    Finset.sum_eq_zero fun i hi => extInternal_proj_neg i (by
      have := (Finset.mem_filter.mp hi).2; omega) x
  calc
    ∑ i ∈ T.filter (fun i : ℤ => 0 ≤ i), G.extInternal.proj i x
      = ∑ i ∈ T.filter (fun i : ℤ => 0 ≤ i), G.extInternal.proj i x +
          ∑ i ∈ T.filter (fun i : ℤ => ¬ 0 ≤ i), G.extInternal.proj i x := by
        rw [hneg, add_zero]
    _ = ∑ i ∈ T, G.extInternal.proj i x :=
        Finset.sum_filter_add_sum_filter_not T (fun i : ℤ => 0 ≤ i) _
    _ = x := hT

theorem IsSplitting.mem_F (hφ : IsSplitting G red φ) {q : ℕ} {x : G.FirstExt}
    (hx : x ∈ G.FirstExtq q) : φ x ∈ G.F q :=
  (hφ.lifts q x hx).1

theorem IsSplitting.symbol_apply (hφ : IsSplitting G red φ) {q : ℕ} {x : G.FirstExt}
    (hx : x ∈ G.FirstExtq q) :
    (Direct.maps red).symbol
      (G.orderTerm (q : ℤ) (φ x) ((G.orderAt_nat q).symm ▸ hφ.mem_F hx)) = x :=
  (hφ.lifts q x hx).2

/-- A multiplicative splitting is automatically a filtered isomorphism:
`φ x ∈ G.F q` if and only if `x` has no nonzero homogeneous components in degrees `< q`. -/
theorem IsSplitting.mem_F_iff (hφ : IsSplitting G red φ) (q : ℕ) (x : G.FirstExt) :
    φ x ∈ G.F q ↔ x ∈ extTail G q := by
  constructor
  · intro hF j hj
    by_contra hne
    have hex : ∃ k : ℕ, k < q ∧ G.extInternal.proj (k : ℤ) x ≠ 0 := ⟨j, hj, hne⟩
    classical
    let k := Nat.find hex
    have hk_lt : k < q := (Nat.find_spec hex).1
    have hk_ne : G.extInternal.proj (k : ℤ) x ≠ 0 := (Nat.find_spec hex).2
    have hk_min : ∀ m : ℕ, m < k → G.extInternal.proj (m : ℤ) x = 0 := fun m hm => by
      by_contra hmne
      exact Nat.find_min hex hm ⟨hm.trans hk_lt, hmne⟩
    obtain ⟨S, hS⟩ := extInternal_decompose_nat x
    have hk_mem : k ∈ S := by
      by_contra hnot
      have h0 : G.extInternal.proj (k : ℤ) x = 0 := by
        conv_lhs => rw [← hS]
        rw [map_sum]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmq : G.extInternal.proj (m : ℤ) x ∈ G.extGrading.space (m : ℤ) :=
          G.extInternal.homogeneous (m : ℤ) x
        rw [G.extInternal.on_pure hmq (k : ℤ), ite_eq_right (fun h => hnot (by
          have : k = m := Int.ofNat.inj h
          rwa [this]))]
      exact hk_ne h0
    have hsplit : x = G.extInternal.proj (k : ℤ) x +
        ∑ m ∈ S.erase k, G.extInternal.proj (m : ℤ) x := by
      calc
        x = ∑ m ∈ S, G.extInternal.proj (m : ℤ) x := hS.symm
        _ = G.extInternal.proj (k : ℤ) x +
              ∑ m ∈ S.erase k, G.extInternal.proj (m : ℤ) x :=
            (Finset.add_sum_erase S (fun m => G.extInternal.proj (m : ℤ) x) hk_mem).symm
    have hrest : φ (∑ m ∈ S.erase k, G.extInternal.proj (m : ℤ) x) ∈ G.F (k + 1) := by
      rw [map_sum]
      refine Ideal.sum_mem _ fun m hm => ?_
      have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · rw [hk_min m hlt, map_zero]
        exact Ideal.zero_mem _
      · exact Filtration.down (W := G.F) (Nat.succ_le_of_lt hgt)
          (hφ.mem_F (extInternal_proj_mem_FirstExtq m x))
    have hFk1 : φ x ∈ G.F (k + 1) :=
      Filtration.down (W := G.F) (Nat.succ_le_of_lt hk_lt) hF
    have hpk_mem : φ (G.extInternal.proj (k : ℤ) x) ∈ G.F (k + 1) := by
      have heq : φ (G.extInternal.proj (k : ℤ) x) =
          φ x - φ (∑ m ∈ S.erase k, G.extInternal.proj (m : ℤ) x) := by
        have hadd : φ x = φ (G.extInternal.proj (k : ℤ) x) +
            φ (∑ m ∈ S.erase k, G.extInternal.proj (m : ℤ) x) := by
          conv_lhs => rw [hsplit]
          rw [map_add]
        rw [hadd, add_sub_cancel_right]
      rw [heq]
      exact Ideal.sub_mem _ hFk1 hrest
    have hterm_zero : G.orderTerm (k : ℤ) (φ (G.extInternal.proj (k : ℤ) x))
        ((G.orderAt_nat k).symm ▸ hφ.mem_F (extInternal_proj_mem_FirstExtq k x)) = 0 := by
      rw [G.orderTerm_zero_iff]
      rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, G.orderAt_nat]
      exact hpk_mem
    have hsym := hφ.symbol_apply (extInternal_proj_mem_FirstExtq k x)
    rw [hterm_zero, map_zero] at hsym
    exact hk_ne hsym.symm
  · intro htail
    obtain ⟨S, hS⟩ := extInternal_decompose_nat x
    rw [← hS, map_sum]
    refine Ideal.sum_mem _ fun m _ => ?_
    by_cases hlt : m < q
    · rw [htail m hlt, map_zero]
      exact Ideal.zero_mem _
    · exact Filtration.down (W := G.F) (Nat.le_of_not_lt hlt)
        (hφ.mem_F (extInternal_proj_mem_FirstExtq m x))

/-! ### Equation `eq:constant`: `Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees` -/

private theorem coeff_finset_sum {ι R M : Type*} [CommSemiring R] [AddCommMonoid M]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

/-- The `K`-algebra homomorphism `G.FirstExt →ₐ[K] G.tateRees` sending each homogeneous
`a ∈ G.FirstExtq q` to `φ(a) · t^{-q}`. -/
def IsSplitting.toTateReesBase (hφ : IsSplitting G red φ) : G.FirstExt →ₐ[K] G.tateRees :=
  let toFun : G.FirstExt → G.tateRees := fun x =>
    ⟨∑ i ∈ (extInternal_decompose_nat x).choose,
      AddMonoidAlgebra.single (-(i : ℤ)) (φ (G.extInternal.proj (i : ℤ) x)), by
      intro m
      change (∑ i ∈ (extInternal_decompose_nat x).choose,
        AddMonoidAlgebra.single (-(i : ℤ)) (φ (G.extInternal.proj (i : ℤ) x))).coeff m ∈
          G.F (-m).toNat
      rw [coeff_finset_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        have hmem := hφ.mem_F (extInternal_proj_mem_FirstExtq i x)
        simpa using hmem
      · exact Ideal.zero_mem _⟩
  have hcoeff : ∀ (x : G.FirstExt) (m : ℤ),
      (toFun x).val.coeff m =
        if 0 ≤ -m then φ (G.extInternal.proj (-m) x) else 0 := by
    intro x m
    change (∑ i ∈ (extInternal_decompose_nat x).choose,
      AddMonoidAlgebra.single (-(i : ℤ)) (φ (G.extInternal.proj (i : ℤ) x))).coeff m = _
    rw [coeff_finset_sum]
    have hsum := (extInternal_decompose_nat x).choose_spec
    split_ifs with hm
    · let q := (-m).toNat
      have hqm : (q : ℤ) = -m := Int.toNat_of_nonneg hm
      have hmq : -(q : ℤ) = m := by omega
      by_cases hqS : q ∈ (extInternal_decompose_nat x).choose
      · rw [Finset.sum_eq_single q]
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left hmq, hqm]
        · intro i _ hiq
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
        · intro hnot
          exact (hnot hqS).elim
      · have hzero : G.extInternal.proj (-m) x = 0 := by
          conv_lhs => rw [← hsum]
          rw [map_sum]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [G.extInternal.on_pure (G.extInternal.homogeneous (i : ℤ) x) (-m),
            ite_eq_right (fun h : -m = (i : ℤ) => by
              have hiq : i = q := by omega
              subst hiq
              exact hqS hi)]
        rw [hzero, map_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right (fun h : -(i : ℤ) = m => by
            have hiq : i = q := by omega
            subst hiq
            exact hqS hi)]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
  { toFun := toFun
    map_one' := by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      ext m
      rw [hcoeff 1 m]
      change _ = (AddMonoidAlgebra.single (0 : ℤ) (1 : G.T)).coeff m
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have h1 : (1 : G.FirstExt) ∈ G.extGrading.space 0 := G.extGrading.one
      split_ifs with h1m h2m h2m
      · subst h2m
        rw [neg_zero, G.extInternal.on_pure h1 0, ite_eq_left rfl, map_one]
      · rw [G.extInternal.on_pure h1 (-m), ite_eq_right (by omega), map_zero]
      · omega
      · rfl
    map_mul' := fun x y => by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      ext m
      rw [Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul, hcoeff (x * y) m]
      obtain ⟨Sx, hSx⟩ := extInternal_decompose_nat x
      obtain ⟨Sy, hSy⟩ := extInternal_decompose_nat y
      have hmul_proj : ∀ k : ℤ,
          G.extInternal.proj k (x * y) =
            ∑ i ∈ Sx, ∑ j ∈ Sy,
              if k = (i : ℤ) + (j : ℤ) then
                G.extInternal.proj (i : ℤ) x * G.extInternal.proj (j : ℤ) y
              else 0 := by
        intro k
        conv_lhs => rw [← hSx, ← hSy, Finset.sum_mul]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmem : G.extInternal.proj (i : ℤ) x * G.extInternal.proj (j : ℤ) y ∈
            G.extGrading.space ((i : ℤ) + (j : ℤ)) :=
          G.extInternal.multiply (G.extInternal.homogeneous (i : ℤ) x)
            (G.extInternal.homogeneous (j : ℤ) y)
        exact G.extInternal.on_pure hmem k
      have hsubx : (toFun x).val.coeff.support ⊆ Sx.image (fun i : ℕ => -(i : ℤ)) := by
        intro a ha
        rw [Finsupp.mem_support_iff] at ha
        rw [hcoeff x a] at ha
        split_ifs at ha with ha0
        · let i := (-a).toNat
          have hi : i ∈ Sx := by
            by_contra hnot
            have hz : G.extInternal.proj (-a) x = 0 := by
              conv_lhs => rw [← hSx]
              rw [map_sum]
              refine Finset.sum_eq_zero fun k hk => ?_
              rw [G.extInternal.on_pure (G.extInternal.homogeneous (k : ℤ) x) (-a),
                ite_eq_right (fun h : -a = (k : ℤ) => by
                  have hki : k = i := by omega
                  subst hki
                  exact hnot hk)]
            exact ha (by rw [hz, map_zero])
          exact Finset.mem_image.mpr ⟨i, hi, by omega⟩
        · exact (ha rfl).elim
      have hsuby : (toFun y).val.coeff.support ⊆ Sy.image (fun j : ℕ => -(j : ℤ)) := by
        intro b hb
        rw [Finsupp.mem_support_iff] at hb
        rw [hcoeff y b] at hb
        split_ifs at hb with hb0
        · let j := (-b).toNat
          have hj : j ∈ Sy := by
            by_contra hnot
            have hz : G.extInternal.proj (-b) y = 0 := by
              conv_lhs => rw [← hSy]
              rw [map_sum]
              refine Finset.sum_eq_zero fun k hk => ?_
              rw [G.extInternal.on_pure (G.extInternal.homogeneous (k : ℤ) y) (-b),
                ite_eq_right (fun h : -b = (k : ℤ) => by
                  have hkj : k = j := by omega
                  subst hkj
                  exact hnot hk)]
            exact hb (by rw [hz, map_zero])
          exact Finset.mem_image.mpr ⟨j, hj, by omega⟩
        · exact (hb rfl).elim
      have hlhs :
          ∑ a ∈ (toFun x).val.coeff.support, ∑ b ∈ (toFun y).val.coeff.support,
            (if a + b = m then (toFun x).val.coeff a * (toFun y).val.coeff b else 0) =
          ∑ a ∈ Sx.image (fun i : ℕ => -(i : ℤ)),
            ∑ b ∈ Sy.image (fun j : ℕ => -(j : ℤ)),
              (if a + b = m then (toFun x).val.coeff a * (toFun y).val.coeff b else 0) := by
        rw [Finset.sum_subset hsubx (fun a _ ha => by
          refine Finset.sum_eq_zero fun b _ => ?_
          have h0 : (toFun x).val.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
          rw [h0, zero_mul, ite_self])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_subset hsuby (fun b _ hb => by
          have h0 : (toFun y).val.coeff b = 0 := Finsupp.notMem_support_iff.mp hb
          rw [h0, mul_zero, ite_self])]
      have hfinal :
          ∑ a ∈ Sx.image (fun i : ℕ => -(i : ℤ)),
            ∑ b ∈ Sy.image (fun j : ℕ => -(j : ℤ)),
              (if a + b = m then (toFun x).val.coeff a * (toFun y).val.coeff b else 0) =
          ∑ i ∈ Sx, ∑ j ∈ Sy,
            (if -m = (i : ℤ) + (j : ℤ) then
              φ (G.extInternal.proj (i : ℤ) x * G.extInternal.proj (j : ℤ) y)
            else 0) := by
        rw [Finset.sum_image (fun i _ j _ h => by omega)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : -(i : ℤ) + -(j : ℤ) = m ↔ -m = (i : ℤ) + (j : ℤ) := by omega
        by_cases hcond : -(i : ℤ) + -(j : ℤ) = m
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond),
            hcoeff x (-(i : ℤ)), hcoeff y (-(j : ℤ)),
            ite_eq_left (by omega : 0 ≤ -(-(i : ℤ))),
            ite_eq_left (by omega : 0 ≤ -(-(j : ℤ))), neg_neg, neg_neg, map_mul]
        · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h))]
      change _ = ∑ a ∈ (toFun x).val.coeff.support, ∑ b ∈ (toFun y).val.coeff.support,
        (if a + b = m then (toFun x).val.coeff a * (toFun y).val.coeff b else 0)
      rw [hlhs, hfinal]
      split_ifs with hm
      · rw [hmul_proj (-m), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      · symm
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        exact ite_eq_right (show ¬ (-m = (i : ℤ) + (j : ℤ)) by omega)
    map_zero' := by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      ext m
      rw [hcoeff 0 m]
      change (if 0 ≤ -m then φ (G.extInternal.proj (-m) 0) else 0) = 0
      simp
    map_add' := fun x y => by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      ext m
      rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        hcoeff (x + y) m, hcoeff x m, hcoeff y m]
      split_ifs <;> simp
    commutes' := fun c => by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      ext m
      rw [hcoeff (algebraMap K G.FirstExt c) m]
      have hc : algebraMap K G.FirstExt c ∈ G.extGrading.space 0 := G.extInternal.scalar c
      have halg : (algebraMap K G.tateRees c).val =
          AddMonoidAlgebra.single (0 : ℤ) (algebraMap K G.T c) := by
        rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul]
        change c • AddMonoidAlgebra.single (0 : ℤ) (1 : G.T) = _
        rw [AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
      rw [halg, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1m h2m h2m
      · subst h2m
        rw [neg_zero, G.extInternal.on_pure hc 0, ite_eq_left rfl, AlgEquiv.commutes]
      · rw [G.extInternal.on_pure hc (-m), ite_eq_right (by omega), map_zero]
      · omega
      · rfl }

theorem IsSplitting.toTateReesBase_coeff (hφ : IsSplitting G red φ) (x : G.FirstExt) (m : ℤ) :
    (hφ.toTateReesBase x).val.coeff m =
      if 0 ≤ -m then φ (G.extInternal.proj (-m) x) else 0 := by
  change (∑ i ∈ (extInternal_decompose_nat x).choose,
    AddMonoidAlgebra.single (-(i : ℤ)) (φ (G.extInternal.proj (i : ℤ) x))).coeff m = _
  rw [coeff_finset_sum]
  have hsum := (extInternal_decompose_nat x).choose_spec
  split_ifs with hm
  · let q := (-m).toNat
    have hqm : (q : ℤ) = -m := Int.toNat_of_nonneg hm
    have hmq : -(q : ℤ) = m := by omega
    by_cases hqS : q ∈ (extInternal_decompose_nat x).choose
    · rw [Finset.sum_eq_single q]
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left hmq, hqm]
      · intro i _ hiq
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
      · intro hnot
        exact (hnot hqS).elim
    · have hzero : G.extInternal.proj (-m) x = 0 := by
        conv_lhs => rw [← hsum]
        rw [map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [G.extInternal.on_pure (G.extInternal.homogeneous (i : ℤ) x) (-m),
          ite_eq_right (fun h : -m = (i : ℤ) => by
            have hiq : i = q := by omega
            subst hiq
            exact hqS hi)]
      rw [hzero, map_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (fun h : -(i : ℤ) = m => by
          have hiq : i = q := by omega
          subst hiq
          exact hqS hi)]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]

theorem IsSplitting.toTateReesBase_hom (hφ : IsSplitting G red φ) {q : ℕ} {x : G.FirstExt}
    (hx : x ∈ G.FirstExtq q) :
    hφ.toTateReesBase x = Family.liftTerm K G.F q (φ x) (hφ.mem_F hx) := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext m
  rw [hφ.toTateReesBase_coeff]
  change _ = (AddMonoidAlgebra.single (-(q : ℤ)) (φ x)).coeff m
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hxq : x ∈ G.extGrading.space (q : ℤ) := by
    simpa [AffineGroup.extGrading, AffineGroup.extDegree_nat] using hx
  split_ifs with h1 h2 h2
  · rw [← h2, neg_neg, G.extInternal.on_pure hxq (q : ℤ), ite_eq_left rfl]
  · rw [G.extInternal.on_pure hxq (-m), ite_eq_right (by omega), map_zero]
  · omega
  · rfl

/-- The `Polynomial K`-algebra structure on `Polynomial G.FirstExt` via `Polynomial.mapRingHom`. -/
@[instance_reducible]
def polyExtAlgebra (G : AffineGroup K A) : Algebra (Polynomial K) (Polynomial G.FirstExt) :=
  (Polynomial.mapRingHom (algebraMap K G.FirstExt)).toAlgebra

attribute [local instance] polyExtAlgebra

/-- The `Polynomial K`-algebra homomorphism `Polynomial G.FirstExt →ₐ[Polynomial K] G.tateRees`
sending `a ∈ G.FirstExtq q` to `φ(a) · t^{-q}` and `Polynomial.X` to `Family.t K G.F`
(`thm:relative`, `eq:constant`). -/
def IsSplitting.constantReesHom (hφ : IsSplitting G red φ) :
    Polynomial G.FirstExt →ₐ[Polynomial K] G.tateRees where
  toRingHom := Polynomial.eval₂RingHom hφ.toTateReesBase.toRingHom (Family.t K G.F)
  commutes' p := by
    change Polynomial.eval₂ hφ.toTateReesBase.toRingHom (Family.t K G.F)
      (p.map (algebraMap K G.FirstExt)) = algebraMap (Polynomial K) G.tateRees p
    rw [Polynomial.eval₂_map]
    have hcomp : hφ.toTateReesBase.toRingHom.comp (algebraMap K G.FirstExt) =
        algebraMap K G.tateRees :=
      RingHom.ext fun c => hφ.toTateReesBase.commutes c
    rw [hcomp]
    rfl

theorem IsSplitting.constantReesHom_C (hφ : IsSplitting G red φ) (x : G.FirstExt) :
    hφ.constantReesHom (Polynomial.C x) = hφ.toTateReesBase x :=
  Polynomial.eval₂_C _ _

theorem IsSplitting.constantReesHom_X (hφ : IsSplitting G red φ) :
    hφ.constantReesHom Polynomial.X = Family.t K G.F :=
  Polynomial.eval₂_X _ _

theorem IsSplitting.constantReesHom_C_hom (hφ : IsSplitting G red φ) {q : ℕ} {x : G.FirstExt}
    (hx : x ∈ G.FirstExtq q) :
    hφ.constantReesHom (Polynomial.C x) = Family.liftTerm K G.F q (φ x) (hφ.mem_F hx) := by
  rw [hφ.constantReesHom_C, hφ.toTateReesBase_hom hx]

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem t_pow_val (n : ℕ) :
    ((Family.t K G.F) ^ n).val = AddMonoidAlgebra.single (n : ℤ) (1 : G.T) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, Subalgebra.coe_mul, ih, Family.t, Increasing.parameter_val,
      AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_succ]

theorem IsSplitting.constantReesHom_monomial_hom (hφ : IsSplitting G red φ) (n q : ℕ)
    {x : G.FirstExt} (hx : x ∈ G.FirstExtq q) :
    (hφ.constantReesHom (Polynomial.monomial n x)).val =
      AddMonoidAlgebra.single ((n : ℤ) - (q : ℤ)) (φ x) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    hφ.constantReesHom_C_hom hx, hφ.constantReesHom_X, Subalgebra.coe_mul, t_pow_val]
  change AddMonoidAlgebra.single (-(q : ℤ)) (φ x) * AddMonoidAlgebra.single (n : ℤ) (1 : G.T) = _
  rw [AddMonoidAlgebra.single_mul_single, mul_one, neg_add_eq_sub]

private theorem subalgebra_coe_finset_sum {R A ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (S : Subalgebra R A) (s : Finset ι) (f : ι → S) :
    ((∑ i ∈ s, f i : S) : A) = ∑ i ∈ s, (f i : A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem coeff_mul_single_one (f : AddMonoidAlgebra G.T ℤ) (k m : ℤ) :
    (f * AddMonoidAlgebra.single k (1 : G.T)).coeff m = f.coeff (m - k) := by
  rw [AddMonoidAlgebra.coeff_mul]
  have hinner : ∀ m₁ r₁,
      ((AddMonoidAlgebra.single k (1 : G.T)).coeff.sum fun m₂ r₂ =>
        if m₁ + m₂ = m then r₁ * r₂ else 0) = if m₁ = m - k then r₁ else 0 := by
    intro m₁ r₁
    change (Finsupp.single k (1 : G.T)).sum (fun m₂ r₂ => if m₁ + m₂ = m then r₁ * r₂ else 0) = _
    rw [Finsupp.sum_single_index (by simp)]
    rw [mul_one]
    by_cases h : m₁ = m - k
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  simp_rw [hinner]
  rw [Finsupp.sum]
  by_cases hm : m - k ∈ f.coeff.support
  · rw [Finset.sum_eq_single (m - k)]
    · rw [ite_eq_left rfl]
    · intro a _ ha; exact ite_eq_right ha
    · intro hnot; exact (hnot hm).elim
  · rw [Finset.sum_eq_zero (fun a ha => ite_eq_right (fun h : a = m - k => hm (h ▸ ha)))]
    exact (Finsupp.notMem_support_iff.mp hm).symm

theorem IsSplitting.constantReesHom_injective (hφ : IsSplitting G red φ) :
    Function.Injective hφ.constantReesHom := by
  intro p₁ p₂ hp
  suffices h0 : ∀ p : Polynomial G.FirstExt, hφ.constantReesHom p = 0 → p = 0 by
    exact sub_eq_zero.mp (h0 (p₁ - p₂) (by rw [map_sub, hp, sub_self]))
  intro p hp
  ext n
  rw [Polynomial.coeff_zero]
  obtain ⟨S, hS⟩ := extInternal_decompose_nat (p.coeff n)
  rw [← hS]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hcoeff_zero : (hφ.constantReesHom p).val.coeff ((n : ℤ) - (q : ℤ)) = 0 := by
    rw [hp]
    rfl
  have hexpand : (hφ.constantReesHom p).val.coeff ((n : ℤ) - (q : ℤ)) =
      ∑ k ∈ p.support, φ (G.extInternal.proj ((k : ℤ) - ((n : ℤ) - (q : ℤ))) (p.coeff k)) := by
    conv_lhs => rw [p.as_sum_support]
    rw [map_sum, subalgebra_coe_finset_sum, coeff_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      hφ.constantReesHom_C, hφ.constantReesHom_X, Subalgebra.coe_mul, t_pow_val,
      coeff_mul_single_one, hφ.toTateReesBase_coeff]
    split_ifs with hnn
    · have heq : -((n : ℤ) - (q : ℤ) - (k : ℤ)) = (k : ℤ) - ((n : ℤ) - (q : ℤ)) := by ring
      rw [heq]
    · rw [extInternal_proj_neg _ (by omega), map_zero]
  have hsum_ext : ∑ k ∈ p.support,
      G.extInternal.proj ((k : ℤ) - ((n : ℤ) - (q : ℤ))) (p.coeff k) = 0 := by
    apply φ.injective
    rw [map_sum, map_zero, ← hexpand, hcoeff_zero]
  have hproj := congrArg (G.extInternal.proj (q : ℤ)) hsum_ext
  rw [map_zero, map_sum] at hproj
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n] at hproj
    · have h1 : ((n : ℤ) - ((n : ℤ) - (q : ℤ))) = (q : ℤ) := by ring
      rw [h1, G.extInternal.on_pure (G.extInternal.homogeneous (q : ℤ) (p.coeff n)) (q : ℤ),
        ite_eq_left rfl] at hproj
      exact hproj
    · intro k _ hkn
      rw [G.extInternal.on_pure (G.extInternal.homogeneous _ (p.coeff k)) (q : ℤ),
        ite_eq_right (by omega)]
    · intro hnot
      exact (hnot hn).elim
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]

theorem IsSplitting.constantReesHom_surjective (hφ : IsSplitting G red φ) :
    Function.Surjective hφ.constantReesHom := by
  intro y
  change y ∈ hφ.constantReesHom.range
  rw [← (Family.filtration K G.F).toIndexedAlgebra.total y]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  let a : G.T := y.val.coeff i
  have ha : a ∈ G.F (-i).toNat := y.property i
  let b : G.FirstExt := φ.symm a
  have hb : b ∈ extTail G (-i).toNat :=
    (hφ.mem_F_iff (-i).toNat b).mp (by rwa [φ.apply_symm_apply])
  obtain ⟨S, hS⟩ := extInternal_decompose_nat b
  refine ⟨∑ q ∈ S,
    if (-i).toNat ≤ q then
      Polynomial.monomial (i + (q : ℤ)).toNat (G.extInternal.proj (q : ℤ) b)
    else 0, ?_⟩
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext m
  rw [map_sum]
  change (∑ q ∈ S, hφ.constantReesHom (if (-i).toNat ≤ q then
      Polynomial.monomial (i + (q : ℤ)).toNat (G.extInternal.proj (q : ℤ) b) else 0)).val.coeff m =
      (AddMonoidAlgebra.single i a).coeff m
  rw [subalgebra_coe_finset_sum, coeff_finset_sum]
  have hsingle : ∀ q ∈ S,
      ((hφ.constantReesHom (if (-i).toNat ≤ q then
        Polynomial.monomial (i + (q : ℤ)).toNat (G.extInternal.proj (q : ℤ) b) else 0)).val).coeff m =
      if m = i then φ (G.extInternal.proj (q : ℤ) b) else 0 := by
    intro q _
    by_cases hq : (-i).toNat ≤ q
    · rw [ite_eq_left hq, hφ.constantReesHom_monomial_hom _ q (extInternal_proj_mem_FirstExtq q b),
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hdeg : ((i + (q : ℤ)).toNat : ℤ) - (q : ℤ) = i := by omega
      rw [hdeg]
      by_cases hm : i = m
      · rw [ite_eq_left hm, ite_eq_left hm.symm]
      · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm)]
    · rw [ite_eq_right hq]
      have hzero : G.extInternal.proj (q : ℤ) b = 0 := hb q (Nat.lt_of_not_le hq)
      rw [map_zero, hzero, map_zero, ite_self]
      rfl
  rw [Finset.sum_congr rfl hsingle, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : i = m
  · rw [ite_eq_left hm]
    simp only [ite_eq_left hm.symm, ← map_sum, hS]
    exact φ.apply_symm_apply a
  · rw [ite_eq_right hm]
    simp [Ne.symm hm]

/-- Theorem `thm:relative` (`eq:constant`): over **every** characteristic-two field `K`,
any multiplicative splitting `φ` induces an explicit `Polynomial K`-algebra isomorphism
`Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees` sending homogeneous `a ∈ G.FirstExtq q`
to `φ(a) · t^{-q}` and `Polynomial.X` to `t`. -/
def IsSplitting.constantReesEquiv (hφ : IsSplitting G red φ) :
    Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees :=
  AlgEquiv.ofBijective hφ.constantReesHom
    ⟨hφ.constantReesHom_injective, hφ.constantReesHom_surjective⟩

theorem IsSplitting.constantReesEquiv_C_hom (hφ : IsSplitting G red φ) {q : ℕ} {x : G.FirstExt}
    (hx : x ∈ G.FirstExtq q) :
    hφ.constantReesEquiv (Polynomial.C x) = Family.liftTerm K G.F q (φ x) (hφ.mem_F hx) :=
  hφ.constantReesHom_C_hom hx

theorem IsSplitting.constantReesEquiv_X (hφ : IsSplitting G red φ) :
    hφ.constantReesEquiv Polynomial.X = Family.t K G.F :=
  hφ.constantReesHom_X

/-! ### Scalar extension and descent of `IsSplitting` -/

section Descent

variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

/-- Scalar extension of a `K`-algebra equivalence `φ : G.FirstExt ≃ₐ[K] G.T` to `L / K`. -/
def extendSplitting (φ : G.FirstExt ≃ₐ[K] G.T) :
    (G.extendField L).FirstExt ≃ₐ[L] (G.extendField L).T :=
  (G.extendExt L).symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) φ).trans
    (G.extendT L))

theorem extendSplitting_scalar (φ : G.FirstExt ≃ₐ[K] G.T) (x : G.FirstExt) :
    extendSplitting L φ (G.scalarExt L x) = G.scalarT L (φ x) := by
  unfold extendSplitting
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  have h1 : (G.extendExt L).symm (G.scalarExt L x) = (1 : L) ⊗ₜ[K] x := by
    apply (G.extendExt L).injective
    rw [AlgEquiv.apply_symm_apply]
    exact ((G.scalarExt_extends L).equiv_one x).symm
  rw [h1]
  change (G.extendT L) ((1 : L) ⊗ₜ[K] φ x) = G.scalarT L (φ x)
  exact G.extendT_one L (φ x)

/-- Scalar extension preserves `IsSplitting`. -/
theorem IsSplitting.baseChange (hφ : IsSplitting G red φ) :
    IsSplitting (G.extendField L) (red.extendField L) (extendSplitting L φ) where
  equivariant := by
    apply rationalIso_of_equivariant
    intro R _ _ p g
    let : Algebra K R := Algebra.compHom R (algebraMap K L)
    let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hcomp : (((G.extendField L).tateAction.point p g).comp (extendSplitting L φ).toAlgHom).comp
        (G.extendExt L).toAlgHom =
        ((G.extendField L).extAction.point (p.comp (extendSplitting L φ).toAlgHom) g).comp
        (G.extendExt L).toAlgHom := by
      apply Algebra.TensorProduct.ext
      · ext
      · apply AlgHom.ext
        intro x
        change ((G.extendField L).tateAction.point p g)
            (extendSplitting L φ (G.extendExt L ((1 : L) ⊗ₜ[K] x))) =
          ((G.extendField L).extAction.point (p.comp (extendSplitting L φ).toAlgHom) g)
            (G.extendExt L ((1 : L) ⊗ₜ[K] x))
        have h1 : G.extendExt L ((1 : L) ⊗ₜ[K] x) = G.scalarExt L x :=
          (G.scalarExt_extends L).equiv_one x
        rw [h1, extendSplitting_scalar]
        have hL : ((G.extendField L).tateAction.point p g) (G.scalarT L (φ x)) =
            (G.tateAction.point ((G.scalarT_extends L).point p) (G.restrictPoint L R g)) (φ x) :=
          DFunLike.congr_fun (G.scalarT_point L p g) (φ x)
        have hR : ((G.extendField L).extAction.point (p.comp (extendSplitting L φ).toAlgHom) g)
            (G.scalarExt L x) =
            (G.extAction.point
              ((G.scalarExt_extends L).point (p.comp (extendSplitting L φ).toAlgHom))
              (G.restrictPoint L R g)) x :=
          DFunLike.congr_fun (G.scalarExt_point L (p.comp (extendSplitting L φ).toAlgHom) g) x
        have hpt : (G.scalarExt_extends L).point (p.comp (extendSplitting L φ).toAlgHom) =
            ((G.scalarT_extends L).point p).comp φ.toAlgHom := by
          apply AlgHom.ext
          intro a
          exact congrArg p (extendSplitting_scalar L φ a)
        rw [hL, hR, hpt]
        exact DFunLike.congr_fun
          (hφ.equivariant.forward ((G.scalarT_extends L).point p) (G.restrictPoint L R g)) x
    apply AlgHom.ext
    intro y
    obtain ⟨z, rfl⟩ := (G.extendExt L).surjective y
    exact DFunLike.congr_fun hcomp z
  lifts := by
    intro q y hy
    have hpart_deg : ∀ u : L →ₗ[K] K, (G.scalarExt_extends L).part u y ∈ G.FirstExtq q := by
      intro u
      obtain ⟨h, rfl⟩ := (G.extendField L).barExt.surjective y
      have hh : h ∈ (G.extendField L).Hq q := ((G.extendField L).barExt_mem_iff q h).mp hy
      rw [G.scalarExt_part L u h, G.barExt_mem_iff]
      obtain ⟨s, hs⟩ := (G.scalarBarH_extends L).expand h
      have hcomp : Bar.component L (G.extendField L).Aug q h = h := Bar.component_same hh
      have hpart_eq : (G.scalarBarH_extends L).part u h =
          ∑ k ∈ s, u (Scalar.basis K L k) •
            Bar.component K G.Aug q
              ((G.scalarBarH_extends L).part ((Scalar.basis K L).coord k) h) := by
        conv_lhs => rw [← hcomp, ← hs]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, G.scalarBarH_component L q, (G.scalarBarH_extends L).part_smul]
      rw [hpart_eq]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Bar.component_mem K G.Aug _ q)
    have hpart_phi : ∀ u : L →ₗ[K] K,
        (G.scalarT_extends L).part u (extendSplitting L φ y) =
          φ ((G.scalarExt_extends L).part u y) := fun u =>
      (G.scalarExt_extends L).part_natural (G.scalarT_extends L)
        φ.toAlgHom (extendSplitting L φ).toAlgHom (extendSplitting_scalar L φ) u y
    have hzF : extendSplitting L φ y ∈ (G.extendField L).F q := by
      rw [← G.scalarT_F L q, (G.scalarT_extends L).mem_map]
      intro u
      rw [hpart_phi u]
      exact hφ.mem_F (hpart_deg u)
    refine ⟨hzF, ?_⟩
    set z : (G.extendField L).T := extendSplitting L φ y
    obtain ⟨s, hs⟩ := (G.scalarT_extends L).expand z
    let x : Scalar.Idx K L → G.T := fun k =>
      (G.scalarT_extends L).part ((Scalar.basis K L).coord k) z
    have hxF : ∀ k, x k ∈ G.F q := fun k => by
      dsimp only [x, z]
      rw [hpart_phi]
      exact hφ.mem_F (hpart_deg _)
    have hxFL : ∀ k, G.scalarT L (x k) ∈ (G.extendField L).F q := fun k => by
      rw [← G.scalarT_F L q]
      exact Ideal.mem_map_of_mem _ (hxF k)
    have hterm_zero : ∀ ht : (0 : (G.extendField L).T) ∈ (G.extendField L).orderAt (q : ℤ),
        (G.extendField L).orderTerm (q : ℤ) 0 ht = 0 := fun ht =>
      ((G.extendField L).orderTerm_zero_iff (q : ℤ) 0 ht).mpr (Ideal.zero_mem _)
    have hterm_add : ∀ {a b : (G.extendField L).T}
        (ha : a ∈ (G.extendField L).F q) (hb : b ∈ (G.extendField L).F q)
        (hab : a + b ∈ (G.extendField L).F q),
        (G.extendField L).orderTerm (q : ℤ) (a + b) (((G.extendField L).orderAt_nat q).symm ▸ hab) =
        (G.extendField L).orderTerm (q : ℤ) a (((G.extendField L).orderAt_nat q).symm ▸ ha) +
        (G.extendField L).orderTerm (q : ℤ) b (((G.extendField L).orderAt_nat q).symm ▸ hb) := by
      intro a b ha hb hab
      apply (G.extendField L).orderSumEquiv.injective
      rw [map_add, (G.extendField L).orderSumEquiv_nat q (a + b) hab,
        (G.extendField L).orderSumEquiv_nat q a ha,
        (G.extendField L).orderSumEquiv_nat q b hb]
      exact (Symbol.term_add (G.extendField L).F ha hb).symm
    have hterm_smul : ∀ (c : L) {a : (G.extendField L).T}
        (ha : a ∈ (G.extendField L).F q) (hca : c • a ∈ (G.extendField L).F q),
        (G.extendField L).orderTerm (q : ℤ) (c • a) (((G.extendField L).orderAt_nat q).symm ▸ hca) =
        c • (G.extendField L).orderTerm (q : ℤ) a (((G.extendField L).orderAt_nat q).symm ▸ ha) := by
      intro c a ha hca
      apply (G.extendField L).orderSumEquiv.injective
      rw [map_smul, (G.extendField L).orderSumEquiv_nat q (c • a) hca,
        (G.extendField L).orderSumEquiv_nat q a ha]
      exact (Symbol.term_smul ha c hca).symm
    have hterm_sum : ∀ (t : Finset (Scalar.Idx K L))
        (ht : (∑ k ∈ t, Scalar.basis K L k • G.scalarT L (x k)) ∈ (G.extendField L).F q),
        (G.extendField L).orderTerm (q : ℤ)
          (∑ k ∈ t, Scalar.basis K L k • G.scalarT L (x k))
          (((G.extendField L).orderAt_nat q).symm ▸ ht) =
        ∑ k ∈ t, Scalar.basis K L k •
          G.scalarOrderSum L (G.orderTerm (q : ℤ) (x k) ((G.orderAt_nat q).symm ▸ hxF k)) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro ht
        exact ((G.extendField L).orderTerm_congr Finset.sum_empty).trans
          ((hterm_zero (Ideal.zero_mem _)).trans Finset.sum_empty.symm)
      | @insert k t hk ih =>
        intro ht
        have hk_mem : Scalar.basis K L k • G.scalarT L (x k) ∈ (G.extendField L).F q := by
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ (hxFL k)
        have ht_mem : (∑ j ∈ t, Scalar.basis K L j • G.scalarT L (x j)) ∈ (G.extendField L).F q :=
          Ideal.sum_mem _ fun j _ => by
            rw [Algebra.smul_def]
            exact Ideal.mul_mem_left _ _ (hxFL j)
        refine ((G.extendField L).orderTerm_congr
          (hy := ((G.extendField L).orderAt_nat q).symm ▸ Ideal.add_mem _ hk_mem ht_mem)
          (Finset.sum_insert hk)).trans ?_
        rw [hterm_add hk_mem ht_mem (Ideal.add_mem _ hk_mem ht_mem),
          hterm_smul (Scalar.basis K L k) (hxFL k) hk_mem,
          ← G.scalarOrderSum_term L (q : ℤ) (x k) ((G.orderAt_nat q).symm ▸ hxF k),
          ih ht_mem, Finset.sum_insert hk]
    have hterm_z : (G.extendField L).orderTerm (q : ℤ) z
        (((G.extendField L).orderAt_nat q).symm ▸ hzF) =
        ∑ k ∈ s, Scalar.basis K L k •
          G.scalarOrderSum L (G.orderTerm (q : ℤ) (x k) ((G.orderAt_nat q).symm ▸ hxF k)) := by
      have hsF : (∑ k ∈ s, Scalar.basis K L k • G.scalarT L (x k)) ∈ (G.extendField L).F q :=
        hs.symm ▸ hzF
      exact ((G.extendField L).orderTerm_congr hs.symm).trans (hterm_sum s hsF)
    apply (G.scalarExt_extends L).part_separates
    intro u
    have hnat_sym : (G.scalarExt_extends L).part u
        ((Direct.maps (red.extendField L)).symbol
          ((G.extendField L).orderTerm (q : ℤ) z
            (((G.extendField L).orderAt_nat q).symm ▸ hzF))) =
        (Direct.maps red).symbol
          ((G.scalarOrderSum_extends L).part u
            ((G.extendField L).orderTerm (q : ℤ) z
              (((G.extendField L).orderAt_nat q).symm ▸ hzF))) :=
      (G.scalarOrderSum_extends L).part_natural (G.scalarExt_extends L)
        red.orderSumSymbol.toAlgHom (red.extendField L).orderSumSymbol.toAlgHom
        (red.orderSumSymbol_scalar L) u _
    rw [hnat_sym, hterm_z, map_sum, map_sum]
    apply φ.injective
    rw [map_sum, ← hpart_phi u]
    change ∑ k ∈ s, φ ((Direct.maps red).symbol
        ((G.scalarOrderSum_extends L).part u
          (Scalar.basis K L k •
            G.scalarOrderSum L (G.orderTerm (q : ℤ) (x k) ((G.orderAt_nat q).symm ▸ hxF k))))) =
      (G.scalarT_extends L).part u z
    conv_rhs => rw [← hs, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(G.scalarOrderSum_extends L).part_smul, (G.scalarT_extends L).part_smul,
      map_smul, map_smul]
    congr 1
    have hsym_k : (Direct.maps red).symbol
        (G.orderTerm (q : ℤ) (x k) ((G.orderAt_nat q).symm ▸ hxF k)) =
        (G.scalarExt_extends L).part ((Scalar.basis K L).coord k) y := by
      have hxk : x k = φ ((G.scalarExt_extends L).part ((Scalar.basis K L).coord k) y) :=
        hpart_phi ((Scalar.basis K L).coord k)
      have hcongr := G.orderTerm_congr (hx := ((G.orderAt_nat q).symm ▸ hxF k))
        (hy := ((G.orderAt_nat q).symm ▸ hφ.mem_F (hpart_deg _))) hxk
      rw [hcongr]
      exact hφ.symbol_apply (hpart_deg _)
    rw [hsym_k, ← hpart_phi]

/-- Uniqueness of `IsSplitting` descends along any field extension `L / K`. -/
theorem IsSplitting.unique_of_extend
    (huniq : ∀ φ₁ φ₂, IsSplitting (G.extendField L) (red.extendField L) φ₁ →
      IsSplitting (G.extendField L) (red.extendField L) φ₂ → φ₁ = φ₂)
    {φ₁ φ₂ : G.FirstExt ≃ₐ[K] G.T}
    (h₁ : IsSplitting G red φ₁) (h₂ : IsSplitting G red φ₂) : φ₁ = φ₂ := by
  have heq : extendSplitting L φ₁ = extendSplitting L φ₂ :=
    huniq _ _ (h₁.baseChange L) (h₂.baseChange L)
  apply AlgEquiv.ext
  intro x
  apply (G.scalarT_extends L).injective
  rw [← extendSplitting_scalar L φ₁, ← extendSplitting_scalar L φ₂, heq]

/-- Descent of a splitting `φL` from an extension `L / K` to `K` once `φL` maps `G.FirstExt`
into `G.T` (e.g. for a split model or via Galois descent). -/
theorem IsSplitting.descend
    {φL : (G.extendField L).FirstExt ≃ₐ[L] (G.extendField L).T}
    (hφL : IsSplitting (G.extendField L) (red.extendField L) φL)
    (himg : ∀ x : G.FirstExt, ∃ y : G.T, G.scalarT L y = φL (G.scalarExt L x)) :
    ∃ φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ ∧
      ∀ x : G.FirstExt, G.scalarT L (φ x) = φL (G.scalarExt L x) := by
  obtain ⟨φ, hφ_eq⟩ := (G.scalarExt_extends L).descend (G.scalarT_extends L) φL himg
  refine ⟨φ, ⟨?_, ?_⟩, hφ_eq⟩
  · apply rationalIso_of_equivariant
    apply AlgebraAction.equivariant_action.mpr
    intro w x
    obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
    let v : (G.extendField L).Dual :=
      AffineGroup.Dual.ofLin (G.extendField L)
        ((TensorProduct.AlgebraTensorModule.rid K L L).toLinearMap.comp (w.lin.baseChange L))
    have hlow : G.lowerDual L u v = w := by
      apply Dual.ext
      intro a
      rw [G.lowerDual_apply L u v a]
      change u ((TensorProduct.AlgebraTensorModule.rid K L L)
        ((w.lin.baseChange L) ((1 : L) ⊗ₜ[K] a))) = w.lin a
      rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
        map_smul, hu, smul_eq_mul, mul_one]
    have hrep : (G.extendField L).tateAction.rep.action v (φL (G.scalarExt L x)) =
        φL ((G.extendField L).extAction.rep.action v (G.scalarExt L x)) :=
      AlgebraAction.Equivariant.on_rep hφL.equivariant.forward v (G.scalarExt L x)
    change (G.tateAction.rep.action w) (φ x) = φ ((G.extAction.rep.action w) x)
    rw [← hlow, ← G.scalarT_action L u v (φ x), ← G.scalarExt_action L u v x, hφ_eq x, hrep]
    exact (G.scalarExt_extends L).part_natural (G.scalarT_extends L)
      φ.toAlgHom φL.toAlgHom (fun a => (hφ_eq a).symm) u _
  · intro q x hx
    have hxL : G.scalarExt L x ∈ (G.extendField L).FirstExtq q := by
      obtain ⟨b, rfl⟩ := G.barExt.surjective x
      rw [G.scalarExt_bar, AffineGroup.barExt_mem_iff]
      exact G.scalarBarH_degree L ((G.barExt_mem_iff q b).mp hx)
    obtain ⟨hFL, hsymL⟩ := hφL.lifts q (G.scalarExt L x) hxL
    have hFx : φ x ∈ G.F q := by
      apply (G.scalarT_extends L).map_mem_iff.mp
      rw [G.scalarT_F L q, hφ_eq x]
      exact hFL
    refine ⟨hFx, ?_⟩
    apply (G.scalarExt_extends L).injective
    change G.scalarExt L (red.orderSumSymbol _) = G.scalarExt L x
    rw [← red.orderSumSymbol_scalar L]
    have hterm : G.scalarOrderSum L (G.orderTerm (q : ℤ) (φ x) ((G.orderAt_nat q).symm ▸ hFx)) =
        (G.extendField L).orderTerm (q : ℤ) (φL (G.scalarExt L x))
          (((G.extendField L).orderAt_nat q).symm ▸ hFL) := by
      rw [G.scalarOrderSum_term L (q : ℤ) (φ x) ((G.orderAt_nat q).symm ▸ hFx)]
      exact (G.extendField L).orderTerm_congr (hφ_eq x)
    rw [hterm]
    exact hsymL

end Descent
end Properties
end
end CharTwo.Extension.ConstantRees

#print axioms CharTwo.Extension.ConstantRees.IsSplitting.mem_F_iff
#print axioms CharTwo.Extension.ConstantRees.IsSplitting.constantReesEquiv
#print axioms CharTwo.Extension.ConstantRees.IsSplitting.baseChange
#print axioms CharTwo.Extension.ConstantRees.IsSplitting.unique_of_extend
#print axioms CharTwo.Extension.ConstantRees.IsSplitting.descend
