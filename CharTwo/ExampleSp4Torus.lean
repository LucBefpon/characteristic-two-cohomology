import CharTwo.ExampleSp4Lie
import CharTwo.VertexTorusTransport
import CharTwo.SymbolSolvableFlag

/-!
# Diagonal maximal torus and triangular Borel subgroups of `Sp₄`

We construct the rank-2 diagonal torus `diag(t₀, t₀⁻¹, t₁, t₁⁻¹)` in `Sp₄`,
prove its maximality over any infinite field, and define the opposite
triangular subgroups `upperSubgroup` (`B_A⁺`, stabilizing `k e₁ ⊂ ⟨e₁, e₂⟩`)
and `lowerSubgroup` (`B_A⁻`, stabilizing `k f₁ ⊂ ⟨f₁, f₂⟩`), corresponding to
the basis ordering `(0, 2, 3, 1)`. We prove closedness, solvability,
connectedness (via the explicit 4-parameter unipotent polynomial chart `𝔸⁴`),
and `upperSubgroup ⊓ lowerSubgroup = stdTorus`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup CharTwo.Lattice Polynomial

/-- Ordering rank of the basis `(e₁, e₂, f₂, f₁) = (0, 2, 3, 1)` for the standard Borel `B_A⁺`. -/
def ord : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 2

theorem ord_swap_lt {i j : Fin 4} : ord (swap i) < ord (swap j) ↔ ord j < ord i := by
  fin_cases i <;> fin_cases j <;> decide

variable (K : Type) [Field K]

def diagMat (t : TorusPoints K 2) : Mat K :=
  ⟨Matrix.diagonal ![(t 0 : K), (((t 0)⁻¹ : Kˣ) : K), (t 1 : K), (((t 1)⁻¹ : Kˣ) : K)], by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [J]⟩

theorem diagMat_apply (t : TorusPoints K 2) (i j : Fin 4) :
    (diagMat K t).val i j =
      if i = j then
        ![(t 0 : K), (((t 0)⁻¹ : Kˣ) : K), (t 1 : K), (((t 1)⁻¹ : Kˣ) : K)] i
      else 0 :=
  Matrix.diagonal_apply _ i j

def diagHom : TorusPoints K 2 →* Mat K where
  toFun := diagMat K
  map_one' := by
    apply Mat.ext; intro i j
    rw [diagMat_apply]
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    apply Mat.ext; intro i j
    rw [diagMat_apply, Mat.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [diagMat_apply, mul_comm]

private theorem diag_mem_range_iff_aux (g : (group K).Point K) :
    g ∈ (((points K K).symm.toMonoidHom.comp (diagHom K)).range) ↔
      ∀ i j : Fin 4, i ≠ j → (points K K g).val i j = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ i j hij
    change (points K K ((points K K).symm (diagMat K t))).val i j = 0
    rw [MulEquiv.apply_symm_apply, diagMat_apply, ite_eq_right hij]
  · intro hoff
    have h01 : (points K K g).val 0 0 * (points K K g).val 1 1 = 1 := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 0 1) (points K K g).prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J,
        hoff 0 1 (by decide), hoff 1 0 (by decide), hoff 2 0 (by decide), hoff 3 0 (by decide),
        hoff 2 1 (by decide), hoff 3 1 (by decide)] at h
      simpa using h
    have h23 : (points K K g).val 2 2 * (points K K g).val 3 3 = 1 := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 2 3) (points K K g).prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J,
        hoff 0 2 (by decide), hoff 1 2 (by decide), hoff 3 2 (by decide), hoff 0 3 (by decide),
        hoff 1 3 (by decide), hoff 2 3 (by decide)] at h
      simpa using h
    have h0 : (points K K g).val 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at h01; exact zero_ne_one h01
    have h2 : (points K K g).val 2 2 ≠ 0 := fun h => by rw [h, zero_mul] at h23; exact zero_ne_one h23
    let t : TorusPoints K 2 := ![Units.mk0 _ h0, Units.mk0 _ h2]
    refine ⟨t, (points K K).injective ?_⟩
    rw [show (points K K) (((points K K).symm.toMonoidHom.comp (diagHom K)) t) = diagMat K t from
      MulEquiv.apply_symm_apply _ _]
    apply Mat.ext; intro i j
    rw [diagMat_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      fin_cases i
      · rfl
      · change (((Units.mk0 _ h0)⁻¹ : Kˣ) : K) = (points K K g).val 1 1
        rw [Units.val_inv_eq_inv_val]
        exact inv_eq_of_mul_eq_one_right h01
      · rfl
      · change (((Units.mk0 _ h2)⁻¹ : Kˣ) : K) = (points K K g).val 3 3
        rw [Units.val_inv_eq_inv_val]
        exact inv_eq_of_mul_eq_one_right h23
    · rw [ite_eq_right hij, hoff i j hij]

private theorem eval_poly_diag (p : Poly K) :
    ∃ (S : Finset (Lattice 2)) (c : Lattice 2 → K),
      ∀ t : TorusPoints K 2,
        ((points K K).symm (diagMat K t)).eval (quotient K p) =
          ∑ m ∈ S, c m * (character m t : K) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    by_cases hoff : ∃ i j : Fin 4, i ≠ j ∧ d (i, j) ≠ 0
    · refine ⟨∅, fun _ => 0, fun t => ?_⟩
      rw [Finset.sum_empty]
      change MvPolynomial.aeval (fun p : Index => (diagMat K t).val p.1 p.2)
        (MvPolynomial.monomial d r) = 0
      rw [MvPolynomial.aeval_monomial]
      obtain ⟨i, j, hij, hne⟩ := hoff
      have h0 : ((diagMat K t).val i j) ^ d (i, j) = 0 := by
        rw [diagMat_apply, ite_eq_right hij, zero_pow hne]
      have hmem : (i, j) ∈ d.support := Finsupp.mem_support_iff.mpr hne
      rw [Finsupp.prod, Finset.prod_eq_zero hmem h0, mul_zero]
    · push Not at hoff
      let m : Lattice 2 :=
        ![(d (0, 0) : ℤ) - (d (1, 1) : ℤ), (d (2, 2) : ℤ) - (d (3, 3) : ℤ)]
      refine ⟨{m}, fun _ => r, fun t => ?_⟩
      rw [Finset.sum_singleton]
      change MvPolynomial.aeval (fun p : Index => (diagMat K t).val p.1 p.2)
        (MvPolynomial.monomial d r) = _
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self_apply]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · have hprod : ∏ p : Fin 4 × Fin 4, (diagMat K t).val p.1 p.2 ^ d p =
            (t 0 : K) ^ d (0, 0) * (((t 0)⁻¹ : Kˣ) : K) ^ d (1, 1) *
            (t 1 : K) ^ d (2, 2) * (((t 1)⁻¹ : Kˣ) : K) ^ d (3, 3) := by
          rw [Fintype.prod_prod_type]
          simp only [Fin.prod_univ_four, diagMat_apply,
            hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 0 3 (by decide),
            hoff 1 0 (by decide), hoff 1 2 (by decide), hoff 1 3 (by decide),
            hoff 2 0 (by decide), hoff 2 1 (by decide), hoff 2 3 (by decide),
            hoff 3 0 (by decide), hoff 3 1 (by decide), hoff 3 2 (by decide),
            pow_zero, mul_one, one_mul, ite_true]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, mul_assoc]
          rfl
        rw [hprod, character, Fin.prod_univ_two, Units.val_mul]
        have hcast :
            t 0 ^ d (0, 0) * (t 0)⁻¹ ^ d (1, 1) * t 1 ^ d (2, 2) * (t 1)⁻¹ ^ d (3, 3) =
              t 0 ^ ((d (0, 0) : ℤ) - (d (1, 1) : ℤ)) *
                t 1 ^ ((d (2, 2) : ℤ) - (d (3, 3) : ℤ)) := by
          simp only [zpow_sub, zpow_natCast, inv_pow]
          rw [mul_assoc (t 0 ^ d (0, 0) * (t 0 ^ d (1, 1))⁻¹)]
        have hval := congrArg (fun u : Kˣ => (u : K)) hcast
        simpa [Units.val_mul, Units.val_pow_eq_pow_val, m] using hval
      · intro _ _; rw [pow_zero]
  | add p q hp hq =>
    obtain ⟨S₁, c₁, h₁⟩ := hp
    obtain ⟨S₂, c₂, h₂⟩ := hq
    refine ⟨S₁ ∪ S₂, fun m => (if m ∈ S₁ then c₁ m else 0) + (if m ∈ S₂ then c₂ m else 0),
      fun t => ?_⟩
    rw [map_add, map_add, h₁ t, h₂ t]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_mem]
    rw [Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

def stdTorus : (group K).Torus 2 where
  τ := (points K K).symm.toMonoidHom.comp (diagHom K)
  closed := by
    intro g hg
    have hnot : ¬ ∀ i j : Fin 4, i ≠ j → (points K K g).val i j = 0 :=
      mt (diag_mem_range_iff_aux K g).mpr hg
    push Not at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    refine ⟨fun x => x.eval (entry K i j), ⟨1, fun _ => entry K i j, fun _ => 1, fun _ => by simp⟩,
      hne, fun x hx => (diag_mem_range_iff_aux K x).mp hx i j hij⟩
  regular a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) a
    exact eval_poly_diag K p
  coordinates i := by
    fin_cases i
    · refine ⟨entry K 0 0, fun t => ?_⟩
      change ((points K K).symm (diagMat K t)).eval (entry K 0 0) = (t 0 : K)
      rw [points_symm_eval, diagMat_apply]; simp
    · refine ⟨entry K 2 2, fun t => ?_⟩
      change ((points K K).symm (diagMat K t)).eval (entry K 2 2) = (t 1 : K)
      rw [points_symm_eval, diagMat_apply]; simp

theorem mem_stdTorus_iff (g : (group K).Point K) :
    g ∈ (stdTorus K).τ.range ↔ ∀ i j : Fin 4, i ≠ j → (points K K g).val i j = 0 :=
  diag_mem_range_iff_aux K g

theorem stdTorus_apply (t : TorusPoints K 2) (i j : Fin 4) :
    (points K K ((stdTorus K).τ t)).val i j = (diagMat K t).val i j := by
  change (points K K ((points K K).symm (diagMat K t))).val i j = _
  rw [MulEquiv.apply_symm_apply]

theorem stdTorus_maximal [Infinite K] : (stdTorus K).Maximal := by
  intro l S hle
  apply le_antisymm _ hle
  intro g hg
  rw [mem_stdTorus_iff]
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have ha1 : a ≠ 1 := fun h => ha (by simp [h])
  have ham1 : a ≠ -1 := fun h => ha (by simp [h])
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({0, 1, -1, a, a⁻¹} : Finset K)
  have hb0 : b ≠ 0 := fun h => hb (by simp [h])
  have hb1 : b ≠ 1 := fun h => hb (by simp [h])
  have hbm1 : b ≠ -1 := fun h => hb (by simp [h])
  have hba : b ≠ a := fun h => hb (by simp [h])
  have hbai : b ≠ a⁻¹ := fun h => hb (by simp [h])
  let ua : Kˣ := Units.mk0 a ha0
  let ub : Kˣ := Units.mk0 b hb0
  let t : TorusPoints K 2 := ![ua, ub]
  have hcomm : diagMat K t * points K K g = points K K g * diagMat K t := by
    obtain ⟨s₁, hs₁⟩ := hle ⟨t, rfl⟩
    obtain ⟨s₂, hs₂⟩ := hg
    have hc : (stdTorus K).τ t * g = g * (stdTorus K).τ t := by
      rw [← hs₁, ← hs₂, ← map_mul, ← map_mul, mul_comm s₁ s₂]
    have h := congrArg (points K K) hc
    rw [map_mul, map_mul] at h
    have ht' : points K K ((stdTorus K).τ t) = diagMat K t :=
      Mat.ext (stdTorus_apply K t)
    rwa [ht'] at h
  have hne_a : a ≠ a⁻¹ := fun h => by
    have hsq : a * a = 1 := by rw [← mul_inv_cancel₀ ha0, ← h]
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1
    · exact ha1 h1
    · exact ham1 h1
  have hne_b : b ≠ b⁻¹ := fun h => by
    have hsq : b * b = 1 := by rw [← mul_inv_cancel₀ hb0, ← h]
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1
    · exact hb1 h1
    · exact hbm1 h1
  have hdiff (i j : Fin 4) (hij : i ≠ j) : (diagMat K t).val i i ≠ (diagMat K t).val j j := by
    have haib : a⁻¹ ≠ b := hbai.symm
    have hbia : b⁻¹ ≠ a := fun h => hbai (by rw [← h, inv_inv])
    have haibi : a⁻¹ ≠ b⁻¹ := fun h => hba (by have := congrArg Inv.inv h; simpa using this.symm)
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [diagMat_apply, t, ua, ub, hne_a, hne_a.symm, hne_b,
        hne_b.symm, hba, hba.symm, hbai, haib, hbia, hbia.symm, haibi, haibi.symm]
  intro i j hij
  have he := congrArg (fun M : Mat K => M.val i j) hcomm
  rw [Mat.mul_apply, Mat.mul_apply] at he
  have hl : (diagMat K t).val i i * (points K K g).val i j =
      (points K K g).val i j * (diagMat K t).val j j := by
    fin_cases i <;> fin_cases j <;> simp [diagMat_apply] at he ⊢ <;> exact he
  have hz : ((diagMat K t).val i i - (diagMat K t).val j j) * (points K K g).val i j = 0 := by
    rw [sub_mul, hl, mul_comm, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hdiff i j hij))

/-! ## Opposite triangular subgroups `upperSubgroup` (`B_A⁺`) and `lowerSubgroup` (`B_A⁻`) -/

def upperSubgroup : Subgroup ((group K).Point K) where
  carrier := {g | ∀ i j : Fin 4, ord j < ord i → (points K K g).val i j = 0}
  one_mem' i j h := by
    rw [map_one, Mat.coe_one, Matrix.one_apply, ite_eq_right]
    intro he; subst he; exact lt_irrefl _ h
  mul_mem' {x y} hx hy i j hij := by
    rw [map_mul, Mat.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge (ord k) (ord i) with hki | hik
    · rw [hx i k hki, zero_mul]
    · rw [hy k j (lt_of_lt_of_le hij hik), mul_zero]
  inv_mem' {x} hx i j hij := by
    rw [map_inv, Mat.coe_inv]
    have hmul : (-J K * (points K K x).val.transpose * J K) i j =
        -(J K i (swap i) * ((points K K x).val (swap j) (swap i) * J K (swap j) j)) := by
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
      congr 1
      rw [Finset.sum_eq_single (swap j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (swap i)]
        · rw [Matrix.transpose_apply, mul_assoc]
        · intro k _ hki
          have hz : J K i k = 0 := by fin_cases i <;> fin_cases k <;> simp_all [J, swap]
          rw [hz, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hkj
        have hz : J K k j = 0 := by fin_cases j <;> fin_cases k <;> simp_all [J, swap]
        rw [hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul, hx (swap j) (swap i) (ord_swap_lt.mpr hij), zero_mul, mul_zero, neg_zero]

def lowerSubgroup : Subgroup ((group K).Point K) where
  carrier := {g | ∀ i j : Fin 4, ord i < ord j → (points K K g).val i j = 0}
  one_mem' i j h := by
    rw [map_one, Mat.coe_one, Matrix.one_apply, ite_eq_right]
    intro he; subst he; exact lt_irrefl _ h
  mul_mem' {x y} hx hy i j hij := by
    rw [map_mul, Mat.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge (ord i) (ord k) with hik | hki
    · rw [hx i k hik, zero_mul]
    · rw [hy k j (lt_of_le_of_lt hki hij), mul_zero]
  inv_mem' {x} hx i j hij := by
    rw [map_inv, Mat.coe_inv]
    have hmul : (-J K * (points K K x).val.transpose * J K) i j =
        -(J K i (swap i) * ((points K K x).val (swap j) (swap i) * J K (swap j) j)) := by
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
      congr 1
      rw [Finset.sum_eq_single (swap j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (swap i)]
        · rw [Matrix.transpose_apply, mul_assoc]
        · intro k _ hki
          have hz : J K i k = 0 := by fin_cases i <;> fin_cases k <;> simp_all [J, swap]
          rw [hz, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hkj
        have hz : J K k j = 0 := by fin_cases j <;> fin_cases k <;> simp_all [J, swap]
        rw [hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul, hx (swap j) (swap i) (ord_swap_lt.mpr hij), zero_mul, mul_zero, neg_zero]

theorem torus_le_upper : (stdTorus K).τ.range ≤ upperSubgroup K := by
  rintro _ ⟨t, rfl⟩ i j hij
  rw [stdTorus_apply, diagMat_apply, ite_eq_right]
  intro he; subst he; exact lt_irrefl _ hij

theorem upper_inf_lower : upperSubgroup K ⊓ lowerSubgroup K = (stdTorus K).τ.range := by
  ext g
  rw [Subgroup.mem_inf, mem_stdTorus_iff]
  constructor
  · rintro ⟨hu, hl⟩ i j hij
    rcases lt_trichotomy (ord i) (ord j) with hlt | heq | hgt
    · exact hl i j hlt
    · exfalso; exact hij (by fin_cases i <;> fin_cases j <;> simp_all [ord])
    · exact hu i j hgt
  · intro h
    exact ⟨fun i j hij => h i j (fun he => by subst he; exact lt_irrefl _ hij),
           fun i j hij => h i j (fun he => by subst he; exact lt_irrefl _ hij)⟩

theorem upper_closed : (group K).Closed (upperSubgroup K : Set ((group K).Point K)) := by
  intro g hg
  have hnot : ¬ ∀ i j : Fin 4, ord j < ord i → (points K K g).val i j = 0 := hg
  push Not at hnot
  obtain ⟨i, j, hij, hne⟩ := hnot
  exact ⟨fun x => x.eval (entry K i j), ⟨1, fun _ => entry K i j, fun _ => 1, fun _ => by simp⟩,
    hne, fun x hx => hx i j hij⟩

theorem upper_solvable : Group.IsSolvable (upperSubgroup K) := by
  let π : Symbol.Action K (upperSubgroup K) (Fin 4 → K) :=
    { toFun := fun g => (points K K g.val).val.mulVecLin
      map_one' := by
        apply LinearMap.ext; intro v; ext i
        change ((points K K 1).val.mulVec v) i = v i
        rw [map_one]; simp
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v; ext i
        change ((points K K (g.val * h.val)).val.mulVec v) i =
          ((points K K g.val).val.mulVec ((points K K h.val).val.mulVec v)) i
        rw [map_mul, Mat.coe_mul, Matrix.mulVec_mulVec] }
  let W : ℕ → Submodule K (Fin 4 → K)
    | 0 => ⊤
    | 1 => { carrier := {v | v 1 = 0}
             zero_mem' := rfl
             add_mem' := fun {a b} ha hb => by
               change a 1 + b 1 = 0; change a 1 = 0 at ha; change b 1 = 0 at hb; rw [ha, hb, add_zero]
             smul_mem' := fun c {a} ha => by
               change c * a 1 = 0; change a 1 = 0 at ha; rw [ha, mul_zero] }
    | 2 => { carrier := {v | v 1 = 0 ∧ v 3 = 0}
             zero_mem' := ⟨rfl, rfl⟩
             add_mem' := fun {a b} ha hb =>
               ⟨by change a 1 + b 1 = 0; rw [ha.1, hb.1, add_zero],
                by change a 3 + b 3 = 0; rw [ha.2, hb.2, add_zero]⟩
             smul_mem' := fun c {a} ha =>
               ⟨by change c * a 1 = 0; rw [ha.1, mul_zero],
                by change c * a 3 = 0; rw [ha.2, mul_zero]⟩ }
    | 3 => { carrier := {v | v 1 = 0 ∧ v 3 = 0 ∧ v 2 = 0}
             zero_mem' := ⟨rfl, rfl, rfl⟩
             add_mem' := fun {a b} ha hb =>
               ⟨by change a 1 + b 1 = 0; rw [ha.1, hb.1, add_zero],
                by change a 3 + b 3 = 0; rw [ha.2.1, hb.2.1, add_zero],
                by change a 2 + b 2 = 0; rw [ha.2.2, hb.2.2, add_zero]⟩
             smul_mem' := fun c {a} ha =>
               ⟨by change c * a 1 = 0; rw [ha.1, mul_zero],
                by change c * a 3 = 0; rw [ha.2.1, mul_zero],
                by change c * a 2 = 0; rw [ha.2.2, mul_zero]⟩ }
    | _ + 4 => ⊥
  have hchain : Symbol.Chain π W 4 := by
    refine ⟨?_, ?_, rfl, ?_⟩
    · intro k g v hv
      match k with
      | 0 => exact Submodule.mem_top
      | 1 =>
        change ∑ j : Fin 4, (points K K g.val).val 1 j * v j = 0
        rw [Fin.sum_univ_four, g.prop 1 0 (by decide), g.prop 1 2 (by decide),
          g.prop 1 3 (by decide), hv]; ring
      | 2 =>
        refine ⟨?_, ?_⟩
        · change ∑ j : Fin 4, (points K K g.val).val 1 j * v j = 0
          rw [Fin.sum_univ_four, g.prop 1 0 (by decide), g.prop 1 2 (by decide),
            g.prop 1 3 (by decide), hv.1]; ring
        · change ∑ j : Fin 4, (points K K g.val).val 3 j * v j = 0
          rw [Fin.sum_univ_four, g.prop 3 0 (by decide), g.prop 3 2 (by decide),
            hv.1, hv.2]; ring
      | 3 =>
        refine ⟨?_, ?_, ?_⟩
        · change ∑ j : Fin 4, (points K K g.val).val 1 j * v j = 0
          rw [Fin.sum_univ_four, g.prop 1 0 (by decide), g.prop 1 2 (by decide),
            g.prop 1 3 (by decide), hv.1]; ring
        · change ∑ j : Fin 4, (points K K g.val).val 3 j * v j = 0
          rw [Fin.sum_univ_four, g.prop 3 0 (by decide), g.prop 3 2 (by decide),
            hv.1, hv.2.1]; ring
        · change ∑ j : Fin 4, (points K K g.val).val 2 j * v j = 0
          rw [Fin.sum_univ_four, g.prop 2 0 (by decide), hv.1, hv.2.1, hv.2.2]; ring
      | _ + 4 =>
        rw [Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]
    · intro i j hij
      match i, j with
      | 0, _ => exact le_top
      | 1, 0 => omega
      | 1, 1 => exact le_rfl
      | 1, 2 => exact fun _ hv => hv.1
      | 1, 3 => exact fun _ hv => hv.1
      | 1, _ + 4 => exact bot_le
      | 2, 0 | 2, 1 => omega
      | 2, 2 => exact le_rfl
      | 2, 3 => exact fun _ hv => ⟨hv.1, hv.2.1⟩
      | 2, _ + 4 => exact bot_le
      | 3, 0 | 3, 1 | 3, 2 => omega
      | 3, 3 => exact le_rfl
      | 3, _ + 4 => exact bot_le
      | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, 3 => omega
      | _ + 4, _ + 4 => exact le_rfl
    · intro k hk
      match k with
      | 0 => simp [W]
      | 1 =>
        let e : W 1 ≃ₗ[K] (Fin 3 → K) :=
          { toFun := fun v => ![v.val 0, v.val 2, v.val 3]
            map_add' := fun _ _ => by ext j; fin_cases j <;> rfl
            map_smul' := fun _ _ => by ext j; fin_cases j <;> rfl
            invFun := fun u => ⟨![u 0, 0, u 1, u 2], rfl⟩
            left_inv := fun v => Subtype.ext (by
              have hv1 : v.val 1 = 0 := v.prop
              ext j; fin_cases j <;> simp [hv1])
            right_inv := fun u => by ext j; fin_cases j <;> rfl }
        rw [e.finrank_eq]; simp
      | 2 =>
        let e : W 2 ≃ₗ[K] (Fin 2 → K) :=
          { toFun := fun v => ![v.val 0, v.val 2]
            map_add' := fun _ _ => by ext j; fin_cases j <;> rfl
            map_smul' := fun _ _ => by ext j; fin_cases j <;> rfl
            invFun := fun u => ⟨![u 0, 0, u 1, 0], ⟨rfl, rfl⟩⟩
            left_inv := fun v => Subtype.ext (by ext j; fin_cases j <;> simp [v.prop.1, v.prop.2])
            right_inv := fun u => by ext j; fin_cases j <;> rfl }
        rw [e.finrank_eq]; simp
      | 3 =>
        let e : W 3 ≃ₗ[K] K :=
          { toFun := fun v => v.val 0
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun c => ⟨![c, 0, 0, 0], ⟨rfl, rfl, rfl⟩⟩
            left_inv := fun v => Subtype.ext (by
              ext j; fin_cases j <;> simp [v.prop.1, v.prop.2.1, v.prop.2.2])
            right_inv := fun _ => rfl }
        rw [e.finrank_eq]; simp
      | 4 => simp [W]
      | _ + 5 => omega
  refine hchain.solvable fun g h heq => Subtype.ext ((points K K).injective ?_)
  apply Mat.ext
  intro i j
  have hv := congrFun (LinearMap.congr_fun heq (Pi.single j 1)) i
  change ((points K K g.val).val.mulVec (Pi.single j 1)) i =
    ((points K K h.val).val.mulVec (Pi.single j 1)) i at hv
  simpa [Matrix.mulVec_single] using hv

/-- Explicit 4-parameter polynomial chart `𝔸⁴ → U_A⁺(R)` over any char-2 `K`-algebra `R`. -/
def upperUniMat {R : Type} [CommRing R] [Algebra K R] [CharP K 2] (c d e f : R) : Mat R :=
  ⟨!![1, d, c, f + c * e;
      0, 1, 0, 0;
      0, f, 1, e;
      0, c, 0, 1], by
    have h2 : (2 : R) = 0 := two_eq_zero_alg K
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap]
    · linear_combination d * h2 + c * f * h2
    · linear_combination c * h2
    · linear_combination f * h2 + c * e * h2
    · linear_combination c * h2
    · linear_combination f * h2 + c * e * h2
    · linear_combination e * h2⟩

private theorem upperUniMat_symp {R : Type} [CommRing R] [Algebra K R] [CharP K 2] (c d e f : R) :
    (upperUniMat K c d e f).val =
      !![1, d, c, f + c * e; 0, 1, 0, 0; 0, f, 1, e; 0, c, 0, 1] := rfl

private theorem group_path_regular {f : (group K).Point K → K} (hf : (group K).Regular f)
    (p : (group K).Point K[X]) :
    ∃ q : K[X], ∀ t : K, f (Point.extend (atScalar K t) p) = q.eval t := by
  obtain ⟨n, z, c, h⟩ := hf
  refine ⟨∑ i, C (c i) * p.eval (z i), fun t => ?_⟩
  rw [h, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C]
  change c i * (atScalar K t) (p.eval (z i)) = c i * (p.eval (z i)).eval t
  rw [atScalar_apply]

theorem upper_connected [CharP K 2] [Infinite K] :
    (group K).Connected (upperSubgroup K : Set ((group K).Point K)) := by
  have htorus := (stdTorus K).connected_points
  have side (U V : Set ((group K).Point K)) (hU : (group K).Closed U) (hV : (group K).Closed V)
      (cover : (upperSubgroup K : Set _) ⊆ U ∪ V)
      (disj : (upperSubgroup K : Set _) ∩ U ∩ V = ∅)
      (ho : (1 : (group K).Point K) ∉ V) :
      (upperSubgroup K : Set _) ⊆ U := by
    have hdisjT : ((stdTorus K).τ.range : Set _) ∩ U ∩ V = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨⟨hx, hxU⟩, hxV⟩
      exact Set.notMem_empty x (disj ▸ ⟨⟨torus_le_upper K hx, hxU⟩, hxV⟩)
    have hTsub : ((stdTorus K).τ.range : Set _) ⊆ U ∪ V := fun x hx => cover (torus_le_upper K hx)
    have hTU : ((stdTorus K).τ.range : Set _) ⊆ U := by
      rcases htorus.2 U V hU hV hTsub hdisjT with h | h
      · exact h
      · exact absurd (h ⟨1, map_one _⟩) ho
    intro g hg
    by_contra hn
    have h01 : (points K K g).val 0 0 * (points K K g).val 1 1 = 1 := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 0 1) (points K K g).prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        hg 1 0 (by decide), hg 2 0 (by decide), hg 3 0 (by decide)] at h
      simpa [swap] using h
    have h23 : (points K K g).val 2 2 * (points K K g).val 3 3 = 1 := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 2 3) (points K K g).prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        hg 1 2 (by decide), hg 3 2 (by decide), hg 1 3 (by decide)] at h
      simpa [swap] using h
    have h0 : (points K K g).val 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at h01; exact zero_ne_one h01
    have h2 : (points K K g).val 2 2 ≠ 0 := fun h => by rw [h, zero_mul] at h23; exact zero_ne_one h23
    let t : (group K).Point K := (stdTorus K).τ ![Units.mk0 _ h0, Units.mk0 _ h2]
    have htT : t ∈ (stdTorus K).τ.range := ⟨_, rfl⟩
    have htU : t ∈ U := hTU htT
    have htV : t ∉ V := fun hv => Set.notMem_empty t (disj ▸ ⟨⟨torus_le_upper K htT, htU⟩, hv⟩)
    let u : (group K).Point K := t⁻¹ * g
    have hu_up : u ∈ upperSubgroup K :=
      (upperSubgroup K).mul_mem ((upperSubgroup K).inv_mem (torus_le_upper K htT)) hg
    have ht_entry (i j : Fin 4) : (points K K t).val i j =
        (diagMat K ![Units.mk0 _ h0, Units.mk0 _ h2]).val i j := stdTorus_apply K _ i j
    have hmul : points K K t * points K K u = points K K g := by
      rw [← map_mul, mul_inv_cancel_left]
    have hd0 : (points K K u).val 0 0 = 1 := by
      have e := congrArg (fun M : Mat K => M.val 0 0) hmul
      rw [Mat.mul_apply, ht_entry, ht_entry, ht_entry, ht_entry] at e
      simp only [diagMat_apply, ite_true, ite_false, Fin.reduceEq, zero_mul, add_zero,
        Matrix.cons_val_zero, Units.val_mk0] at e
      exact mul_left_cancel₀ h0 (e.trans (mul_one _).symm)
    have hd2 : (points K K u).val 2 2 = 1 := by
      have e := congrArg (fun M : Mat K => M.val 2 2) hmul
      rw [Mat.mul_apply, ht_entry, ht_entry, ht_entry, ht_entry] at e
      simp only [diagMat_apply, ite_true, ite_false, Fin.reduceEq, zero_mul, add_zero, zero_add,
        Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Units.val_mk0] at e
      exact mul_left_cancel₀ h2 (e.trans (mul_one _).symm)
    have hd1 : (points K K u).val 1 1 = 1 := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 0 1) (points K K u).prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        hu_up 1 0 (by decide), hu_up 2 0 (by decide), hu_up 3 0 (by decide), hd0] at h
      simpa [swap] using h
    have hd3 : (points K K u).val 3 3 = 1 := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 2 3) (points K K u).prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        hu_up 1 2 (by decide), hu_up 3 2 (by decide), hu_up 1 3 (by decide), hd2] at h
      simpa [swap] using h
    have h02 : (points K K u).val 0 2 = (points K K u).val 3 1 := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 1 2) (points K K u).prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        hu_up 1 2 (by decide), hu_up 3 2 (by decide), hd1, hd2, swap] at h
      simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, add_zero, zero_add,
        mul_one, one_mul] at h
      exact (CharTwo.add_eq_zero.mp h)
    have h03 : (points K K u).val 0 3 =
        (points K K u).val 2 1 + (points K K u).val 3 1 * (points K K u).val 2 3 := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 1 3) (points K K u).prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        hu_up 1 3 (by decide), hd1, hd3, swap] at h
      simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, add_zero, zero_add,
        mul_one, one_mul] at h
      have h' : (points K K u).val 0 3 +
          ((points K K u).val 2 1 + (points K K u).val 3 1 * (points K K u).val 2 3) = 0 := by
        rw [← h]; ring
      exact CharTwo.add_eq_zero.mp h'
    let uc := (points K K u).val 3 1
    let ud := (points K K u).val 0 1
    let ue := (points K K u).val 2 3
    let uf := (points K K u).val 2 1
    have hu_eq : points K K u = upperUniMat K uc ud ue uf := by
      apply Mat.ext; intro i j
      rw [upperUniMat_symp]
      fin_cases i <;> fin_cases j <;>
        simp [uc, ud, ue, uf, hd0, hd1, hd2, hd3, h02, h03,
          hu_up 1 0 (by decide), hu_up 2 0 (by decide), hu_up 3 0 (by decide),
          hu_up 1 2 (by decide), hu_up 3 2 (by decide), hu_up 1 3 (by decide)]
    let p : (group K).Point K[X] :=
      base K[X] t * (points K K[X]).symm (upperUniMat K (X * C uc) (X * C ud) (X * C ue) (X * C uf))
    have hp_at (s : K) : points K K (Point.extend (atScalar K s) p) =
        points K K t * upperUniMat K (s * uc) (s * ud) (s * ue) (s * uf) := by
      have h1' : Point.extend (atScalar K s) p =
          t * Point.extend (atScalar K s) ((points K K[X]).symm
            (upperUniMat K (X * C uc) (X * C ud) (X * C ue) (X * C uf))) := by
        rw [map_mul, extend_base]; rfl
      rw [h1', map_mul]
      congr 1
      apply Mat.ext; intro i j
      change (atScalar K s) (((points K K[X]).symm _).eval (entry K i j)) = _
      rw [points_symm_eval, atScalar_apply, upperUniMat_symp, upperUniMat_symp]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hp_mem (s : K) : Point.extend (atScalar K s) p ∈ upperSubgroup K := by
      intro i j hij
      rw [hp_at s, Mat.mul_apply, ht_entry, ht_entry, ht_entry, ht_entry, upperUniMat_symp]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | simp [diagMat_apply]
    have hp0 : Point.extend (atScalar K (0 : K)) p = t := by
      apply (points K K).injective
      rw [hp_at]
      have h1u : upperUniMat K (0 * uc) (0 * ud) (0 * ue) (0 * uf) = 1 := by
        apply Mat.ext; intro i j; rw [upperUniMat_symp]; fin_cases i <;> fin_cases j <;> simp
      rw [h1u, mul_one]
    have hp1 : Point.extend (atScalar K (1 : K)) p = g := by
      apply (points K K).injective
      rw [hp_at, one_mul, one_mul, one_mul, one_mul, ← hu_eq, hmul]
    obtain ⟨f, hf, hfg, hfu⟩ := hU g hn
    obtain ⟨w, hw, hwt, hwv⟩ := hV t htV
    obtain ⟨r, hr⟩ := group_path_regular K hf p
    obtain ⟨q, hq⟩ := group_path_regular K hw p
    have hz : r * q = 0 := by
      apply Polynomial.funext
      intro s
      rw [eval_mul, eval_zero, ← hr, ← hq]
      rcases cover (hp_mem s) with h | h
      · rw [hfu _ h, zero_mul]
      · rw [hwv _ h, mul_zero]
    rcases mul_eq_zero.mp hz with h | h
    · exact hfg (by rw [← hp1, hr, h, eval_zero])
    · exact hwt (by rw [← hp0, hq, h, eval_zero])
  refine ⟨⟨1, (upperSubgroup K).one_mem⟩, fun U V hU hV cover disj => ?_⟩
  by_cases h : (1 : (group K).Point K) ∈ V
  · right
    apply side V U hV hU (by rw [Set.union_comm]; exact cover)
      (by rw [Set.inter_assoc, Set.inter_comm V U, ← Set.inter_assoc]; exact disj)
    intro h'
    have hmem : (1 : (group K).Point K) ∈ (upperSubgroup K : Set _) ∩ U ∩ V :=
      ⟨⟨(upperSubgroup K).one_mem, h'⟩, h⟩
    rw [disj] at hmem
    exact hmem
  · exact Or.inl (side U V hU hV cover disj h)

end
end CharTwo.Sp4
