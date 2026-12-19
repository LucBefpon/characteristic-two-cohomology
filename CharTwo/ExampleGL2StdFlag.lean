import CharTwo.ExampleGL2Roots
import CharTwo.VertexTorusTransport
import CharTwo.VertexMatrixConeDerivative

/-!
# Standard diagonal maximal torus, opposite Borels, and root datum of `GL₂`

Over any infinite field `K` of characteristic two:
* The diagonal rank-two torus `diag(t₀, t₁)` is a maximal torus (`stdTorus`,
  `stdTorus_maximal`), with character lattice `P = ℤ²`.
* The upper- and lower-triangular subgroups `upperSubgroup`, `lowerSubgroup`
  are opposite Borel subgroups (`stdFlag : (group K).Flag`).
* The standard root datum `stdData : (stdFlag K).Data` has:
  - unique positive root `α₀ = e₁ - e₂ = ![1, -1]` (`stdData_roots`),
  - coroot `α₀∨ = ![1, -1]` (`stdData_coroot`),
  - longest Weyl element `w₀ (m, n) = (n, m)` swapping the two coordinate
    characters (`stdData_w0`),
  - cascade `{![1, -1]}` (`stdData_cascade`),
  - `Γ = {![k, -k] | k ∈ ℤ}` (`stdData_mem_Γ`), `Λ = {![k, -k] | k : ℕ}`
    (`stdData_mem_Λ`), `N = 1`, `r = 1`, `D = 2`.
* Over algebraically closed `K`, combining with `ExampleGL2Roots` gives
  `t₀ = 1` and `f = 0` on `stdData`.
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice Polynomial
open scoped commutatorElement

section DiagonalTorus
variable (K : Type) [Field K]

def diagMat (t : TorusPoints K 2) : Mat K :=
  mkMat (t 0 : K) 0 0 (t 1 : K) (((t 0 * t 1)⁻¹ : Kˣ) : K) (by
    rw [mul_zero, sub_zero, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one])

theorem diagMat_apply (t : TorusPoints K 2) (i j : Fin 2) :
    (diagMat K t).val i j = if i = j then ![(t 0 : K), (t 1 : K)] i else 0 := by
  change (!![(t 0 : K), 0; 0, (t 1 : K)] : Matrix (Fin 2) (Fin 2) K) i j = _
  fin_cases i <;> fin_cases j <;> simp

theorem diagMat_detInv (t : TorusPoints K 2) :
    detInvVal (diagMat K t) = (((t 0 * t 1)⁻¹ : Kˣ) : K) :=
  mkMat_detInvVal _ _ _ _ _ _

def diagHom : TorusPoints K 2 →* Mat K where
  toFun := diagMat K
  map_one' := by
    apply Units.ext; apply Matrix.ext; intro i j
    rw [diagMat_apply]; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    apply Units.ext; apply Matrix.ext; intro i j
    rw [diagMat_apply, mul_apply]
    fin_cases i <;> fin_cases j <;> simp [diagMat_apply]

private theorem diag_mem_range_iff_aux (g : (group K).Point K) :
    g ∈ (((points K K).symm.toMonoidHom.comp (diagHom K)).range) ↔
      (points K K g).val 0 1 = 0 ∧ (points K K g).val 1 0 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    have hp : points K K ((points K K).symm (diagMat K t)) = diagMat K t :=
      MulEquiv.apply_symm_apply _ _
    change (points K K ((points K K).symm (diagMat K t))).val 0 1 = 0 ∧
      (points K K ((points K K).symm (diagMat K t))).val 1 0 = 0
    rw [hp, diagMat_apply, diagMat_apply]
    simp
  · rintro ⟨h01, h10⟩
    have hdet : (points K K g).val 0 0 * (points K K g).val 1 1 = (points K K g).val.det := by
      rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero]
    have hdet_ne : (points K K g).val.det ≠ 0 := (Matrix.GeneralLinearGroup.det (points K K g)).ne_zero
    have h0 : (points K K g).val 0 0 ≠ 0 := fun h => by
      rw [h, zero_mul] at hdet; exact hdet_ne hdet.symm
    have h1 : (points K K g).val 1 1 ≠ 0 := fun h => by
      rw [h, mul_zero] at hdet; exact hdet_ne hdet.symm
    let t : TorusPoints K 2 := ![Units.mk0 _ h0, Units.mk0 _ h1]
    refine ⟨t, (points K K).injective ?_⟩
    rw [show points K K (((points K K).symm.toMonoidHom.comp (diagHom K)) t) = diagMat K t from
      MulEquiv.apply_symm_apply _ _]
    apply Units.ext; apply Matrix.ext; intro i j
    rw [diagMat_apply]
    fin_cases i <;> fin_cases j <;> simp [t, h01, h10]

private theorem eval_poly_diag (p : Poly K) :
    ∃ (S : Finset (Lattice 2)) (c : Lattice 2 → K),
      ∀ t : TorusPoints K 2,
        ((points K K).symm (diagMat K t)).eval (quotient K p) =
          ∑ m ∈ S, c m * (character m t : K) := by
  classical
  have heval (q : Poly K) (t : TorusPoints K 2) :
      ((points K K).symm (diagMat K t)).eval (quotient K q) =
        MvPolynomial.aeval (Sum.elim (fun p : Fin 2 × Fin 2 => (diagMat K t).val p.1 p.2)
          (fun _ : Unit => detInvVal (diagMat K t))) q := rfl
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    by_cases hoff : d (Sum.inl (0, 1)) ≠ 0 ∨ d (Sum.inl (1, 0)) ≠ 0
    · refine ⟨∅, fun _ => 0, fun t => ?_⟩
      rw [Finset.sum_empty, heval, MvPolynomial.aeval_monomial]
      rcases hoff with hne | hne
      · have h0 : (diagMat K t).val 0 1 ^ d (Sum.inl (0, 1)) = 0 := by
          rw [diagMat_apply, ite_eq_right (by decide), zero_pow hne]
        have hmem : Sum.inl (0, 1) ∈ d.support := Finsupp.mem_support_iff.mpr hne
        rw [Finsupp.prod, Finset.prod_eq_zero hmem h0, mul_zero]
      · have h0 : (diagMat K t).val 1 0 ^ d (Sum.inl (1, 0)) = 0 := by
          rw [diagMat_apply, ite_eq_right (by decide), zero_pow hne]
        have hmem : Sum.inl (1, 0) ∈ d.support := Finsupp.mem_support_iff.mpr hne
        rw [Finsupp.prod, Finset.prod_eq_zero hmem h0, mul_zero]
    · push Not at hoff
      let m : Lattice 2 :=
        ![(d (Sum.inl (0, 0)) : ℤ) - (d (Sum.inr ()) : ℤ),
          (d (Sum.inl (1, 1)) : ℤ) - (d (Sum.inr ()) : ℤ)]
      refine ⟨{m}, fun _ => r, fun t => ?_⟩
      rw [Finset.sum_singleton, heval, MvPolynomial.aeval_monomial, Algebra.algebraMap_self_apply]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · have hprod : ∏ x : Index,
            Sum.elim (fun p : Fin 2 × Fin 2 => (diagMat K t).val p.1 p.2)
              (fun _ : Unit => detInvVal (diagMat K t)) x ^ d x =
            (t 0 : K) ^ d (Sum.inl (0, 0)) * (t 1 : K) ^ d (Sum.inl (1, 1)) *
              (((t 0 * t 1)⁻¹ : Kˣ) : K) ^ d (Sum.inr ()) := by
          rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
          simp only [Fin.prod_univ_two, Fintype.prod_unique, Sum.elim_inl, Sum.elim_inr,
            diagMat_apply, diagMat_detInv, hoff.1, hoff.2, pow_zero, mul_one, one_mul, ite_true]
          rfl
        rw [hprod, character, Fin.prod_univ_two, Units.val_mul]
        change (t 0 : K) ^ d (Sum.inl (0, 0)) * (t 1 : K) ^ d (Sum.inl (1, 1)) *
            (((t 0 * t 1)⁻¹ : Kˣ) : K) ^ d (Sum.inr ()) =
          ((t 0 ^ ((d (Sum.inl (0, 0)) : ℤ) - (d (Sum.inr ()) : ℤ)) : Kˣ) : K) *
            ((t 1 ^ ((d (Sum.inl (1, 1)) : ℤ) - (d (Sum.inr ()) : ℤ)) : Kˣ) : K)
        have hcast :
            t 0 ^ d (Sum.inl (0, 0)) * t 1 ^ d (Sum.inl (1, 1)) *
                (t 0 * t 1)⁻¹ ^ d (Sum.inr ()) =
              t 0 ^ ((d (Sum.inl (0, 0)) : ℤ) - (d (Sum.inr ()) : ℤ)) *
                t 1 ^ ((d (Sum.inl (1, 1)) : ℤ) - (d (Sum.inr ()) : ℤ)) := by
          simp only [zpow_sub, zpow_natCast, mul_inv_rev, mul_pow, inv_pow]
          rw [mul_comm (t 1 ^ d (Sum.inr ()))⁻¹ (t 0 ^ d (Sum.inr ()))⁻¹]
          ac_rfl
        have hval := congrArg (fun u : Kˣ => (u : K)) hcast
        simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hval
      · intro x _; rw [pow_zero]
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
    have hnot : ¬ ((points K K g).val 0 1 = 0 ∧ (points K K g).val 1 0 = 0) :=
      mt (diag_mem_range_iff_aux K g).mpr hg
    by_cases h01 : (points K K g).val 0 1 = 0
    · have h10 : (points K K g).val 1 0 ≠ 0 := fun h => hnot ⟨h01, h⟩
      refine ⟨fun x => x.eval (c K), ⟨1, fun _ => c K, fun _ => 1, fun _ => by simp⟩,
        h10, fun x hx => ((diag_mem_range_iff_aux K x).mp hx).2⟩
    · refine ⟨fun x => x.eval (b K), ⟨1, fun _ => b K, fun _ => 1, fun _ => by simp⟩,
        h01, fun x hx => ((diag_mem_range_iff_aux K x).mp hx).1⟩
  regular a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) a
    exact eval_poly_diag K p
  coordinates i := by
    fin_cases i
    · refine ⟨a K, fun t => ?_⟩
      change evaluate K (diagMat K t) (a K) = (t 0 : K)
      rw [eval_entry, diagMat_apply]; simp
    · refine ⟨e K, fun t => ?_⟩
      change evaluate K (diagMat K t) (e K) = (t 1 : K)
      rw [eval_entry, diagMat_apply]; simp

theorem mem_stdTorus_iff (g : (group K).Point K) :
    g ∈ (stdTorus K).τ.range ↔
      (points K K g).val 0 1 = 0 ∧ (points K K g).val 1 0 = 0 :=
  diag_mem_range_iff_aux K g

theorem stdTorus_apply (t : TorusPoints K 2) (i j : Fin 2) :
    (points K K ((stdTorus K).τ t)).val i j = (diagMat K t).val i j := by
  have hp : points K K ((stdTorus K).τ t) = diagMat K t := MulEquiv.apply_symm_apply _ _
  rw [hp]

theorem stdTorus_maximal [Infinite K] : (stdTorus K).Maximal := by
  intro l S hle
  apply le_antisymm _ hle
  intro g hg
  rw [mem_stdTorus_iff]
  obtain ⟨u0, hu0, hu1⟩ : ∃ u0 : K, u0 ≠ 0 ∧ u0 ≠ 1 := by
    classical
    obtain ⟨u0, hu⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    exact ⟨u0, fun h => hu (by simp [h]), fun h => hu (by simp [h])⟩
  let u : Kˣ := Units.mk0 u0 hu0
  have hcomm : diagMat K ![u, 1] * points K K g = points K K g * diagMat K ![u, 1] := by
    obtain ⟨s₁, hs₁⟩ := hle ⟨![u, 1], rfl⟩
    obtain ⟨s₂, hs₂⟩ := hg
    have hc : (stdTorus K).τ ![u, 1] * g = g * (stdTorus K).τ ![u, 1] := by
      rw [← hs₁, ← hs₂, ← map_mul, ← map_mul, mul_comm s₁ s₂]
    have h := congrArg (points K K) hc
    rw [map_mul, map_mul] at h
    have ht' : points K K ((stdTorus K).τ ![u, 1]) = diagMat K ![u, 1] :=
      Units.ext (Matrix.ext fun i j => stdTorus_apply K ![u, 1] i j)
    rwa [ht'] at h
  have h01 : (points K K g).val 0 1 = 0 := by
    have he := congrArg (fun M : Mat K => M.val 0 1) hcomm
    rw [mul_apply, mul_apply] at he
    simp only [diagMat_apply, ite_true, ite_false, Fin.reduceEq, zero_mul, mul_zero, add_zero,
      zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, mul_one, u,
      Units.val_mk0] at he
    have hz : (u0 - 1) * (points K K g).val 0 1 = 0 := by
      rw [sub_mul, one_mul, he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu1)
  have h10 : (points K K g).val 1 0 = 0 := by
    have he := congrArg (fun M : Mat K => M.val 1 0) hcomm
    rw [mul_apply, mul_apply] at he
    simp only [diagMat_apply, ite_true, ite_false, Fin.reduceEq, zero_mul, mul_zero, add_zero,
      zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, one_mul, u,
      Units.val_mk0] at he
    have hz : (u0 - 1) * (points K K g).val 1 0 = 0 := by
      rw [sub_mul, one_mul, mul_comm u0, ← he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu1)
  exact ⟨h01, h10⟩

/-! ### Upper and lower triangular subgroups -/

def upperSubgroup : Subgroup ((group K).Point K) where
  carrier := {g | (points K K g).val 1 0 = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change (points K K (x * y)).val 1 0 = 0
    rw [map_mul, mul_apply, hx, hy]; ring
  inv_mem' {x} hx := by
    have hdet : (points K K x).val 0 0 * (points K K x).val 1 1 = (points K K x).val.det := by
      rw [Matrix.det_fin_two, hx, mul_zero, sub_zero]
    have h1 : (points K K x).val 1 1 ≠ 0 := fun h => by
      rw [h, mul_zero] at hdet
      exact (Matrix.GeneralLinearGroup.det (points K K x)).ne_zero hdet.symm
    have hm : points K K x * points K K x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have e := congrArg (fun M : Mat K => M.val 1 0) hm
    rw [mul_apply, hx, zero_mul, zero_add] at e
    exact (mul_eq_zero.mp (e.trans (by simp))).resolve_left h1

def lowerSubgroup : Subgroup ((group K).Point K) where
  carrier := {g | (points K K g).val 0 1 = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change (points K K (x * y)).val 0 1 = 0
    rw [map_mul, mul_apply, hx, hy]; ring
  inv_mem' {x} hx := by
    have hdet : (points K K x).val 0 0 * (points K K x).val 1 1 = (points K K x).val.det := by
      rw [Matrix.det_fin_two, hx, zero_mul, sub_zero]
    have h0 : (points K K x).val 0 0 ≠ 0 := fun h => by
      rw [h, zero_mul] at hdet
      exact (Matrix.GeneralLinearGroup.det (points K K x)).ne_zero hdet.symm
    have hm : points K K x * points K K x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have e := congrArg (fun M : Mat K => M.val 0 1) hm
    rw [mul_apply, hx, zero_mul, add_zero] at e
    exact (mul_eq_zero.mp (e.trans (by simp))).resolve_left h0

theorem torus_le_upper : (stdTorus K).τ.range ≤ upperSubgroup K := by
  rintro _ ⟨t, rfl⟩
  change (points K K ((stdTorus K).τ t)).val 1 0 = 0
  rw [stdTorus_apply, diagMat_apply]; simp

theorem upper_inf_lower : upperSubgroup K ⊓ lowerSubgroup K = (stdTorus K).τ.range := by
  ext g
  rw [Subgroup.mem_inf, mem_stdTorus_iff]
  exact ⟨fun ⟨hu, hl⟩ => ⟨hl, hu⟩, fun ⟨h01, h10⟩ => ⟨h10, h01⟩⟩

theorem upper_closed : (group K).Closed (upperSubgroup K : Set ((group K).Point K)) := by
  intro g hg
  exact ⟨fun x => x.eval (c K), ⟨1, fun _ => c K, fun _ => 1, fun _ => by simp⟩, hg,
    fun x hx => hx⟩

theorem upper_solvable : Group.IsSolvable (upperSubgroup K) := by
  let U : Subgroup (upperSubgroup K) :=
    { carrier := {x | (points K K x.val).val 0 0 = 1 ∧ (points K K x.val).val 1 1 = 1}
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun {x y} hx hy => by
        refine ⟨?_, ?_⟩
        · change (points K K (x.val * y.val)).val 0 0 = 1
          rw [map_mul, mul_apply, hx.1, hy.1, y.prop]; ring
        · change (points K K (x.val * y.val)).val 1 1 = 1
          rw [map_mul, mul_apply, x.prop, hx.2, hy.2]; ring
      inv_mem' := fun {x} hx => by
        have hm : points K K x.val * points K K x.val⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]
        refine ⟨?_, ?_⟩
        · have e := congrArg (fun M : Mat K => M.val 0 0) hm
          rw [mul_apply, hx.1, one_mul, (upperSubgroup K).inv_mem x.prop, mul_zero, add_zero] at e
          exact e.trans (by simp)
        · have e := congrArg (fun M : Mat K => M.val 1 1) hm
          rw [mul_apply, x.prop, zero_mul, zero_add, hx.2, one_mul] at e
          exact e.trans (by simp) }
  have hU_ab : ∀ x ∈ U, ∀ y ∈ U, ⁅x, y⁆ = 1 := by
    intro x hx y hy
    have hxp : (points K K x.val).val 1 0 = 0 := x.prop
    have hyp : (points K K y.val).val 1 0 = 0 := y.prop
    rw [commutatorElement_eq_one_iff_mul_comm]
    apply Subtype.ext; apply (points K K).injective; apply Units.ext; apply Matrix.ext
    intro i j
    change (points K K (x.val * y.val)).val i j = (points K K (y.val * x.val)).val i j
    rw [map_mul, map_mul, mul_apply, mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [hx.1, hx.2, hy.1, hy.2, hxp, hyp, add_comm]
  have h1_le : Subgroup.derivedSeries (upperSubgroup K) 1 ≤ U := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero, Subgroup.commutator_le]
    intro x _ y _
    have hdiag (g : upperSubgroup K) :
        (points K K g.val).val 0 0 * (points K K g.val⁻¹).val 0 0 = 1 ∧
        (points K K g.val).val 1 1 * (points K K g.val⁻¹).val 1 1 = 1 := by
      have hm : points K K g.val * points K K g.val⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      refine ⟨?_, ?_⟩
      · have e := congrArg (fun M : Mat K => M.val 0 0) hm
        rw [mul_apply, (upperSubgroup K).inv_mem g.prop, mul_zero, add_zero] at e
        exact e.trans (by simp)
      · have e := congrArg (fun M : Mat K => M.val 1 1) hm
        rw [mul_apply, g.prop, zero_mul, zero_add] at e
        exact e.trans (by simp)
    have hxy (a b : upperSubgroup K) :
        (points K K (a * b).val).val 0 0 = (points K K a.val).val 0 0 * (points K K b.val).val 0 0 ∧
        (points K K (a * b).val).val 1 1 = (points K K a.val).val 1 1 * (points K K b.val).val 1 1 := by
      refine ⟨?_, ?_⟩
      · change (points K K (a.val * b.val)).val 0 0 = _
        rw [map_mul, mul_apply, b.prop, mul_zero, add_zero]
      · change (points K K (a.val * b.val)).val 1 1 = _
        rw [map_mul, mul_apply, a.prop, zero_mul, zero_add]
    refine ⟨?_, ?_⟩
    · rw [commutatorElement_def, (hxy _ _).1, (hxy _ _).1, (hxy _ _).1,
        Subgroup.coe_inv, Subgroup.coe_inv]
      calc
        (points K K x.val).val 0 0 * (points K K y.val).val 0 0 *
            (points K K x.val⁻¹).val 0 0 * (points K K y.val⁻¹).val 0 0
            = ((points K K x.val).val 0 0 * (points K K x.val⁻¹).val 0 0) *
                ((points K K y.val).val 0 0 * (points K K y.val⁻¹).val 0 0) := by ring
        _ = 1 := by rw [(hdiag x).1, (hdiag y).1, mul_one]
    · rw [commutatorElement_def, (hxy _ _).2, (hxy _ _).2, (hxy _ _).2,
        Subgroup.coe_inv, Subgroup.coe_inv]
      calc
        (points K K x.val).val 1 1 * (points K K y.val).val 1 1 *
            (points K K x.val⁻¹).val 1 1 * (points K K y.val⁻¹).val 1 1
            = ((points K K x.val).val 1 1 * (points K K x.val⁻¹).val 1 1) *
                ((points K K y.val).val 1 1 * (points K K y.val⁻¹).val 1 1) := by ring
        _ = 1 := by rw [(hdiag x).2, (hdiag y).2, mul_one]
  have h2_bot : Subgroup.derivedSeries (upperSubgroup K) 2 = ⊥ := by
    rw [eq_bot_iff, Subgroup.derivedSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    rw [Subgroup.mem_bot]
    exact hU_ab x (h1_le hx) y (h1_le hy)
  exact ⟨2, h2_bot⟩

def upperUniMat {R : Type} [CommRing R] (x : R) : Mat R :=
  mkMat 1 x 0 1 1 (by simp)

def lowerUniMat {R : Type} [CommRing R] (x : R) : Mat R :=
  mkMat 1 0 x 1 1 (by simp)

def upperUniPt (x : K) : (group K).Point K := (points K K).symm (upperUniMat x)
def lowerUniPt (x : K) : (group K).Point K := (points K K).symm (lowerUniMat x)

theorem points_upperUniPt (x : K) : points K K (upperUniPt K x) = upperUniMat x :=
  MulEquiv.apply_symm_apply _ _

theorem points_lowerUniPt (x : K) : points K K (lowerUniPt K x) = lowerUniMat x :=
  MulEquiv.apply_symm_apply _ _

theorem upperUniPt_mem (x : K) : upperUniPt K x ∈ upperSubgroup K := by
  change (points K K (upperUniPt K x)).val 1 0 = 0
  rw [points_upperUniPt]; rfl

def atScalar (s : K) : K[X] →ₐ[K] K := Polynomial.aeval s

theorem atScalar_apply (s : K) (p : K[X]) : atScalar K s p = p.eval s := rfl

private theorem points_extend {R S : Type} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (p : (group K).Point R) :
    points K S (Point.extend f p) = Matrix.GeneralLinearGroup.map f.toRingHom (points K R p) :=
  Units.ext (Matrix.ext fun _ _ => rfl)

theorem upper_connected [Infinite K] :
    (group K).Connected (upperSubgroup K : Set ((group K).Point K)) := by
  have htorus := (stdTorus K).connected_points
  have hreg_poly : ∀ {f : (group K).Point K → K}, (group K).Regular f →
      ∀ p : (group K).Point K[X], ∃ r : K[X], ∀ s : K,
        f (Point.extend (atScalar K s) p) = r.eval s := by
    rintro f ⟨n, a, c, hf⟩ p
    refine ⟨∑ i, Polynomial.C (c i) * p.eval (a i), fun s => ?_⟩
    rw [hf]
    change ∑ i, c i * (Point.extend (atScalar K s) p).eval (a i) =
      Polynomial.evalRingHom s (∑ i, Polynomial.C (c i) * p.eval (a i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c i * (Point.extend (atScalar K s) p).eval (a i) =
      (Polynomial.C (c i) * p.eval (a i)).eval s
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← atScalar_apply K s]
    rfl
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
    have hdet : (points K K g).val 0 0 * (points K K g).val 1 1 = (points K K g).val.det := by
      rw [Matrix.det_fin_two, hg, mul_zero, sub_zero]
    have hdet_ne := (Matrix.GeneralLinearGroup.det (points K K g)).ne_zero
    have h0 : (points K K g).val 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hdet; exact hdet_ne hdet.symm
    have h1 : (points K K g).val 1 1 ≠ 0 := fun h => by rw [h, mul_zero] at hdet; exact hdet_ne hdet.symm
    let t : (group K).Point K := (stdTorus K).τ ![Units.mk0 _ h0, Units.mk0 _ h1]
    have htT : t ∈ (stdTorus K).τ.range := ⟨_, rfl⟩
    have htU : t ∈ U := hTU htT
    have htV : t ∉ V := fun hv => Set.notMem_empty t (disj ▸ ⟨⟨torus_le_upper K htT, htU⟩, hv⟩)
    let x0 : K := ((points K K g).val 0 0)⁻¹ * (points K K g).val 0 1
    let p : (group K).Point K[X] :=
      base K[X] t * (points K K[X]).symm (upperUniMat (Polynomial.C x0 * Polynomial.X))
    have hp_at (s : K) : points K K (Point.extend (atScalar K s) p) =
        points K K t * upperUniMat (x0 * s) := by
      have h1' : Point.extend (atScalar K s) p =
          t * Point.extend (atScalar K s) ((points K K[X]).symm (upperUniMat (Polynomial.C x0 * Polynomial.X))) := by
        rw [map_mul, extend_base]; rfl
      rw [h1', map_mul]
      congr 1
      rw [points_extend, MulEquiv.apply_symm_apply]
      apply Units.ext; apply Matrix.ext; intro i j
      change (atScalar K s) ((upperUniMat (Polynomial.C x0 * Polynomial.X)).val i j) =
        (upperUniMat (x0 * s)).val i j
      fin_cases i <;> fin_cases j <;> simp [upperUniMat, mkMat_val, atScalar_apply]
    have hp_mem (s : K) : Point.extend (atScalar K s) p ∈ upperSubgroup K := by
      change (points K K (Point.extend (atScalar K s) p)).val 1 0 = 0
      rw [hp_at s, mul_apply, stdTorus_apply, stdTorus_apply, diagMat_apply, diagMat_apply]
      simp [upperUniMat, mkMat_val]
    have hp0 : Point.extend (atScalar K (0 : K)) p = t := by
      apply (points K K).injective
      rw [hp_at, mul_zero]
      have h1u : upperUniMat (0 : K) = 1 := by
        apply Units.ext; apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [upperUniMat, mkMat_val]
      rw [h1u, mul_one]
    have hp1 : Point.extend (atScalar K (1 : K)) p = g := by
      have hg10 : (points K K g).val 1 0 = 0 := hg
      apply (points K K).injective
      rw [hp_at, mul_one]
      apply Units.ext; apply Matrix.ext; intro i j
      rw [mul_apply, stdTorus_apply, stdTorus_apply]
      fin_cases i <;> fin_cases j <;> simp [diagMat_apply, upperUniMat, mkMat_val, x0, h0, hg10]
    obtain ⟨f, hf, hfg, hfu⟩ := hU g hn
    obtain ⟨w, hw, hwt, hwv⟩ := hV t htV
    obtain ⟨r, hr⟩ := hreg_poly hf p
    obtain ⟨q, hq⟩ := hreg_poly hw p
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
    have hm : (1 : (group K).Point K) ∈ (upperSubgroup K : Set _) ∩ U ∩ V :=
      ⟨⟨(upperSubgroup K).one_mem, h'⟩, h⟩
    exact Set.notMem_empty _ (disj ▸ hm)
  · exact Or.inl (side U V hU hV cover disj h)

end DiagonalTorus

/-! ### Standard opposite Borels and root datum in characteristic two -/

section StandardFlag
variable (K : Type) [Field K] [CharP K 2]

def w0Mat : Mat K := mkMat 0 1 1 0 1 (by simp)

def w0Pt : (group K).Point K := (points K K).symm (w0Mat K)

theorem points_w0Pt : points K K (w0Pt K) = w0Mat K := MulEquiv.apply_symm_apply _ _

theorem w0Mat_sq : w0Mat K * w0Mat K = 1 := by
  apply Units.ext; apply Matrix.ext; intro i j
  rw [mul_apply]; fin_cases i <;> fin_cases j <;> simp [w0Mat, mkMat_val]

theorem w0Mat_inv : (w0Mat K)⁻¹ = w0Mat K := inv_eq_of_mul_eq_one_right (w0Mat_sq K)

theorem w0Pt_inv : (w0Pt K)⁻¹ = w0Pt K := by
  apply (points K K).injective
  rw [map_inv, points_w0Pt, w0Mat_inv]

private theorem w0_conj_upper (x : K) :
    (w0Pt K)⁻¹ * upperUniPt K x * w0Pt K = lowerUniPt K x := by
  apply (points K K).injective
  rw [map_mul, map_mul, w0Pt_inv, points_w0Pt, points_upperUniPt, points_lowerUniPt]
  apply Units.ext; apply Matrix.ext; intro i j
  simp only [mul_apply, w0Mat, upperUniMat, lowerUniMat, mkMat_val]
  fin_cases i <;> fin_cases j <;> simp

private theorem not_solvable_of_upper_lower [Infinite K] {C : Subgroup ((group K).Point K)}
    (hup_C : ∀ x : K, upperUniPt K x ∈ C) (hlo_C : ∀ x : K, lowerUniPt K x ∈ C) :
    ¬ Group.IsSolvable C := by
  obtain ⟨u, hu0, hu1⟩ : ∃ u : K, u ≠ 0 ∧ u ≠ 1 := by
    classical
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    exact ⟨u, fun h => hu (by simp [h]), fun h => hu (by simp [h])⟩
  have hu2 : u ^ 2 + 1 ≠ 0 := by
    intro h
    have hsq : (u + 1) ^ 2 = 0 := by rw [CharTwo.add_sq, one_pow]; exact h
    exact hu1 (CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))
  let weyl (t : K) : (group K).Point K := upperUniPt K t * lowerUniPt K t⁻¹ * upperUniPt K t
  let diagU : (group K).Point K := weyl u * weyl 1
  have hdiagU_val :
      points K K diagU = diagMat K ![Units.mk0 u hu0, Units.mk0 u⁻¹ (inv_ne_zero hu0)] := by
    apply Units.ext; apply Matrix.ext; intro i j
    simp only [diagU, weyl, map_mul, points_upperUniPt, points_lowerUniPt]
    have hw (t : K) (ht : t ≠ 0) :
        (upperUniMat t * lowerUniMat t⁻¹ * upperUniMat t).val = !![0, t; t⁻¹, 0] := by
      ext r s
      simp only [mul_apply, upperUniMat, lowerUniMat, mkMat_val, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fin_cases r <;> fin_cases s <;>
        simp [mul_inv_cancel₀ ht, inv_mul_cancel₀ ht, CharTwo.add_self_eq_zero]
    change ((upperUniMat u * lowerUniMat u⁻¹ * upperUniMat u) *
      (upperUniMat (1 : K) * lowerUniMat (1 : K)⁻¹ * upperUniMat 1)).val i j = _
    rw [mul_apply, hw u hu0, hw 1 one_ne_zero]
    fin_cases i <;> fin_cases j <;> simp [diagMat_apply]
  have hdiagU_inv :
      (diagMat K ![Units.mk0 u hu0, Units.mk0 u⁻¹ (inv_ne_zero hu0)])⁻¹ =
        diagMat K ![Units.mk0 u⁻¹ (inv_ne_zero hu0), Units.mk0 u hu0] := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext; apply Matrix.ext; intro i j
    rw [mul_apply]; fin_cases i <;> fin_cases j <;> simp [diagMat_apply, hu0]
  have hcomm_up (x : K) : ⁅diagU, upperUniPt K x⁆ = upperUniPt K ((u ^ 2 + 1) * x) := by
    apply (points K K).injective
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hdiagU_val,
      hdiagU_inv, points_upperUniPt, points_upperUniPt]
    have hup_inv : (upperUniMat x)⁻¹ = upperUniMat x := by
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext; apply Matrix.ext; intro i j
      rw [mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [upperUniMat, mkMat_val, CharTwo.add_self_eq_zero]
    rw [hup_inv]
    apply Units.ext; apply Matrix.ext; intro i j
    simp only [mul_apply, diagMat_apply, upperUniMat, mkMat_val]
    fin_cases i <;> fin_cases j <;> simp [hu0, pow_two]
    ring
  have hcomm_lo (x : K) : ⁅diagU⁻¹, lowerUniPt K x⁆ = lowerUniPt K ((u ^ 2 + 1) * x) := by
    apply (points K K).injective
    rw [commutatorElement_def, inv_inv, map_mul, map_mul, map_mul, map_inv, map_inv, hdiagU_val,
      hdiagU_inv, points_lowerUniPt, points_lowerUniPt]
    have hlo_inv : (lowerUniMat x)⁻¹ = lowerUniMat x := by
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext; apply Matrix.ext; intro i j
      rw [mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [lowerUniMat, mkMat_val, CharTwo.add_self_eq_zero]
    rw [hlo_inv]
    apply Units.ext; apply Matrix.ext; intro i j
    simp only [mul_apply, diagMat_apply, lowerUniMat, mkMat_val]
    fin_cases i <;> fin_cases j <;> simp [hu0, pow_two]
    ring
  have hderiv : ∀ n : ℕ,
      (∀ x : K, (⟨upperUniPt K x, hup_C x⟩ : C) ∈ Subgroup.derivedSeries C n) ∧
      (∀ x : K, (⟨lowerUniPt K x, hlo_C x⟩ : C) ∈ Subgroup.derivedSeries C n) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | succ n ih =>
      let H := Subgroup.derivedSeries C n
      let wC (t : K) : C :=
        ⟨upperUniPt K t, hup_C t⟩ * ⟨lowerUniPt K t⁻¹, hlo_C t⁻¹⟩ * ⟨upperUniPt K t, hup_C t⟩
      have hwC_mem (t : K) : wC t ∈ H :=
        H.mul_mem (H.mul_mem (ih.1 t) (ih.2 t⁻¹)) (ih.1 t)
      let dC : C := wC u * wC 1
      have hdC_mem : dC ∈ H := H.mul_mem (hwC_mem u) (hwC_mem 1)
      have hdC_val : dC.val = diagU := rfl
      refine ⟨fun x => ?_, fun x => ?_⟩
      · let y := (u ^ 2 + 1)⁻¹ * x
        have hc : ⁅dC, (⟨upperUniPt K y, hup_C y⟩ : C)⁆ ∈ Subgroup.derivedSeries C (n + 1) :=
          Subgroup.commutator_mem_commutator hdC_mem (ih.1 y)
        have heq : ⁅dC, (⟨upperUniPt K y, hup_C y⟩ : C)⁆ = ⟨upperUniPt K x, hup_C x⟩ := by
          apply Subtype.ext
          rw [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
            Subgroup.coe_inv, Subgroup.coe_inv, hdC_val, ← commutatorElement_def, hcomm_up]
          exact congrArg (upperUniPt K) (by simp only [y, ← mul_assoc, mul_inv_cancel₀ hu2, one_mul])
        rwa [heq] at hc
      · let y := (u ^ 2 + 1)⁻¹ * x
        have hc : ⁅dC⁻¹, (⟨lowerUniPt K y, hlo_C y⟩ : C)⁆ ∈ Subgroup.derivedSeries C (n + 1) :=
          Subgroup.commutator_mem_commutator (H.inv_mem hdC_mem) (ih.2 y)
        have heq : ⁅dC⁻¹, (⟨lowerUniPt K y, hlo_C y⟩ : C)⁆ = ⟨lowerUniPt K x, hlo_C x⟩ := by
          apply Subtype.ext
          change dC.val⁻¹ * lowerUniPt K y * (dC.val⁻¹)⁻¹ * (lowerUniPt K y)⁻¹ = lowerUniPt K x
          rw [hdC_val, ← commutatorElement_def, hcomm_lo]
          exact congrArg (lowerUniPt K) (by simp only [y, ← mul_assoc, mul_inv_cancel₀ hu2, one_mul])
        rwa [heq] at hc
  intro hsolv
  obtain ⟨n, hn⟩ := hsolv
  have h1 := (hderiv n).1 1
  rw [hn, Subgroup.mem_bot] at h1
  have hval := congrArg (fun p : C => (points K K p.val).val 0 1) h1
  change (points K K (upperUniPt K 1)).val 0 1 = (points K K 1).val 0 1 at hval
  rw [points_upperUniPt, map_one] at hval
  simp [upperUniMat, mkMat_val] at hval

private theorem upper_borel [Infinite K] : (group K).Borel (upperSubgroup K) := by
  refine ⟨⟨upper_closed K, upper_connected K, upper_solvable K⟩, fun C hc hBC => ?_⟩
  apply le_antisymm _ hBC
  intro g hg
  by_contra h10
  have hM10 : (points K K g).val 1 0 ≠ 0 := h10
  let M := points K K g
  have hM10' : M.val 1 0 ≠ 0 := hM10
  let L1 : (group K).Point K := upperUniPt K (M.val 0 0 * (M.val 1 0)⁻¹)
  let R1 : (group K).Point K := upperUniPt K ((M.val 1 0)⁻¹ * M.val 1 1)
  have hM1_mem : L1 * g * R1 ∈ C :=
    C.mul_mem (C.mul_mem (hBC (upperUniPt_mem K _)) hg) (hBC (upperUniPt_mem K _))
  let M1 : Mat K := points K K (L1 * g * R1)
  have hM1_eq : M1 = upperUniMat (M.val 0 0 * (M.val 1 0)⁻¹) * M *
      upperUniMat ((M.val 1 0)⁻¹ * M.val 1 1) := by
    simp only [M1, map_mul, L1, R1, points_upperUniPt, M]
  have hM1_00 : M1.val 0 0 = 0 := by
    rw [hM1_eq, mul_apply, mul_apply, mul_apply]
    simp only [upperUniMat, mkMat_val, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, one_mul, mul_zero, add_zero]
    rw [mul_assoc, inv_mul_cancel₀ hM10', mul_one, CharTwo.add_self_eq_zero]
  have hM1_10 : M1.val 1 0 = M.val 1 0 := by
    rw [hM1_eq, mul_apply, mul_apply, mul_apply]
    simp [upperUniMat, mkMat_val]
  have hM1_11 : M1.val 1 1 = 0 := by
    rw [hM1_eq, mul_apply, mul_apply, mul_apply]
    simp only [upperUniMat, mkMat_val, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, one_mul, zero_mul, zero_add]
    rw [← mul_assoc, mul_inv_cancel₀ hM10', one_mul, CharTwo.add_self_eq_zero]
  have hM1_01_ne : M1.val 0 1 ≠ 0 := by
    intro h0
    have hd : M1.val.det = 0 := by rw [Matrix.det_fin_two, hM1_00, h0]; ring
    exact (Matrix.GeneralLinearGroup.det M1).ne_zero hd
  let d : TorusPoints K 2 := ![Units.mk0 (M1.val 0 1)⁻¹ (inv_ne_zero hM1_01_ne),
    Units.mk0 (M.val 1 0)⁻¹ (inv_ne_zero hM10')]
  have hw0_mem : (stdTorus K).τ d * (L1 * g * R1) ∈ C :=
    C.mul_mem (hBC (torus_le_upper K ⟨d, rfl⟩)) hM1_mem
  have hw0_eq : (stdTorus K).τ d * (L1 * g * R1) = w0Pt K := by
    apply (points K K).injective
    rw [map_mul, points_w0Pt]
    apply Units.ext; apply Matrix.ext; intro i j
    rw [mul_apply, stdTorus_apply, stdTorus_apply]
    change (diagMat K d).val i 0 * M1.val 0 j + (diagMat K d).val i 1 * M1.val 1 j = (w0Mat K).val i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat_apply, d, w0Mat, mkMat_val, hM1_00, hM1_10, hM1_11,
        inv_mul_cancel₀ hM1_01_ne, inv_mul_cancel₀ hM10']
  rw [hw0_eq] at hw0_mem
  have hup_C (x : K) : upperUniPt K x ∈ C := hBC (upperUniPt_mem K x)
  have hlo_C (x : K) : lowerUniPt K x ∈ C := by
    rw [← w0_conj_upper K x]
    exact C.mul_mem (C.mul_mem (C.inv_mem hw0_mem) (hup_C x)) hw0_mem
  exact not_solvable_of_upper_lower K hup_C hlo_C hc.2.2

theorem lower_eq_comap :
    lowerSubgroup K = (upperSubgroup K).comap (conjugate (w0Pt K)).point := by
  ext g
  rw [Subgroup.mem_comap]
  have hconj : (points K K ((conjugate (w0Pt K)).point g)).val 1 0 = (points K K g).val 0 1 := by
    rw [conjugate_point, map_mul, map_mul, map_inv]
    have hb : points K K (base K (w0Pt K)) = w0Mat K := points_w0Pt K
    rw [hb, w0Mat_inv]
    simp only [mul_apply, w0Mat, mkMat_val]
    simp
  change (points K K g).val 0 1 = 0 ↔ (points K K ((conjugate (w0Pt K)).point g)).val 1 0 = 0
  rw [hconj]

theorem lower_borel [Infinite K] : (group K).Borel (lowerSubgroup K) := by
  rw [lower_eq_comap]
  exact (upper_borel K).transport (w0Pt K)

def stdFlag [Infinite K] : (group K).Flag where
  rank := 2
  T := stdTorus K
  maximal := stdTorus_maximal K
  plus := upperSubgroup K
  minus := lowerSubgroup K
  positive := upper_borel K
  negative := lower_borel K
  opposite := upper_inf_lower K

/-! ### Standard root datum `P = ℤ²`, `α₀ = e₁ - e₂`, `w₀(m, n) = (n, m)` -/

/-- The unique positive root `e₁ - e₂` of `GL₂` in the standard diagonal basis. -/
def α₀ : Lattice 2 := ![1, -1]

/-- The longest element `w₀` of the Weyl group of `GL₂`: exchanges the two
coordinate characters `(m, n) ↦ (n, m)`. -/
def w0Equiv : Lattice 2 ≃ₗ[ℤ] Lattice 2 where
  toFun x := ![x 1, x 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp
  invFun x := ![x 1, x 0]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

theorem w0Equiv_α₀ : w0Equiv α₀ = -α₀ := by funext i; fin_cases i <;> decide

private theorem lie_conj_inv (g : (group K).Point K) (v : (group K).lie) :
    lie K ((conjugate g⁻¹).tangent v) =
      (points K K g).val * lie K v * (points K K g⁻¹).val := by
  let M : Matrix (Fin 2) (Fin 2) K := lie K v
  let y : Fin 4 → K := ![M 0 0, M 0 1, M 1 0, M 1 1]
  have hvec : (group K).model.atVector v = atMatrix K y := by
    apply jet_ext K <;> rw [at_jet]
    · exact (atMatrix_h₁ K y).symm
    · exact (atMatrix_u K y).symm
    · exact (atMatrix_v K y).symm
    · exact (atMatrix_h₂ K y).symm
  have hslope_pt (a : Coord K) :
      v.val.lin a = DualTest.slope K K ((dualPoint K y).eval a) := by
    have hder := DualTest.slope_derives (dualPoint K y)
    rw [dual_origin] at hder
    rw [← at_jet, hvec, atMatrix, ← vector_apply, (group K).vector_ofVector hder]
    rfl
  have hconj_pt : (conjugate g⁻¹).point (dualPoint K y) =
      (points K (Symbol.Jets.Trunc K 2)).symm
        (Matrix.GeneralLinearGroup.map (DualTest.constant K K).toRingHom (points K K g) *
          dual y *
          Matrix.GeneralLinearGroup.map (DualTest.constant K K).toRingHom (points K K g⁻¹)) := by
    rw [conjugate_point, base_inv, inv_inv]
    have h1 : base (Symbol.Jets.Trunc K 2) g =
        (points K (Symbol.Jets.Trunc K 2)).symm
          (Matrix.GeneralLinearGroup.map (DualTest.constant K K).toRingHom (points K K g)) := by
      apply (points K (Symbol.Jets.Trunc K 2)).injective
      rw [MulEquiv.apply_symm_apply]
      apply Units.ext; apply Matrix.ext; intro i j
      rw [points_entry]
      change (algebraMap K (Symbol.Jets.Trunc K 2)) (g.eval (entry K i j)) = _
      rw [← points_entry]
      rfl
    have h3 : dualPoint K y = (points K (Symbol.Jets.Trunc K 2)).symm (dual y) := by
      apply (points K (Symbol.Jets.Trunc K 2)).injective
      rw [MulEquiv.apply_symm_apply]
      apply Units.ext; apply Matrix.ext; intro i j
      rw [points_entry]
      exact eval_entry K (dual y) i j
    rw [h1, h3, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_inv]
  apply Matrix.ext; intro i j
  change ((conjugate g⁻¹).tangent v).val.lin (entry K i j) = _
  change v.val.lin ((conjugate g⁻¹).pull (entry K i j)) = _
  rw [hslope_pt]
  have hev : (dualPoint K y).eval ((conjugate g⁻¹).pull (entry K i j)) =
      ((conjugate g⁻¹).point (dualPoint K y)).eval (entry K i j) := rfl
  rw [hev, hconj_pt, ← points_entry, MulEquiv.apply_symm_apply]
  have hmap :
      ((Matrix.GeneralLinearGroup.map (DualTest.constant K K).toRingHom (points K K g) *
          dual y *
          Matrix.GeneralLinearGroup.map (DualTest.constant K K).toRingHom (points K K g⁻¹)).val).map
        (DualTest.slope K K) =
      (points K K g).val * tangentMatrix y * (points K K g⁻¹).val := by
    change (((points K K g).val.map (DualTest.constant K K).toLinearMap *
        (dual y).val *
        (points K K g⁻¹).val.map (DualTest.constant K K).toLinearMap).map (DualTest.slope K K)) = _
    have hdual_val : (dual y).val = DualTest.identityPlus (tangentMatrix y) := by
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [dual, mkMat_val, DualTest.identityPlus, tangentMatrix, Matrix.add_apply,
          Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [DualTest.slope_product, DualTest.slope_product, DualTest.slope_constant_matrix,
      DualTest.slope_constant_matrix, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      DualTest.origin_constant_matrix, DualTest.origin_constant_matrix, hdual_val,
      DualTest.slope_identityPlus]
  have hmt : tangentMatrix y = lie K v := by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  rw [← hmt]
  exact congrFun (congrFun hmap i) j

def rootLie01 : (group K).lie := (lie K).symm !![0, 1; 0, 0]

theorem lie_rootLie01 : lie K (rootLie01 K) = !![0, 1; 0, 0] :=
  (lie K).apply_symm_apply _

theorem rootLie01_ne_zero : rootLie01 K ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => lie K v 0 1) h
  rw [lie_rootLie01, map_zero] at h1
  simp at h1

theorem rootLie01_conj_torus (t : TorusPoints K 2) :
    (conjugate ((stdTorus K).τ t)⁻¹).tangent (rootLie01 K) =
      (character α₀ t : K) • rootLie01 K := by
  apply (lie K).injective
  rw [lie_conj_inv, map_smul, lie_rootLie01]
  have ht1 : points K K ((stdTorus K).τ t) = diagMat K t :=
    Units.ext (Matrix.ext fun i j => stdTorus_apply K t i j)
  have ht2 : points K K ((stdTorus K).τ t)⁻¹ = diagMat K t⁻¹ := by
    rw [← map_inv]; exact Units.ext (Matrix.ext fun i j => stdTorus_apply K t⁻¹ i j)
  rw [ht1, ht2]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, diagMat_apply, Matrix.smul_apply, smul_eq_mul,
    character, α₀, Fin.prod_univ_two, Units.val_mul]
  fin_cases i <;> fin_cases j <;> simp [zpow_neg, Pi.inv_apply]

private theorem rootLie01_mem_subgroupLie [Infinite K] :
    rootLie01 K ∈ subgroupLie (upperSubgroup K) := by
  intro f hf
  let γ : (group K).Point K[X] := (points K K[X]).symm (upperUniMat Polynomial.X)
  have hγ_zero : γ.eval f = 0 := by
    apply Polynomial.funext
    intro s
    rw [eval_zero, ← atScalar_apply K s]
    change (Point.extend (atScalar K s) γ).eval f = 0
    have heq : Point.extend (atScalar K s) γ = upperUniPt K s := by
      apply (points K K).injective
      rw [points_extend, MulEquiv.apply_symm_apply, points_upperUniPt]
      apply Units.ext; apply Matrix.ext; intro i j
      change (atScalar K s) ((upperUniMat Polynomial.X).val i j) = (upperUniMat s).val i j
      fin_cases i <;> fin_cases j <;> simp [upperUniMat, mkMat_val, atScalar_apply]
    rw [heq]
    exact hf _ (upperUniPt_mem K s)
  let q : K[X] →ₐ[K] Symbol.Jets.Trunc K 2 := Polynomial.aeval (DualTest.epsilon K)
  let y : Fin 4 → K := ![0, 1, 0, 0]
  have hdual_val : (dual y).val = DualTest.identityPlus (tangentMatrix y) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [dual, mkMat_val, DualTest.identityPlus, tangentMatrix, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hmap_gl (f : K[X] →+* Symbol.Jets.Trunc K 2) (M : Mat K[X]) (i j : Fin 2) :
      (Matrix.GeneralLinearGroup.map f M).val i j = f (M.val i j) := rfl
  have hdual : Point.extend q γ = dualPoint K y := by
    apply (points K (Symbol.Jets.Trunc K 2)).injective
    rw [points_extend, MulEquiv.apply_symm_apply]
    apply Units.ext; apply Matrix.ext; intro i j
    rw [points_entry,
      show (dualPoint K y).eval (entry K i j) = (dual y).val i j from eval_entry K (dual y) i j,
      hdual_val, DualTest.identityPlus, hmap_gl]
    fin_cases i <;> fin_cases j
    · simp [upperUniMat, mkMat_val, tangentMatrix, y]
    · simp [upperUniMat, mkMat_val, tangentMatrix, y]
      exact Polynomial.aeval_X (R := K) (DualTest.epsilon K)
    · simp [upperUniMat, mkMat_val, tangentMatrix, y]
    · simp [upperUniMat, mkMat_val, tangentMatrix, y]
  have heval0 : (dualPoint K y).eval f = 0 := by
    rw [← hdual]
    change q (γ.eval f) = 0
    rw [hγ_zero, map_zero]
  have hslope := congrArg (DualTest.slope K K) heval0
  rw [map_zero] at hslope
  have hvec : (rootLie01 K).val.lin f = (group K).vector (atMatrix K y) f := by
    have heq : (group K).model.atVector (rootLie01 K) = atMatrix K y := by
      apply jet_ext K <;> rw [at_jet]
      · exact (congrFun (congrFun (lie_rootLie01 K) 0) 0).trans (atMatrix_h₁ K y).symm
      · exact (congrFun (congrFun (lie_rootLie01 K) 0) 1).trans (atMatrix_u K y).symm
      · exact (congrFun (congrFun (lie_rootLie01 K) 1) 0).trans (atMatrix_v K y).symm
      · exact (congrFun (congrFun (lie_rootLie01 K) 1) 1).trans (atMatrix_h₂ K y).symm
    rw [← at_jet, heq, vector_apply]
  have hder := DualTest.slope_derives (dualPoint K y)
  rw [dual_origin] at hder
  rw [hvec, atMatrix, (group K).vector_ofVector hder]
  exact hslope

theorem positive_root_iff [Infinite K] (r : Lattice 2) :
    (stdFlag K).PositiveRoot r ↔ r ∈ ({α₀} : Finset (Lattice 2)) := by
  constructor
  · rintro ⟨hr0, v, hvB, hv0, hconj⟩
    let M := lie K v
    have hlow : M 1 0 = 0 := hvB (c K) (fun x hx => hx)
    have hact (t : TorusPoints K 2) (i j : Fin 2) :
        (diagMat K t).val i i * M i j * (diagMat K t⁻¹).val j j = (character r t : K) * M i j := by
      have hc := congrArg (fun w => lie K w i j) (hconj t)
      rw [lie_conj_inv, map_smul] at hc
      have ht1 : points K K ((stdTorus K).τ t) = diagMat K t :=
        Units.ext (Matrix.ext fun a b => stdTorus_apply K t a b)
      have ht2 : points K K ((stdTorus K).τ t)⁻¹ = diagMat K t⁻¹ := by
        rw [← map_inv]; exact Units.ext (Matrix.ext fun a b => stdTorus_apply K t⁻¹ a b)
      change ((points K K ((stdTorus K).τ t)).val * M *
          (points K K ((stdTorus K).τ t)⁻¹).val) i j = (character r t : K) * M i j at hc
      rw [ht1, ht2] at hc
      refine Eq.trans ?_ hc
      simp only [Matrix.mul_apply, Fin.sum_univ_two, diagMat_apply]
      fin_cases i <;> fin_cases j <;> simp
    have hdiag (i : Fin 2) : M i i = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) hr0
      have h1 := hact t i i
      have hcancel : (diagMat K t).val i i * (diagMat K t⁻¹).val i i = 1 := by
        fin_cases i <;> simp [diagMat_apply, Pi.inv_apply]
      rw [mul_right_comm, hcancel, one_mul] at h1
      have hc1 : (character r t : K) = (character (0 : Lattice 2) t : K) := by
        have hm := mul_right_cancel₀ hne (h1.symm.trans (one_mul (M i i)).symm)
        simpa [character] using hm
      exact ht (Units.ext hc1)
    have h01 : M 0 1 ≠ 0 := by
      intro h0
      apply hv0
      apply (lie K).injective
      ext i j
      rw [map_zero]
      fin_cases i <;> fin_cases j <;> simp [M, hdiag 0, hdiag 1, hlow, h0]
    rw [Finset.mem_singleton]
    by_contra hne
    obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
    have h1 := hact t 0 1
    have hch : (diagMat K t).val 0 0 * (diagMat K t⁻¹).val 1 1 = (character α₀ t : K) := by
      simp [diagMat_apply, character, α₀, Fin.prod_univ_two, zpow_neg, Pi.inv_apply]
    rw [mul_right_comm, hch] at h1
    exact ht (Units.ext (mul_right_cancel₀ h01 h1.symm))
  · intro hr
    rw [Finset.mem_singleton] at hr
    subst hr
    have hα0 : α₀ ≠ 0 := by change (![1, -1] : Lattice 2) ≠ 0; decide
    exact ⟨hα0, rootLie01 K, rootLie01_mem_subgroupLie K, rootLie01_ne_zero K,
      rootLie01_conj_torus K⟩

private theorem coroot_proof [Infinite K] (r : Lattice 2)
    (hr : r ∈ ({α₀} : Finset (Lattice 2))) :
    (stdFlag K).Coroot r α₀ := by
  rw [Finset.mem_singleton] at hr
  subst hr
  have hpair : pair α₀ α₀ = 2 := by
    change pair (![1, -1] : Lattice 2) (![1, -1] : Lattice 2) = 2; decide
  refine ⟨hpair, w0Pt K, fun (t : TorusPoints K 2) => ?_⟩
  apply (points K K).injective
  apply Units.ext; apply Matrix.ext; intro i j
  change (points K K ((w0Pt K)⁻¹ * (stdTorus K).τ t * w0Pt K)).val i j =
    (points K K ((stdTorus K).τ (t * cocharacter α₀ (character α₀ t)⁻¹))).val i j
  rw [map_mul, map_mul, w0Pt_inv, points_w0Pt]
  simp only [mul_apply, stdTorus_apply, diagMat_apply]
  fin_cases i <;> fin_cases j <;>
    simp [w0Mat, mkMat_val, α₀, cocharacter, character, Fin.prod_univ_two, zpow_neg]

private theorem longest_proof [Infinite K] : (stdFlag K).Longest w0Equiv := by
  refine ⟨w0Pt K, fun g => ?_, fun (t : TorusPoints K 2) => ?_⟩
  · change g ∈ upperSubgroup K ↔ (w0Pt K)⁻¹ * g * w0Pt K ∈ lowerSubgroup K
    rw [lower_eq_comap, Subgroup.mem_comap, conjugate_point]
    change g ∈ upperSubgroup K ↔ (w0Pt K)⁻¹ * ((w0Pt K)⁻¹ * g * w0Pt K) * w0Pt K ∈ upperSubgroup K
    have hmul : (w0Pt K)⁻¹ * ((w0Pt K)⁻¹ * g * w0Pt K) * w0Pt K = g := by
      rw [w0Pt_inv, ← mul_assoc, ← mul_assoc]
      have hsq : w0Pt K * w0Pt K = 1 := by
        conv_lhs => arg 1; rw [← w0Pt_inv]
        exact inv_mul_cancel _
      rw [hsq, one_mul, mul_assoc, hsq, mul_one]
    rw [hmul]
  · let t' : TorusPoints K 2 := ![t 1, t 0]
    refine ⟨t', ?_, fun (r : Lattice 2) => ?_⟩
    · apply (points K K).injective
      apply Units.ext; apply Matrix.ext; intro i j
      change (points K K ((w0Pt K)⁻¹ * (stdTorus K).τ t * w0Pt K)).val i j =
        (points K K ((stdTorus K).τ t')).val i j
      rw [map_mul, map_mul, w0Pt_inv, points_w0Pt]
      simp only [mul_apply, stdTorus_apply, diagMat_apply]
      fin_cases i <;> fin_cases j <;> simp [w0Mat, mkMat_val, t']
    · change character (w0Equiv r) t = character r t'
      simp only [character, Fin.prod_univ_two, w0Equiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, t']
      rw [mul_comm]

private theorem cascade_proof :
    Cascade (fun _ => α₀) ({α₀} : Finset (Lattice 2)) {α₀} := by
  have hhigh : Highest ({α₀} : Finset (Lattice 2)) α₀ :=
    ⟨Finset.mem_singleton_self _, fun b hb _ => Finset.mem_singleton.mp hb⟩
  have hfilt : ({α₀} : Finset (Lattice 2)).filter (fun b => pair b α₀ = 0) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    change pair (![1, -1] : Lattice 2) (![1, -1] : Lattice 2) ≠ 0; decide
  have hrest : Cascade (fun _ => α₀)
      (({α₀} : Finset (Lattice 2)).filter (fun b => pair b α₀ = 0)) ∅ := by
    rw [hfilt]; exact Cascade.empty
  exact Cascade.step hhigh hrest

def stdData [Infinite K] : (stdFlag K).Data where
  roots := {α₀}
  positive := fun r => (positive_root_iff K r).symm
  coroot := fun _ => α₀
  reflection := coroot_proof K
  w₀ := w0Equiv
  longest := longest_proof K
  cascade := {α₀}
  recursion := cascade_proof

section StandardComputations
variable [Infinite K]

/-- Coordinate projections on `P = ℤ²`. -/
def coord0 (x : Lattice 2) : ℤ := x 0
def coord1 (x : Lattice 2) : ℤ := x 1

theorem stdData_roots : (stdData K).roots = {α₀} := rfl
theorem stdData_cascade : (stdData K).cascade = {α₀} := rfl
theorem stdData_coroot : (stdData K).coroot α₀ = α₀ := rfl
theorem stdData_w0 (x : Lattice 2) : (stdData K).w₀ x = ![coord1 x, coord0 x] := rfl
theorem stdData_N : (stdData K).N = 1 := rfl

theorem stdData_mem_Γ (x : Lattice 2) :
    x ∈ (stdData K).Γ ↔ coord0 x + coord1 x = 0 := by
  let x' : (stdFlag K).P := x
  change x' ∈ (stdData K).Γ ↔ coord0 x + coord1 x = 0
  rw [(stdData K).mem_Γ]
  change x = -w0Equiv x ↔ coord0 x + coord1 x = 0
  constructor
  · intro h
    have h0 := congrFun h 0
    change coord0 x = -coord1 x at h0
    omega
  · intro h
    funext i; fin_cases i
    · change coord0 x = -coord1 x; omega
    · change coord1 x = -coord0 x; omega

theorem stdData_mem_Λ (x : Lattice 2) :
    x ∈ (stdData K).Λ ↔ ∃ k : ℕ, x = k • α₀ := by
  let x' : (stdFlag K).P := x
  change x' ∈ (stdData K).Λ ↔ ∃ k : ℕ, x = k • α₀
  rw [(stdData K).mem_Λ, ← (stdData K).mem_Γ]
  change x ∈ (stdData K).Γ ∧ _ ↔ _
  rw [stdData_mem_Γ]
  constructor
  · rintro ⟨hx, hdom⟩
    have h0 := hdom α₀ (Finset.mem_singleton_self _)
    change 0 ≤ pair x α₀ at h0
    rw [Lattice.pair, Fin.sum_univ_two] at h0
    change 0 ≤ coord0 x * 1 + coord1 x * (-1) at h0
    refine ⟨(coord0 x).toNat, ?_⟩
    funext i; fin_cases i
    · change coord0 x = (coord0 x).toNat * (1 : ℤ); omega
    · change coord1 x = (coord0 x).toNat * (-1 : ℤ); omega
  · rintro ⟨k, hk⟩
    have hx0 : coord0 x = k := by
      have := congrFun hk 0; simpa [coord0, α₀] using this
    have hx1 : coord1 x = -k := by
      have := congrFun hk 1; simpa [coord1, α₀] using this
    refine ⟨by omega, fun b hb => ?_⟩
    let b' : Lattice 2 := b
    have hb' : b' ∈ ({α₀} : Finset (Lattice 2)) := hb
    rw [Finset.mem_singleton] at hb'
    have hcor : (stdData K).coroot b = α₀ := rfl
    rw [hcor]
    change 0 ≤ pair x α₀
    rw [Lattice.pair, Fin.sum_univ_two]
    change 0 ≤ coord0 x * 1 + coord1 x * (-1)
    omega

theorem stdData_r : (stdData K).r = 1 := by
  change Module.finrank ℤ (stdData K).Γ = 1
  let e : (stdData K).Γ ≃ₗ[ℤ] ℤ :=
    { toFun := fun x => coord0 x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun k => ⟨(![k, -k] : Lattice 2), (stdData_mem_Γ K _).mpr (by
        change k + (-k) = 0; omega)⟩
      left_inv := fun x => Subtype.ext (by
        have h : coord0 x.val + coord1 x.val = 0 := (stdData_mem_Γ K x.val).mp x.prop
        change (![coord0 x.val, -coord0 x.val] : Lattice 2) = x.val
        funext i; fin_cases i
        · rfl
        · change -coord0 x.val = coord1 x.val; omega)
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_self]

theorem stdData_D : (stdData K).D = 2 := by
  rw [Flag.Data.D, stdData_N, stdData_r]

theorem stdData_orbit_invariants [IsAlgClosed K] :
    (stdData K).t₀ = 1 ∧ (stdData K).f = 0 :=
  ⟨t0_eq_one (stdData K), f_eq_zero (stdData K)⟩

end StandardComputations
end StandardFlag
end
end CharTwo.GL2
