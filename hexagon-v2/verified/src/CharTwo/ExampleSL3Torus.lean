import CharTwo.ExampleSL3Lie
import CharTwo.VertexTorusTransport
import CharTwo.SymbolSolvableFlag

/-!
# Diagonal maximal torus and triangular subgroups of SL₃

Construct the rank-two diagonal torus `diag(t₀, t₁, (t₀ t₁)⁻¹)` in `SL₃`,
prove its maximality over any infinite field, and define the upper-triangular
and lower-triangular subgroups together with their closedness, connectedness,
solvability, and intersection equal to the diagonal torus.
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice Polynomial
variable (K : Type) [Field K]

def diagMat (t : TorusPoints K 2) : Mat K :=
  .mk (Matrix.diagonal ![(t 0 : K), (t 1 : K), (((t 0 * t 1)⁻¹ : Kˣ) : K)]) (by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change (t 0 : K) * (t 1 : K) * (((t 0 * t 1)⁻¹ : Kˣ) : K) = 1
    rw [← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one])

theorem diagMat_apply (t : TorusPoints K 2) (i j : Fin 3) :
    diagMat K t i j =
      if i = j then ![(t 0 : K), (t 1 : K), (((t 0 * t 1)⁻¹ : Kˣ) : K)] i else 0 := by
  change Matrix.diagonal _ i j = _
  rw [Matrix.diagonal_apply]

def diagHom : TorusPoints K 2 →* Mat K where
  toFun := diagMat K
  map_one' := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [diagMat_apply]
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [diagMat_apply, mul_apply]
    fin_cases i <;> fin_cases j <;> simp [diagMat_apply, mul_inv_rev]
    ring

private theorem diag_mem_range_iff_aux (g : (group K).Point K) :
    g ∈ (((points K K).symm.toMonoidHom.comp (diagHom K)).range) ↔
      ∀ i j : Fin 3, i ≠ j → points K K g i j = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ i j hij
    change points K K ((points K K).symm (diagMat K t)) i j = 0
    rw [MulEquiv.apply_symm_apply, diagMat_apply, ite_eq_right hij]
  · intro hoff
    have hdet : points K K g 0 0 * points K K g 1 1 * points K K g 2 2 = 1 := by
      have h1 := (points K K g).prop
      rw [Matrix.det_fin_three] at h1
      simp only [hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide),
        hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide),
        mul_zero, zero_mul, add_zero, sub_zero] at h1
      exact h1
    have h0 : points K K g 0 0 ≠ 0 := fun h => by
      rw [h, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    have h1 : points K K g 1 1 ≠ 0 := fun h => by
      rw [h, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
    let t : TorusPoints K 2 := ![Units.mk0 _ h0, Units.mk0 _ h1]
    refine ⟨t, (points K K).injective ?_⟩
    rw [show (points K K) (((points K K).symm.toMonoidHom.comp (diagHom K)) t) = diagMat K t from
      MulEquiv.apply_symm_apply _ _]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [diagMat_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      fin_cases i
      · rfl
      · rfl
      · change (((Units.mk0 _ h0 * Units.mk0 _ h1)⁻¹ : Kˣ) : K) = points K K g 2 2
        have hinv : (points K K g 0 0 * points K K g 1 1)⁻¹ = points K K g 2 2 :=
          inv_eq_of_mul_eq_one_right hdet
        rw [← hinv, Units.val_inv_eq_inv_val, Units.val_mul]
        rfl
    · rw [ite_eq_right hij, hoff i j hij]

private theorem eval_poly_diag (p : Poly K) :
    ∃ (S : Finset (Lattice 2)) (c : Lattice 2 → K),
      ∀ t : TorusPoints K 2,
        ((points K K).symm (diagMat K t)).eval (quotient K p) =
          ∑ m ∈ S, c m * (character m t : K) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    by_cases hoff : ∃ i j : Fin 3, i ≠ j ∧ d (i, j) ≠ 0
    · refine ⟨∅, fun _ => 0, fun t => ?_⟩
      rw [Finset.sum_empty]
      change MvPolynomial.aeval (fun p : Index => diagMat K t p.1 p.2)
        (MvPolynomial.monomial d r) = 0
      rw [MvPolynomial.aeval_monomial]
      obtain ⟨i, j, hij, hne⟩ := hoff
      have h0 : (diagMat K t i j) ^ d (i, j) = 0 := by
        rw [diagMat_apply, ite_eq_right hij, zero_pow hne]
      have hmem : (i, j) ∈ d.support := Finsupp.mem_support_iff.mpr hne
      rw [Finsupp.prod, Finset.prod_eq_zero hmem h0, mul_zero]
    · push Not at hoff
      let m : Lattice 2 :=
        ![(d (0, 0) : ℤ) - (d (2, 2) : ℤ), (d (1, 1) : ℤ) - (d (2, 2) : ℤ)]
      refine ⟨{m}, fun _ => r, fun t => ?_⟩
      rw [Finset.sum_singleton]
      change MvPolynomial.aeval (fun p : Index => diagMat K t p.1 p.2)
        (MvPolynomial.monomial d r) = _
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self_apply]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · have hprod : ∏ p : Fin 3 × Fin 3, diagMat K t p.1 p.2 ^ d p =
            (t 0 : K) ^ d (0, 0) * (t 1 : K) ^ d (1, 1) *
              (((t 0 * t 1)⁻¹ : Kˣ) : K) ^ d (2, 2) := by
          rw [Fintype.prod_prod_type]
          simp only [Fin.prod_univ_three, diagMat_apply, hoff 0 1 (by decide), hoff 0 2 (by decide),
            hoff 1 0 (by decide), hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide),
            pow_zero, mul_one, one_mul, ite_true]
          rfl
        rw [hprod, character, Fin.prod_univ_two, Units.val_mul]
        change (t 0 : K) ^ d (0, 0) * (t 1 : K) ^ d (1, 1) *
            (((t 0 * t 1)⁻¹ : Kˣ) : K) ^ d (2, 2) =
          ((t 0 ^ ((d (0, 0) : ℤ) - (d (2, 2) : ℤ)) : Kˣ) : K) *
            ((t 1 ^ ((d (1, 1) : ℤ) - (d (2, 2) : ℤ)) : Kˣ) : K)
        have hcast :
            t 0 ^ d (0, 0) * t 1 ^ d (1, 1) * (t 0 * t 1)⁻¹ ^ d (2, 2) =
              t 0 ^ ((d (0, 0) : ℤ) - (d (2, 2) : ℤ)) *
                t 1 ^ ((d (1, 1) : ℤ) - (d (2, 2) : ℤ)) := by
          simp only [zpow_sub, zpow_natCast, mul_inv_rev, mul_pow, inv_pow]
          rw [mul_comm (t 1 ^ d (2, 2))⁻¹ (t 0 ^ d (2, 2))⁻¹]
          ac_rfl
        have hval := congrArg (fun u : Kˣ => (u : K)) hcast
        simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hval
      · intro p _; rw [pow_zero]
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
    have hnot : ¬ ∀ i j : Fin 3, i ≠ j → points K K g i j = 0 :=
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
    · refine ⟨entry K 1 1, fun t => ?_⟩
      change ((points K K).symm (diagMat K t)).eval (entry K 1 1) = (t 1 : K)
      rw [points_symm_eval, diagMat_apply]; simp

theorem mem_stdTorus_iff (g : (group K).Point K) :
    g ∈ (stdTorus K).τ.range ↔ ∀ i j : Fin 3, i ≠ j → points K K g i j = 0 :=
  diag_mem_range_iff_aux K g

theorem stdTorus_apply (t : TorusPoints K 2) (i j : Fin 3) :
    points K K ((stdTorus K).τ t) i j = diagMat K t i j := by
  change points K K ((points K K).symm (diagMat K t)) i j = _
  rw [MulEquiv.apply_symm_apply]

theorem stdTorus_maximal [Infinite K] : (stdTorus K).Maximal := by
  intro l S hle
  apply le_antisymm _ hle
  intro g hg
  rw [mem_stdTorus_iff]
  obtain ⟨a, ha0, ha1⟩ : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
    classical
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  let u : Kˣ := Units.mk0 a ha0
  have hcomm (t : TorusPoints K 2) :
      diagMat K t * points K K g = points K K g * diagMat K t := by
    have ht : (stdTorus K).τ t ∈ S.τ.range := hle ⟨t, rfl⟩
    obtain ⟨s₁, hs₁⟩ := ht
    obtain ⟨s₂, hs₂⟩ := hg
    have hc : (stdTorus K).τ t * g = g * (stdTorus K).τ t := by
      rw [← hs₁, ← hs₂, ← map_mul, ← map_mul, mul_comm s₁ s₂]
    have h := congrArg (points K K) hc
    rw [map_mul, map_mul] at h
    have ht' : points K K ((stdTorus K).τ t) = diagMat K t :=
      Matrix.SpecialLinearGroup.ext _ _ (stdTorus_apply K t)
    rwa [ht'] at h
  have kill (t : TorusPoints K 2) (i j : Fin 3) (hdiff : diagMat K t i i ≠ diagMat K t j j) :
      points K K g i j = 0 := by
    have he := congrArg (fun M : Mat K => M i j) (hcomm t)
    rw [mul_apply, mul_apply] at he
    have hl : diagMat K t i i * points K K g i j = points K K g i j * diagMat K t j j := by
      fin_cases i <;> fin_cases j <;> simp [diagMat_apply] at he ⊢ <;> exact he
    have hz : (diagMat K t i i - diagMat K t j j) * points K K g i j = 0 := by
      rw [sub_mul, hl, mul_comm, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hdiff)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact kill ![u, 1] 0 1 (by simp [diagMat_apply, u, ha1])
  · exact kill ![u, u⁻¹] 0 2 (by simp [diagMat_apply, u, ha1])
  · exact kill ![u, 1] 1 0 (by simp [diagMat_apply, u, ha1.symm])
  · exact absurd rfl hij
  · exact kill ![u⁻¹, u] 1 2 (by simp [diagMat_apply, u, ha1])
  · exact kill ![u, u⁻¹] 2 0 (by simp [diagMat_apply, u, ha1.symm])
  · exact kill ![u⁻¹, u] 2 1 (by simp [diagMat_apply, u, ha1.symm])
  · exact absurd rfl hij

def upperSubgroup : Subgroup ((group K).Point K) where
  carrier := {g | points K K g 1 0 = 0 ∧ points K K g 2 0 = 0 ∧ points K K g 2 1 = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, mul_apply, hx.1, hy.1, hy.2.1]; ring
    · rw [map_mul, mul_apply, hx.2.1, hx.2.2, hy.1, hy.2.1]; ring
    · rw [map_mul, mul_apply, hx.2.1, hx.2.2, hy.2.2]; ring
  inv_mem' {x} hx := by
    have hdet : points K K x 0 0 * points K K x 1 1 * points K K x 2 2 = 1 := by
      have h1 := (points K K x).prop
      rw [Matrix.det_fin_three] at h1
      simp only [hx.1, hx.2.1, hx.2.2, mul_zero, zero_mul, add_zero, sub_zero] at h1
      exact h1
    have h1 : points K K x 1 1 ≠ 0 := fun h => by
      rw [h, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
    have h2 : points K K x 2 2 ≠ 0 := fun h => by
      rw [h, mul_zero] at hdet; exact zero_ne_one hdet
    have hm : points K K x * points K K x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have e20 : points K K x⁻¹ 2 0 = 0 := by
      have e := congrArg (fun M : Mat K => M 2 0) hm
      rw [mul_apply, hx.2.1, hx.2.2] at e
      simp only [zero_mul, zero_add] at e
      exact (mul_eq_zero.mp (e.trans (by simp))).resolve_left h2
    have e10 : points K K x⁻¹ 1 0 = 0 := by
      have e := congrArg (fun M : Mat K => M 1 0) hm
      rw [mul_apply, hx.1, e20] at e
      simp only [zero_mul, mul_zero, zero_add, add_zero] at e
      exact (mul_eq_zero.mp (e.trans (by simp))).resolve_left h1
    have e21 : points K K x⁻¹ 2 1 = 0 := by
      have e := congrArg (fun M : Mat K => M 2 1) hm
      rw [mul_apply, hx.2.1, hx.2.2] at e
      simp only [zero_mul, zero_add] at e
      exact (mul_eq_zero.mp (e.trans (by simp))).resolve_left h2
    exact ⟨e10, e20, e21⟩

def lowerSubgroup : Subgroup ((group K).Point K) where
  carrier := {g | points K K g 0 1 = 0 ∧ points K K g 0 2 = 0 ∧ points K K g 1 2 = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, mul_apply, hx.1, hx.2.1, hy.1]; ring
    · rw [map_mul, mul_apply, hx.1, hx.2.1, hy.2.1, hy.2.2]; ring
    · rw [map_mul, mul_apply, hx.2.2, hy.2.1, hy.2.2]; ring
  inv_mem' {x} hx := by
    have hdet : points K K x 0 0 * points K K x 1 1 * points K K x 2 2 = 1 := by
      have h1 := (points K K x).prop
      rw [Matrix.det_fin_three] at h1
      simp only [hx.1, hx.2.1, hx.2.2, mul_zero, zero_mul, add_zero, sub_zero] at h1
      exact h1
    have h0 : points K K x 0 0 ≠ 0 := fun h => by
      rw [h, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    have h1 : points K K x 1 1 ≠ 0 := fun h => by
      rw [h, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
    have hm : points K K x * points K K x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have e02 : points K K x⁻¹ 0 2 = 0 := by
      have e := congrArg (fun M : Mat K => M 0 2) hm
      rw [mul_apply, hx.1, hx.2.1] at e
      simp only [zero_mul, add_zero] at e
      exact (mul_eq_zero.mp (e.trans (by simp))).resolve_left h0
    have e01 : points K K x⁻¹ 0 1 = 0 := by
      have e := congrArg (fun M : Mat K => M 0 1) hm
      rw [mul_apply, hx.1, hx.2.1] at e
      simp only [zero_mul, add_zero] at e
      exact (mul_eq_zero.mp (e.trans (by simp))).resolve_left h0
    have e12 : points K K x⁻¹ 1 2 = 0 := by
      have e := congrArg (fun M : Mat K => M 1 2) hm
      rw [mul_apply, hx.2.2, e02] at e
      simp only [zero_mul, mul_zero, zero_add, add_zero] at e
      exact (mul_eq_zero.mp (e.trans (by simp))).resolve_left h1
    exact ⟨e01, e02, e12⟩

theorem torus_le_upper : (stdTorus K).τ.range ≤ upperSubgroup K := by
  rintro _ ⟨t, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [stdTorus_apply, diagMat_apply]

theorem upper_inf_lower : upperSubgroup K ⊓ lowerSubgroup K = (stdTorus K).τ.range := by
  ext g
  rw [Subgroup.mem_inf, mem_stdTorus_iff]
  constructor
  · rintro ⟨hu, hl⟩ i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hl.1
    · exact hl.2.1
    · exact hu.1
    · exact absurd rfl hij
    · exact hl.2.2
    · exact hu.2.1
    · exact hu.2.2
    · exact absurd rfl hij
  · intro h
    exact ⟨⟨h 1 0 (by decide), h 2 0 (by decide), h 2 1 (by decide)⟩,
      ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩⟩

theorem upper_closed : (group K).Closed (upperSubgroup K : Set ((group K).Point K)) := by
  intro g hg
  have hnot : ¬ (points K K g 1 0 = 0 ∧ points K K g 2 0 = 0 ∧ points K K g 2 1 = 0) := hg
  by_cases h10 : points K K g 1 0 = 0
  · by_cases h20 : points K K g 2 0 = 0
    · have h21 : points K K g 2 1 ≠ 0 := fun h => hnot ⟨h10, h20, h⟩
      exact ⟨fun x => x.eval (entry K 2 1), ⟨1, fun _ => entry K 2 1, fun _ => 1, fun _ => by simp⟩,
        h21, fun x hx => hx.2.2⟩
    · exact ⟨fun x => x.eval (entry K 2 0), ⟨1, fun _ => entry K 2 0, fun _ => 1, fun _ => by simp⟩,
        h20, fun x hx => hx.2.1⟩
  · exact ⟨fun x => x.eval (entry K 1 0), ⟨1, fun _ => entry K 1 0, fun _ => 1, fun _ => by simp⟩,
      h10, fun x hx => hx.1⟩

theorem upper_solvable : Group.IsSolvable (upperSubgroup K) := by
  let π : Symbol.Action K (upperSubgroup K) (Fin 3 → K) :=
    { toFun := fun g => (points K K g.val).val.mulVecLin
      map_one' := by
        apply LinearMap.ext; intro v; ext i
        change ((points K K 1).val.mulVec v) i = v i
        rw [map_one]
        simp
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v; ext i
        change ((points K K (g.val * h.val)).val.mulVec v) i =
          ((points K K g.val).val.mulVec ((points K K h.val).val.mulVec v)) i
        rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec] }
  let W : ℕ → Submodule K (Fin 3 → K)
    | 0 => ⊤
    | 1 => Submodule.span K {Pi.single 0 1, Pi.single 1 1}
    | 2 => Submodule.span K {Pi.single 0 1}
    | _ + 3 => ⊥
  have mem1 (v : Fin 3 → K) : v ∈ W 1 ↔ v 2 = 0 := by
    constructor
    · intro hv
      refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun c _ _ ha => by simp [ha]) hv
      rintro _ (rfl | rfl) <;> simp
    · intro hv2
      have hv : v = v 0 • Pi.single (0 : Fin 3) (1 : K) + v 1 • Pi.single (1 : Fin 3) (1 : K) := by
        ext i; fin_cases i <;> simp [hv2]
      rw [hv]
      exact (W 1).add_mem ((W 1).smul_mem _ (Submodule.subset_span (by simp)))
        ((W 1).smul_mem _ (Submodule.subset_span (by simp)))
  have mem2 (v : Fin 3 → K) : v ∈ W 2 ↔ v 1 = 0 ∧ v 2 = 0 := by
    constructor
    · intro hv
      refine Submodule.span_induction ?_ ⟨rfl, rfl⟩
        (fun _ _ _ _ ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
        (fun c _ _ ha => ⟨by simp [ha.1], by simp [ha.2]⟩) hv
      rintro _ rfl; simp
    · rintro ⟨hv1, hv2⟩
      have hv : v = v 0 • Pi.single (0 : Fin 3) (1 : K) := by
        ext i; fin_cases i <;> simp [hv1, hv2]
      rw [hv]
      exact (W 2).smul_mem _ (Submodule.subset_span (by simp))
  have hchain : Symbol.Chain π W 3 := by
    refine ⟨?_, ?_, rfl, ?_⟩
    · intro i g v hv
      match i with
      | 0 => exact Submodule.mem_top
      | 1 =>
        rw [mem1] at hv ⊢
        change ∑ j : Fin 3, points K K g.val 2 j * v j = 0
        rw [Fin.sum_univ_three, g.prop.2.1, g.prop.2.2, hv]; ring
      | 2 =>
        rw [mem2] at hv ⊢
        refine ⟨?_, ?_⟩
        · change ∑ j : Fin 3, points K K g.val 1 j * v j = 0
          rw [Fin.sum_univ_three, g.prop.1, hv.1, hv.2]; ring
        · change ∑ j : Fin 3, points K K g.val 2 j * v j = 0
          rw [Fin.sum_univ_three, g.prop.2.1, g.prop.2.2, hv.2]; ring
      | _ + 3 =>
        rw [Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]
    · intro i j hij
      match i, j with
      | 0, _ => exact le_top
      | 1, 0 => omega
      | 1, 1 => exact le_rfl
      | 1, 2 => intro v hv; exact (mem1 v).mpr ((mem2 v).mp hv).2
      | 1, _ + 3 => exact bot_le
      | 2, 0 | 2, 1 => omega
      | 2, 2 => exact le_rfl
      | 2, _ + 3 => exact bot_le
      | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 => omega
      | _ + 3, _ + 3 => exact le_rfl
    · intro i hi
      match i with
      | 0 => simp [W]
      | 1 =>
        have e : W 1 ≃ₗ[K] (Fin 2 → K) :=
          { toFun := fun v => ![v.val 0, v.val 1]
            map_add' := fun _ _ => by ext k; fin_cases k <;> rfl
            map_smul' := fun _ _ => by ext k; fin_cases k <;> rfl
            invFun := fun u => ⟨![u 0, u 1, 0], (mem1 _).mpr rfl⟩
            left_inv := fun v => Subtype.ext (by
              ext k; fin_cases k <;> simp [(mem1 v.val).mp v.prop])
            right_inv := fun u => by ext k; fin_cases k <;> rfl }
        rw [e.finrank_eq]; simp
      | 2 =>
        have e : W 2 ≃ₗ[K] K :=
          { toFun := fun v => v.val 0
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun c => ⟨![c, 0, 0], (mem2 _).mpr ⟨rfl, rfl⟩⟩
            left_inv := fun v => Subtype.ext (by
              have h := (mem2 v.val).mp v.prop
              ext k; fin_cases k <;> simp [h.1, h.2])
            right_inv := fun _ => rfl }
        rw [e.finrank_eq]; simp
      | 3 => simp [W]
      | _ + 4 => omega
  refine hchain.solvable fun g h heq => Subtype.ext ((points K K).injective ?_)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hv := congrFun (LinearMap.congr_fun heq (Pi.single j 1)) i
  change ((points K K g.val).val.mulVec (Pi.single j 1)) i =
    ((points K K h.val).val.mulVec (Pi.single j 1)) i at hv
  simpa [Matrix.mulVec_single] using hv

private def upperUniPath (a b c : K) : Mat K[X] :=
  .mk !![1, X * C a, X * C c; 0, 1, X * C b; 0, 0, 1] (by
    rw [Matrix.det_fin_three]; simp)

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

theorem upper_connected [Infinite K] :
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
      have hm : x ∈ (upperSubgroup K : Set _) ∩ U ∩ V := ⟨⟨torus_le_upper K hx, hxU⟩, hxV⟩
      exact Set.notMem_empty x (disj ▸ hm)
    have hTsub : ((stdTorus K).τ.range : Set _) ⊆ U ∪ V := fun x hx => cover (torus_le_upper K hx)
    have hTU : ((stdTorus K).τ.range : Set _) ⊆ U := by
      rcases htorus.2 U V hU hV hTsub hdisjT with h | h
      · exact h
      · exact absurd (h ⟨1, map_one _⟩) ho
    intro g hg
    by_contra hn
    have hdet : points K K g 0 0 * points K K g 1 1 * points K K g 2 2 = 1 := by
      have h1 := (points K K g).prop
      rw [Matrix.det_fin_three] at h1
      simp only [hg.1, hg.2.1, hg.2.2, mul_zero, zero_mul, add_zero, sub_zero] at h1
      exact h1
    have h0 : points K K g 0 0 ≠ 0 := fun h => by
      rw [h, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    have h1 : points K K g 1 1 ≠ 0 := fun h => by
      rw [h, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
    let t : (group K).Point K := (stdTorus K).τ ![Units.mk0 _ h0, Units.mk0 _ h1]
    have htT : t ∈ (stdTorus K).τ.range := ⟨_, rfl⟩
    have htU : t ∈ U := hTU htT
    have htV : t ∉ V := fun hv => Set.notMem_empty t (disj ▸ ⟨⟨torus_le_upper K htT, htU⟩, hv⟩)
    have ht_entry (i j : Fin 3) : points K K t i j =
        diagMat K ![Units.mk0 _ h0, Units.mk0 _ h1] i j := stdTorus_apply K _ i j
    let u : (group K).Point K := t⁻¹ * g
    have hu_mat : ∀ i j : Fin 3, points K K u i j =
        !![1, points K K u 0 1, points K K u 0 2;
           0, 1, points K K u 1 2;
           0, 0, 1] i j := by
      have hu_up : u ∈ upperSubgroup K :=
        (upperSubgroup K).mul_mem ((upperSubgroup K).inv_mem (torus_le_upper K htT)) hg
      have hmul : points K K t * points K K u = points K K g := by
        rw [← map_mul, mul_inv_cancel_left]
      have hd0 : points K K u 0 0 = 1 := by
        have e := congrArg (fun M : Mat K => M 0 0) hmul
        rw [mul_apply, ht_entry, ht_entry, ht_entry] at e
        simp only [diagMat_apply, ite_true, ite_false, Fin.reduceEq, zero_mul, add_zero,
          Matrix.cons_val_zero, Units.val_mk0] at e
        exact mul_left_cancel₀ h0 (e.trans (mul_one _).symm)
      have hd1 : points K K u 1 1 = 1 := by
        have e := congrArg (fun M : Mat K => M 1 1) hmul
        rw [mul_apply, ht_entry, ht_entry, ht_entry] at e
        simp only [diagMat_apply, ite_true, ite_false, Fin.reduceEq, zero_mul, add_zero, zero_add,
          Matrix.cons_val_one, Matrix.cons_val_zero, Units.val_mk0] at e
        exact mul_left_cancel₀ h1 (e.trans (mul_one _).symm)
      have hd2 : points K K u 2 2 = 1 := by
        have hdu := (points K K u).prop
        rw [Matrix.det_fin_three] at hdu
        simp only [hu_up.1, hu_up.2.1, hu_up.2.2, hd0, hd1, mul_zero, zero_mul,
          add_zero, sub_zero, one_mul] at hdu
        exact hdu
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [hd0, hd1, hd2, hu_up.1, hu_up.2.1, hu_up.2.2]
    let p : (group K).Point K[X] :=
      base K[X] t * (points K K[X]).symm (upperUniPath K (points K K u 0 1)
        (points K K u 1 2) (points K K u 0 2))
    have hp_at (s : K) : points K K (Point.extend (atScalar K s) p) =
        points K K t * Matrix.SpecialLinearGroup.map (atScalar K s).toRingHom
          (upperUniPath K (points K K u 0 1) (points K K u 1 2) (points K K u 0 2)) := by
      have h1' : Point.extend (atScalar K s) p =
          t * Point.extend (atScalar K s) ((points K K[X]).symm (upperUniPath K
            (points K K u 0 1) (points K K u 1 2) (points K K u 0 2))) := by
        rw [map_mul, extend_base]
        rfl
      rw [h1', map_mul]
      congr 1
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change (atScalar K s) (((points K K[X]).symm _).eval (entry K i j)) = _
      rw [points_symm_eval]
      rfl
    have hp_mem (s : K) : Point.extend (atScalar K s) p ∈ upperSubgroup K := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hp_at s, mul_apply, ht_entry, ht_entry, ht_entry]
        simp [diagMat_apply, upperUniPath]
      · rw [hp_at s, mul_apply, ht_entry, ht_entry, ht_entry]
        simp [diagMat_apply, upperUniPath]
      · rw [hp_at s, mul_apply, ht_entry, ht_entry, ht_entry]
        simp [diagMat_apply, upperUniPath]
    have hp0 : Point.extend (atScalar K (0 : K)) p = t := by
      apply (points K K).injective
      rw [hp_at]
      have h1u : Matrix.SpecialLinearGroup.map (atScalar K (0 : K)).toRingHom
          (upperUniPath K (points K K u 0 1) (points K K u 1 2) (points K K u 0 2)) = 1 := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        change (atScalar K (0 : K)) (upperUniPath K _ _ _ i j) = _
        rw [atScalar_apply]
        fin_cases i <;> fin_cases j <;> simp [upperUniPath]
      rw [h1u, mul_one]
    have hp1 : Point.extend (atScalar K (1 : K)) p = g := by
      apply (points K K).injective
      rw [hp_at]
      have h1u : Matrix.SpecialLinearGroup.map (atScalar K (1 : K)).toRingHom
          (upperUniPath K (points K K u 0 1) (points K K u 1 2) (points K K u 0 2)) =
          points K K u := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        rw [hu_mat i j]
        change (atScalar K (1 : K)) (upperUniPath K _ _ _ i j) = _
        rw [atScalar_apply]
        fin_cases i <;> fin_cases j <;> simp [upperUniPath]
      rw [h1u, ← map_mul, mul_inv_cancel_left]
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
    have he : (1 : (group K).Point K) ∈ (upperSubgroup K : Set _) ∩ U ∩ V :=
      ⟨⟨(upperSubgroup K).one_mem, h'⟩, h⟩
    exact Set.notMem_empty _ (disj ▸ he)
  · exact Or.inl (side U V hU hV cover disj h)

end
end CharTwo.SL3
