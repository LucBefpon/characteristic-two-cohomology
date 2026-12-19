import CharTwo.HighestTransverse
import CharTwo.VertexTorusMaximal
import CharTwo.PerpProjection
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Polynomials on `V_-`, Zariski density of `B · X̄`, and the subtorus `T₀ = Ann_T Γ`

1. `Q_B F` is the subalgebra of `G.Q = k[g]` consisting of polynomials factoring
   through the quotient `g → V_- = g / Lie B`. It is canonically isomorphic to a
   polynomial algebra in `d.N` variables (`Q_B_equiv`), stable under `B` and under
   taking homogeneous components.
2. A characteristic-free Jacobian criterion (`mvPolynomial_aeval_injective_of_linear_surjective`)
   together with `eq:transverse` (`HighestTransverse.transverse`) proves that the
   `B`-orbit `B · X̄` is Zariski dense in `V_-` (`borel_orbit_dense_Vminus`).
3. `T₀ d := Ann_T Γ` is a closed subtorus of `F.T` of rank `F.rank - d.r` (`T₀_torus`).
-/
namespace CharTwo.Highest
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data CharTwo.Lattice MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]

/-! ### 1. Characteristic-free Jacobian injectivity criterion -/

section Jacobian

omit [CharP K 2] in
private theorem mvPolynomial_eq_zero_of_aeval_fin {n : ℕ} [Infinite K]
    (q : MvPolynomial (Fin n) K) (h : ∀ w : Fin n → K, aeval w q = 0) : q = 0 := by
  induction n with
  | zero =>
    have hc0 : q = C (constantCoeff q) := by
      apply MvPolynomial.ext
      intro d
      have hd0 : d = 0 := by ext i; exact Fin.elim0 i
      subst hd0
      rw [coeff_C, ite_eq_left rfl, ← constantCoeff_eq]
    have h0 := h Fin.elim0
    rw [hc0, aeval_C, Algebra.algebraMap_self_apply] at h0
    rw [hc0, h0, map_zero]
  | succ n ih =>
    let r : Polynomial (MvPolynomial (Fin n) K) := finSuccEquiv K n q
    have hr0 : r = 0 := by
      by_contra hne
      have hcoeff (k : ℕ) : r.coeff k = 0 := by
        apply ih
        intro w
        let φ : Polynomial (MvPolynomial (Fin n) K) →ₐ[K] Polynomial K :=
          Polynomial.mapAlgHom (aeval w : MvPolynomial (Fin n) K →ₐ[K] K)
        have hφ0 : φ r = 0 := by
          apply Polynomial.funext
          intro c
          rw [Polynomial.eval_zero]
          have hev : (φ r).eval c = aeval (Fin.cons c w) q := by
            have hcomp : ((Polynomial.aeval c).comp φ).comp (finSuccEquiv K n).toAlgHom =
                (aeval (Fin.cons c w) : MvPolynomial (Fin (n + 1)) K →ₐ[K] K) := by
              apply MvPolynomial.algHom_ext
              intro i
              refine Fin.cases ?_ ?_ i
              · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
                  finSuccEquiv_X_zero, aeval_X, Fin.cons_zero]
                change Polynomial.aeval c (Polynomial.map (aeval w).toRingHom Polynomial.X) = c
                rw [Polynomial.map_X, Polynomial.aeval_X]
              · intro j
                rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
                  finSuccEquiv_X_succ, aeval_X, Fin.cons_succ]
                change Polynomial.aeval c (Polynomial.map (aeval w).toRingHom (Polynomial.C (X j))) = w j
                rw [Polynomial.map_C, Polynomial.aeval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                  aeval_X, Algebra.algebraMap_self_apply]
            exact AlgHom.congr_fun hcomp q
          rw [hev]
          exact h (Fin.cons c w)
        have hck := congrArg (fun p : Polynomial K => p.coeff k) hφ0
        change (Polynomial.map (aeval w).toRingHom r).coeff k = 0 at hck
        simpa [Polynomial.coeff_map] using hck
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (hcoeff r.natDegree)
    exact (finSuccEquiv K n).injective (hr0.trans (map_zero _).symm)

omit [CharP K 2] in
/-- Over an infinite field, an `MvPolynomial` vanishing on all points of `K^ι` is zero. -/
theorem mvPolynomial_eq_zero_of_aeval {ι : Type} [Fintype ι] [Infinite K]
    (p : MvPolynomial ι K) (h : ∀ v : ι → K, aeval v p = 0) : p = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hq : rename e p = 0 := mvPolynomial_eq_zero_of_aeval_fin _ fun w => by
    rw [aeval_rename]
    exact h (w ∘ e)
  exact (rename_injective e e.injective) (hq.trans (map_zero _).symm)

omit [CharP K 2] in
private theorem min_deg_mul_le {κ : Type} (p q : MvPolynomial κ K) (m n : ℕ)
    (hp : ∀ e ∈ p.support, m ≤ Finsupp.degree e)
    (hq : ∀ e ∈ q.support, n ≤ Finsupp.degree e) :
    ∀ e ∈ (p * q).support, m + n ≤ Finsupp.degree e := by
  classical
  intro e he
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul p q he)
  rw [map_add]
  exact Nat.add_le_add (hp u hu) (hq v hv)

omit [CharP K 2] in
private theorem homogeneousComponent_mul_of_min_deg {κ : Type} (p q : MvPolynomial κ K)
    (m n : ℕ)
    (hp : ∀ e ∈ p.support, m ≤ Finsupp.degree e)
    (hq : ∀ e ∈ q.support, n ≤ Finsupp.degree e) :
    homogeneousComponent (m + n) (p * q) =
      homogeneousComponent m p * homogeneousComponent n q := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [coeff_homogeneousComponent]
  by_cases hdeg : Finsupp.degree e = m + n
  · rw [ite_eq_left hdeg, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have hadd := Finset.mem_antidiagonal.mp huv
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hpu : p.coeff uv.1 = 0
    · rw [hpu, zero_mul]
      split_ifs <;> simp
    · by_cases hqv : q.coeff uv.2 = 0
      · rw [hqv, mul_zero]
        split_ifs <;> simp
      · have h1 := hp uv.1 (MvPolynomial.mem_support_iff.mpr hpu)
        have h2 := hq uv.2 (MvPolynomial.mem_support_iff.mpr hqv)
        have hsum : Finsupp.degree uv.1 + Finsupp.degree uv.2 = m + n := by
          rw [← map_add, hadd, hdeg]
        have hu : Finsupp.degree uv.1 = m := by omega
        have hv : Finsupp.degree uv.2 = n := by omega
        rw [ite_eq_left hu, ite_eq_left hv]
  · rw [ite_eq_right hdeg]
    symm
    have hhom : (homogeneousComponent m p * homogeneousComponent n q).IsHomogeneous (m + n) :=
      (homogeneousComponent_isHomogeneous m p).mul (homogeneousComponent_isHomogeneous n q)
    exact hhom.coeff_eq_zero hdeg

omit [CharP K 2] in
private theorem aeval_monomial_min_deg {ι κ : Type} (Φ : ι → MvPolynomial κ K)
    (h0 : ∀ i, constantCoeff (Φ i) = 0) (d : ι →₀ ℕ) (c : K) :
    (∀ e ∈ (aeval Φ (monomial d c)).support,
      Finsupp.degree d ≤ Finsupp.degree e) ∧
    homogeneousComponent (Finsupp.degree d) (aeval Φ (monomial d c)) =
      aeval (fun i => homogeneousComponent 1 (Φ i)) (monomial d c) := by
  classical
  have hΦ1 (i : ι) : ∀ e ∈ (Φ i).support, 1 ≤ Finsupp.degree e := by
    intro e he
    by_contra hlt
    have hze : Finsupp.degree e = 0 := by omega
    have he0 : e = 0 := by
      ext j
      by_cases hj : j ∈ e.support
      · have hle : e j ≤ Finsupp.degree e :=
          Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) hj
        change e j = 0; omega
      · exact Finsupp.notMem_support_iff.mp hj
    subst he0
    exact MvPolynomial.mem_support_iff.mp he ((constantCoeff_eq (Φ i)).symm.trans (h0 i))
  induction d using Finsupp.induction with
  | zero =>
    constructor
    · intro e _; exact Nat.zero_le _
    · rw [map_zero, monomial_zero', aeval_C, aeval_C, ← C_eq_algebraMap,
        homogeneousComponent_of_mem (isHomogeneous_C _ _), ite_eq_left rfl]
  | single_add i k d hi hk ih =>
    have hmon : monomial (Finsupp.single i k + d) c = X i ^ k * monomial d c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    have hsum_deg : Finsupp.degree (Finsupp.single i k + d) = k + Finsupp.degree d := by
      rw [map_add, Finsupp.degree_single]
    have hpow : ∀ n : ℕ,
        (∀ e ∈ (Φ i ^ n).support, n ≤ Finsupp.degree e) ∧
        homogeneousComponent n (Φ i ^ n) = (homogeneousComponent 1 (Φ i)) ^ n := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun _ _ => Nat.zero_le _, ?_⟩
        rw [pow_zero, pow_zero, homogeneousComponent_of_mem (isHomogeneous_one κ K), ite_eq_left rfl]
      | succ n ihn =>
        rw [pow_succ, pow_succ]
        refine ⟨min_deg_mul_le _ _ n 1 ihn.1 (hΦ1 i), ?_⟩
        rw [homogeneousComponent_mul_of_min_deg _ _ n 1 ihn.1 (hΦ1 i), ihn.2]
    rw [hmon, map_mul (aeval Φ), map_pow (aeval Φ), aeval_X,
      map_mul (aeval (fun i => homogeneousComponent 1 (Φ i))),
      map_pow (aeval (fun i => homogeneousComponent 1 (Φ i))), aeval_X, hsum_deg]
    exact ⟨min_deg_mul_le _ _ k _ (hpow k).1 ih.1,
      (homogeneousComponent_mul_of_min_deg _ _ k _ (hpow k).1 ih.1).trans
        (by rw [(hpow k).2, ih.2])⟩

omit [CharP K 2] in
private theorem aeval_homogeneousComponent_one {κ : Type} [Fintype κ]
    (p : MvPolynomial κ K) (v : κ → K) :
    aeval v (homogeneousComponent 1 p) =
      ∑ j : κ, p.coeff (Finsupp.single j 1) * v j := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  have hsingle (e : κ →₀ ℕ) (he : Finsupp.degree e = 1) :
      ∃ j : κ, e = Finsupp.single j 1 := by
    have hne : e.support.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      simp [Finsupp.degree_apply, hem] at he
    obtain ⟨j, hj⟩ := hne
    have hge : 1 ≤ e j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hle : e j ≤ 1 := by
      rw [← he]
      exact Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) hj
    have hej : e j = 1 := le_antisymm hle hge
    refine ⟨j, ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij; simp [hej]
    · rw [Finsupp.single_eq_of_ne hij]
      by_contra hnz
      have hi : i ∈ e.support := Finsupp.mem_support_iff.mpr hnz
      have hpair : e j + e i ≤ Finsupp.degree e := by
        have hsub : ({j, i} : Finset κ) ⊆ e.support := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hj
          · rw [Finset.mem_singleton.mp hx]; exact hi
        calc
          e j + e i = ∑ x ∈ ({j, i} : Finset κ), e x := by
            rw [Finset.sum_pair (Ne.symm hij)]
          _ ≤ ∑ x ∈ e.support, e x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      omega
  rw [Finset.sum_filter]
  have hterm (e : κ →₀ ℕ) :
      (if Finsupp.degree e = 1 then aeval v (monomial e (p.coeff e)) else 0) =
        ∑ j : κ, if e = Finsupp.single j 1 then p.coeff (Finsupp.single j 1) * v j else 0 := by
    by_cases h1 : Finsupp.degree e = 1
    · rw [ite_eq_left h1]
      obtain ⟨j, rfl⟩ := hsingle e h1
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · rw [ite_eq_left rfl, aeval_monomial, Algebra.algebraMap_self_apply]
        have hp1 : ((Finsupp.single j 1).prod fun i k => v i ^ k) = v j := by
          simp [Finsupp.prod_single_index]
        rw [hp1]
      · intro k _ hkj
        rw [ite_eq_right (fun heq => hkj (by
          have h0 := congrArg (fun f : κ →₀ ℕ => f k) heq
          simp [Finsupp.single_eq_of_ne hkj] at h0))]
    · rw [ite_eq_right h1]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (fun heq => h1 (by rw [heq, Finsupp.degree_single]))]
  calc
    ∑ e ∈ p.support,
        (if Finsupp.degree e = 1 then aeval v (monomial e (p.coeff e)) else 0)
      = ∑ e ∈ p.support,
          ∑ j : κ, if e = Finsupp.single j 1 then p.coeff (Finsupp.single j 1) * v j else 0 := by
        refine Finset.sum_congr rfl fun e _ => hterm e
    _ = ∑ j : κ,
          ∑ e ∈ p.support,
            if e = Finsupp.single j 1 then p.coeff (Finsupp.single j 1) * v j else 0 :=
        Finset.sum_comm
    _ = ∑ j : κ, p.coeff (Finsupp.single j 1) * v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : Finsupp.single j 1 ∈ p.support
        · rw [Finset.sum_eq_single_of_mem _ hj, ite_eq_left rfl]
          intro e _ he; rw [ite_eq_right he]
        · rw [Finset.sum_eq_zero (fun e he =>
              ite_eq_right (fun heq : e = Finsupp.single j 1 => hj (heq ▸ he))),
            Finsupp.notMem_support_iff.mp hj, zero_mul]

omit [CharP K 2] in
/-- Characteristic-free Jacobian injectivity criterion: if `Φ : ι → MvPolynomial κ K`
has zero constant term and surjective linear part at the origin over an infinite field `K`,
then `aeval Φ` is injective. -/
theorem mvPolynomial_aeval_injective_of_linear_surjective {ι κ : Type}
    [Fintype ι] [Fintype κ] [Infinite K]
    (Φ : ι → MvPolynomial κ K)
    (h0 : ∀ i, constantCoeff (Φ i) = 0)
    (hsurj : Function.Surjective
      (fun v : κ → K => fun i : ι => ∑ j : κ, (Φ i).coeff (Finsupp.single j 1) * v j)) :
    Function.Injective (aeval Φ : MvPolynomial ι K →ₐ[K] MvPolynomial κ K) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hsup : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  let m : ℕ := f.support.inf' hsup Finsupp.degree
  have hm_le : ∀ d ∈ f.support, m ≤ Finsupp.degree d := fun d hd => Finset.inf'_le _ hd
  obtain ⟨d₀, hd₀, hdeg0⟩ := Finset.exists_mem_eq_inf' hsup Finsupp.degree
  let Φ₁ : ι → MvPolynomial κ K := fun i => homogeneousComponent 1 (Φ i)
  have hcomp : homogeneousComponent m (aeval Φ f) = aeval Φ₁ (homogeneousComponent m f) := by
    conv_lhs => rw [f.as_sum, map_sum, map_sum]
    rw [homogeneousComponent_apply, Finset.sum_filter, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hmin, hlead⟩ := aeval_monomial_min_deg Φ h0 d (f.coeff d)
    by_cases hdm : Finsupp.degree d = m
    · rw [ite_eq_left hdm, ← hdm]
      exact hlead
    · rw [ite_eq_right hdm, map_zero]
      apply MvPolynomial.ext
      intro e
      rw [coeff_homogeneousComponent]
      change (if Finsupp.degree e = m then _ else 0) = 0
      split_ifs with he
      · by_contra hnz
        have hle := hmin e (MvPolynomial.mem_support_iff.mpr hnz)
        have hml := hm_le d hd
        omega
      · rfl
  rw [hf, map_zero] at hcomp
  have hfm0 : homogeneousComponent m f = 0 := by
    apply mvPolynomial_eq_zero_of_aeval
    intro w
    obtain ⟨v, rfl⟩ := hsurj w
    have hL : (aeval v).comp (aeval Φ₁) =
        aeval (fun i : ι => ∑ j : κ, (Φ i).coeff (Finsupp.single j 1) * v j) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X, Φ₁, aeval_homogeneousComponent_one]
    have hv : ((aeval v).comp (aeval Φ₁)) (homogeneousComponent m f) = 0 := by
      rw [AlgHom.comp_apply, ← hcomp, map_zero]
    rwa [hL] at hv
  have hcoeff := congrArg (fun p : MvPolynomial ι K => p.coeff d₀) hfm0
  rw [coeff_homogeneousComponent, ite_eq_left hdeg0.symm] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hd₀ hcoeff

end Jacobian

/-! ### 2. The polynomial subalgebra `Q_B = k[V_-] ⊆ G.Q` -/

section PolyOnVminus

variable [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- The subalgebra `Q_B = k[V_-] ⊆ G.Q = k[g]` of polynomials factoring through
the quotient `g → V_- = g / Lie B`. -/
def Q_B (F : G.Flag) : Subalgebra K G.Q where
  carrier := {f | ∀ v : G.lie, ∀ w ∈ borelLie F,
    G.model.atVector (v + w) f = G.model.atVector v f}
  mul_mem' {a b} ha hb v w hw := by rw [map_mul, map_mul, ha v w hw, hb v w hw]
  one_mem' _ _ _ := by rw [map_one, map_one]
  add_mem' {a b} ha hb v w hw := by rw [map_add, map_add, ha v w hw, hb v w hw]
  zero_mem' _ _ _ := by rw [map_zero, map_zero]
  algebraMap_mem' c _ _ _ := by rw [AlgHom.commutes, AlgHom.commutes]

theorem mem_Q_B (F : G.Flag) (f : G.Q) :
    f ∈ Q_B F ↔ ∀ v : G.lie, ∀ w ∈ borelLie F,
      G.model.atVector (v + w) f = G.model.atVector v f := Iff.rfl

/-- Evaluation of `f ∈ Q_B F` at a coset `x ∈ V_- = g / Lie B`. -/
def evalVminus (F : G.Flag) (x : Vminus F) : Q_B F →ₐ[K] K where
  toFun f := G.model.atVector (Submodule.mkQ_surjective (borelLie F) x).choose f.val
  map_one' := map_one _
  map_mul' a b := map_mul _ a.val b.val
  map_zero' := map_zero _
  map_add' a b := map_add _ a.val b.val
  commutes' c := (G.model.atVector _).commutes c

theorem evalVminus_mk (F : G.Flag) (v : G.lie) (f : Q_B F) :
    evalVminus F (mkVminus F v) f = G.model.atVector v f.val := by
  let v' := (Submodule.mkQ_surjective (borelLie F) (mkVminus F v)).choose
  have hv' : mkVminus F v' = mkVminus F v :=
    (Submodule.mkQ_surjective (borelLie F) (mkVminus F v)).choose_spec
  have hdiff : v' - v ∈ borelLie F := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change mkVminus F (v' - v) = 0
    rw [map_sub, hv', sub_self]
  change G.model.atVector v' f.val = G.model.atVector v f.val
  have heq : v' = v + (v' - v) := by abel
  rw [heq]
  exact f.property v (v' - v) hdiff

theorem atVector_adjoint_act (g : G.Point K) (v : G.lie) (f : G.Q) :
    G.model.atVector v (G.adjoint.act g f) = G.model.atVector (localAd g⁻¹ v) f := by
  rw [G.adjoint_act, Hom.pullQ_eval_atVector, localAd, inv_inv]

/-- `Q_B F` is stable under the adjoint action of `B(K) = F.plus`. -/
theorem Q_B_adjoint_mem (F : G.Flag) {g : G.Point K} (hg : g ∈ F.plus)
    {f : G.Q} (hf : f ∈ Q_B F) : G.adjoint.act g f ∈ Q_B F := by
  intro v w hw
  rw [atVector_adjoint_act, atVector_adjoint_act, map_add]
  exact hf (localAd g⁻¹ v) (localAd g⁻¹ w) (borelLie_localAd_mem F (F.plus.inv_mem hg) hw)

theorem evalVminus_adjoint_act (F : G.Flag) {g : G.Point K} (hg : g ∈ F.plus)
    (x : Vminus F) (f : Q_B F) :
    evalVminus F x ⟨G.adjoint.act g f.val, Q_B_adjoint_mem F hg f.property⟩ =
      evalVminus F (barAd F g⁻¹ (F.plus.inv_mem hg) x) f := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  change evalVminus F (mkVminus F v) _ = evalVminus F (mkVminus F (localAd g⁻¹ v)) f
  rw [evalVminus_mk, evalVminus_mk, atVector_adjoint_act]

theorem atVector_eq_zero_iff [Infinite K] (f : G.Q) :
    (∀ v : G.lie, G.model.atVector v f = 0) ↔ f = 0 := by
  constructor
  · intro h
    apply mvPolynomial_eq_zero_of_aeval
    intro c
    have hv := h (G.model.basis.repr.symm (Finsupp.equivFunOnFinite.symm c))
    rw [Restricted.atVector] at hv
    have hc : (G.model.basis.repr (G.model.basis.repr.symm (Finsupp.equivFunOnFinite.symm c)) :
        G.Index → K) = c := by
      ext i; simp
    rwa [hc] at hv
  · rintro rfl v; exact map_zero _

omit [CharP K 2] in
private theorem finsupp_sum_apply_eq {ι : Type} {α : Type} (s : Finset α)
    (f : α → ι →₀ K) (r : ι) : (∑ x ∈ s, f x) r = ∑ x ∈ s, f x r :=
  map_sum (Finsupp.lapply (R := K) r) f s

omit [CharP K 2] in
private theorem poly_sum_coeff_eq {α : Type} (s : Finset α)
    (f : α → Polynomial K) (n : ℕ) : (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n :=
  map_sum (Polynomial.lcoeff K n) f s

omit [CharP K 2] in
private theorem poly_sum_eval_eq {α : Type} (s : Finset α)
    (f : α → Polynomial K) (t : K) : (∑ x ∈ s, f x).eval t = ∑ x ∈ s, (f x).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

/-- Matrix polynomial representing `localAd (param.u t)` in `G.lieBasis`, with constant
term `I` and linear term `ad _ param.vector`. -/
private def paramMatrix [Infinite K] {F : G.Flag} {a : F.P} (param : F.Parameter a) (N : ℕ) :
    G.Index → G.Index → Polynomial K :=
  fun r s => ∑ n ∈ Finset.range N,
    Polynomial.C (G.lieBasis.repr (param.term (G.lieBasis s) n) r) * Polynomial.X ^ n

private theorem paramMatrix_eval [Infinite K] {F : G.Flag} {a : F.P} (param : F.Parameter a) {N : ℕ}
    (hN : ∀ s : G.Index, ∀ t : K,
      localAd (param.u t) (G.lieBasis s) = ∑ n ∈ Finset.range N, t ^ n • param.term (G.lieBasis s) n)
    (t : K) (v : G.lie) (r : G.Index) :
    ∑ s : G.Index, (paramMatrix param N r s).eval t * G.lieBasis.repr v s =
      G.lieBasis.repr (localAd (param.u t) v) r := by
  have hvec : localAd (param.u t) v =
      ∑ s : G.Index, G.lieBasis.repr v s • localAd (param.u t) (G.lieBasis s) := by
    conv_lhs => rw [← G.lieBasis.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun s _ => map_smul _ _ _
  rw [hvec, map_sum, finsupp_sum_apply_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hN s t, map_sum,
    finsupp_sum_apply_eq, paramMatrix, poly_sum_eval_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [mul_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => by ring

private theorem paramMatrix_coeff0 [Infinite K] {F : G.Flag} {a : F.P} (param : F.Parameter a)
    {N : ℕ} (hN : 2 ≤ N) (r s : G.Index) :
    (paramMatrix param N r s).coeff 0 = if r = s then 1 else 0 := by
  classical
  rw [paramMatrix, poly_sum_coeff_eq,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [pow_zero, mul_one, Polynomial.coeff_C_zero, param.term_zero, Module.Basis.repr_self]
    simp [Finsupp.single_apply, eq_comm]
  · intro n _ hn
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hn)]

private theorem paramMatrix_coeff1 [Infinite K] {F : G.Flag} {a : F.P} (param : F.Parameter a)
    {N : ℕ} (hN : 2 ≤ N) (r s : G.Index) :
    (paramMatrix param N r s).coeff 1 =
      G.lieBasis.repr (G.model.ad (G.lieBasis s) param.vector) r := by
  rw [paramMatrix, poly_sum_coeff_eq,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [pow_one, Polynomial.coeff_C_mul_X, ite_eq_left rfl, param.term_one]
  · intro n _ hn
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hn)]

/-- Helper: lift `localAd (∏ (offParam j).u (z j)) (∑ (1 + y i) E_i)` into `MvPolynomial`
and compute its constant term and first-order partial derivatives at the origin. -/
private theorem orbit_poly_family [Infinite K] {F : G.Flag} {d : F.Data} (p : d.RootGroups) :
    let offParam : (j : d.offCascade) → F.Parameter j.val :=
      fun j => (p.root j.val (Finset.mem_sdiff.mp j.property).1).plus
    let L_off : List d.offCascade := Finset.univ.toList
    let κ := d.offCascade ⊕ d.cascade
    ∃ vecR : G.Index → MvPolynomial κ K,
      (∀ (zy : κ → K) (r : G.Index),
        aeval zy (vecR r) =
          G.lieBasis.repr (localAd ((L_off.map fun j => (offParam j).u (zy (Sum.inl j))).prod)
            (∑ i : d.cascade, (1 + zy (Sum.inr i)) • (p.member i).minus.vector)) r) ∧
      (∀ r : G.Index, constantCoeff (vecR r) = G.lieBasis.repr p.orbitSum r) ∧
      (∀ (r : G.Index) (j : d.offCascade),
        (vecR r).coeff (Finsupp.single (Sum.inl j) 1) =
          G.lieBasis.repr (G.model.ad p.orbitSum (offParam j).vector) r) ∧
      (∀ (r : G.Index) (i : d.cascade),
        (vecR r).coeff (Finsupp.single (Sum.inr i) 1) =
          G.lieBasis.repr (p.member i).minus.vector r) := by
  classical
  dsimp only
  let offParam (j : d.offCascade) : F.Parameter j.val :=
    (p.root j.val (Finset.mem_sdiff.mp j.property).1).plus
  have hdeg_ex (j : d.offCascade) (s : G.Index) :
      ∃ N : ℕ, 2 ≤ N ∧ ∀ t : K,
        localAd ((offParam j).u t) (G.lieBasis s) =
          ∑ n ∈ Finset.range N, t ^ n • (offParam j).term (G.lieBasis s) n :=
    (offParam j).expansion (G.lieBasis s)
  choose Nj hNj using hdeg_ex
  let N : ℕ := 2 + ∑ j : d.offCascade, ∑ s : G.Index, Nj j s
  have hN2 : 2 ≤ N := Nat.le_add_right 2 _
  have hN_exp (j : d.offCascade) (s : G.Index) (t : K) :
      localAd ((offParam j).u t) (G.lieBasis s) =
        ∑ n ∈ Finset.range N, t ^ n • (offParam j).term (G.lieBasis s) n := by
    have hle : Nj j s ≤ N := by
      have h1 : Nj j s ≤ ∑ s' : G.Index, Nj j s' :=
        Finset.single_le_sum (f := fun s' => Nj j s') (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      have h2 : ∑ s' : G.Index, Nj j s' ≤ ∑ j' : d.offCascade, ∑ s' : G.Index, Nj j' s' :=
        Finset.single_le_sum (f := fun j' => ∑ s' : G.Index, Nj j' s')
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hpoly : ∀ n, Nj j s ≤ n → (offParam j).term (G.lieBasis s) n = 0 := by
      intro n hn
      apply Subtype.ext
      apply Dual.ext
      intro u
      have hpeq : (offParam j).series (G.lieBasis s) u =
          ∑ k ∈ Finset.range (Nj j s),
            Polynomial.C (((offParam j).term (G.lieBasis s) k).val.lin u) * Polynomial.X ^ k := by
        apply Polynomial.funext
        intro z
        rw [(offParam j).series_eval, (hNj j s).2 z, poly_sum_eval_eq]
        let evU : G.lie →ₗ[K] K :=
          { toFun := fun v => v.val.lin u
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        change evU (∑ k ∈ Finset.range (Nj j s), z ^ k • (offParam j).term (G.lieBasis s) k) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, mul_comm]
        rfl
      change ((offParam j).series (G.lieBasis s) u).coeff n = 0
      rw [hpeq, poly_sum_coeff_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by
        have hlt := Finset.mem_range.mp hk; omega)]
    rw [(hNj j s).2 t]
    refine Finset.sum_subset (Finset.range_mono hle) fun n _ hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [hpoly n hn, smul_zero]
  let κ := d.offCascade ⊕ d.cascade
  let R := MvPolynomial κ K
  let liftPoly (j : d.offCascade) (q : Polynomial K) : R :=
    Polynomial.aeval (X (Sum.inl j) : R) q
  let stepVec (j : d.offCascade) (w : G.Index → R) : G.Index → R :=
    fun r => ∑ s : G.Index, liftPoly j (paramMatrix (offParam j) N r s) * w s
  let initVec : G.Index → R :=
    fun r => ∑ i : d.cascade,
      (1 + X (Sum.inr i)) * C (G.lieBasis.repr (p.member i).minus.vector r)
  let L_off : List d.offCascade := Finset.univ.toList
  have hL_nodup : L_off.Nodup := Finset.nodup_toList _
  have hL_mem : ∀ j : d.offCascade, j ∈ L_off := fun j => Finset.mem_toList.mpr (Finset.mem_univ j)
  let applyList : List d.offCascade → (G.Index → R) → (G.Index → R) :=
    fun l w => l.foldr stepVec w
  have heval_list (l : List d.offCascade) (zy : κ → K) :
      ∀ r : G.Index, aeval zy (applyList l initVec r) =
        G.lieBasis.repr (localAd ((l.map fun j => (offParam j).u (zy (Sum.inl j))).prod)
          (∑ i : d.cascade, (1 + zy (Sum.inr i)) • (p.member i).minus.vector)) r := by
    induction l with
    | nil =>
      intro r
      change aeval zy (initVec r) = G.lieBasis.repr (localAd 1 _) r
      rw [localAd_one, map_sum G.lieBasis.repr, finsupp_sum_apply_eq]
      dsimp only [initVec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_add, map_one, aeval_X, aeval_C, Algebra.algebraMap_self_apply,
        map_smul, Finsupp.smul_apply, smul_eq_mul]
    | cons j rest ih =>
      intro r
      change aeval zy (stepVec j (applyList rest initVec) r) =
        G.lieBasis.repr (localAd ((offParam j).u (zy (Sum.inl j)) *
          (rest.map fun k => (offParam k).u (zy (Sum.inl k))).prod) _) r
      rw [localAd_mul, ← paramMatrix_eval (offParam j) (hN_exp j) (zy (Sum.inl j))]
      dsimp only [stepVec]
      simp only [map_sum, map_mul, ih]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      change aeval zy (Polynomial.aeval (X (Sum.inl j) : R) (paramMatrix (offParam j) N r s)) =
        (paramMatrix (offParam j) N r s).eval (zy (Sum.inl j))
      have hcomp : (aeval zy).comp (Polynomial.aeval (X (Sum.inl j) : R)) =
          Polynomial.aeval (zy (Sum.inl j)) := by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, Polynomial.aeval_X, aeval_X]
      exact (AlgHom.congr_fun hcomp (paramMatrix (offParam j) N r s)).trans rfl
  have hlift_const (j : d.offCascade) (q : Polynomial K) :
      constantCoeff (liftPoly j q) = q.coeff 0 := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      dsimp only [liftPoly] at ha hb ⊢
      rw [map_add, map_add, Polynomial.coeff_add, ha, hb]
    | monomial n c =>
      change constantCoeff (Polynomial.aeval (X (Sum.inl j) : R) (Polynomial.monomial n c)) = _
      rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, ← C_eq_algebraMap, map_mul,
        map_pow, constantCoeff_X, constantCoeff_C]
      cases n with
      | zero => simp
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
  have hlift_coeff1 (j : d.offCascade) (q : Polynomial K) (e : κ) :
      (liftPoly j q).coeff (Finsupp.single e 1) =
        if e = Sum.inl j then q.coeff 1 else 0 := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      dsimp only [liftPoly] at ha hb ⊢
      rw [map_add, Polynomial.coeff_add]
      change (Polynomial.aeval (X (Sum.inl j) : R) a).coeff _ +
        (Polynomial.aeval (X (Sum.inl j) : R) b).coeff _ = _
      rw [ha, hb]
      split_ifs <;> simp
    | monomial n c =>
      change (Polynomial.aeval (X (Sum.inl j) : R) (Polynomial.monomial n c)).coeff
          (Finsupp.single e 1) = _
      rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, ← C_eq_algebraMap,
        X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
      cases n with
      | zero =>
        rw [Finsupp.single_zero, ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]
        split_ifs <;> simp
      | succ n =>
        cases n with
        | zero =>
          by_cases he : e = Sum.inl j
          · subst he; simp
          · rw [ite_eq_right he, ite_eq_right (fun heq => he (by
              have h0 := congrArg (fun f : κ →₀ ℕ => f e) heq
              simp [Finsupp.single_eq_of_ne he] at h0))]
        | succ n =>
          have hne : Finsupp.single (Sum.inl j) (n + 2) ≠ Finsupp.single e 1 := by
            intro heq
            have h0 := congrArg (fun f : κ →₀ ℕ => f (Sum.inl j)) heq
            simp only [Finsupp.single_eq_same] at h0
            by_cases he : e = Sum.inl j
            · subst he; simp at h0
            · rw [Finsupp.single_eq_of_ne (Ne.symm he)] at h0; omega
          rw [ite_eq_right hne]
          split_ifs <;> simp
  have hmul_coeff1 (a b : R) (e : κ) :
      (a * b).coeff (Finsupp.single e 1) =
        constantCoeff a * b.coeff (Finsupp.single e 1) +
        a.coeff (Finsupp.single e 1) * constantCoeff b := by
    rw [coeff_mul]
    have h01 : ((0 : κ →₀ ℕ), Finsupp.single e 1) ∈ Finset.antidiagonal (Finsupp.single e 1) :=
      Finset.mem_antidiagonal.mpr (zero_add _)
    have h10 : (Finsupp.single e 1, (0 : κ →₀ ℕ)) ∈ Finset.antidiagonal (Finsupp.single e 1) :=
      Finset.mem_antidiagonal.mpr (add_zero _)
    have hne : ((0 : κ →₀ ℕ), Finsupp.single e 1) ≠ (Finsupp.single e 1, (0 : κ →₀ ℕ)) := by
      intro h
      exact Finsupp.single_ne_zero.mpr one_ne_zero (congrArg Prod.fst h).symm
    have hsub : ∀ uv ∈ Finset.antidiagonal (Finsupp.single e 1),
        uv = (0, Finsupp.single e 1) ∨ uv = (Finsupp.single e 1, 0) := by
      intro uv huv
      have hadd := Finset.mem_antidiagonal.mp huv
      have heval : uv.1 e + uv.2 e = 1 := by
        have := congrArg (fun f : κ →₀ ℕ => f e) hadd
        simpa using this
      have hother : ∀ x, x ≠ e → uv.1 x = 0 ∧ uv.2 x = 0 := by
        intro x hxe
        have := congrArg (fun f : κ →₀ ℕ => f x) hadd
        simp [Finsupp.single_eq_of_ne hxe] at this
        exact this
      rcases Nat.eq_zero_or_pos (uv.1 e) with h1 | h1
      · left
        apply Prod.ext
        · ext x
          by_cases hx : x = e
          · subst x; exact h1
          · exact (hother x hx).1
        · ext x
          by_cases hx : x = e
          · subst x; rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne hx]; exact (hother x hx).2
      · right
        apply Prod.ext
        · ext x
          by_cases hx : x = e
          · subst x; rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne hx]; exact (hother x hx).1
        · ext x
          by_cases hx : x = e
          · rw [hx]; change uv.2 e = 0; omega
          · exact (hother x hx).2
    have hpair : Finset.antidiagonal (Finsupp.single e 1) =
        {(0, Finsupp.single e 1), (Finsupp.single e 1, 0)} := by
      ext uv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hsub uv, fun h => by rcases h with rfl | rfl; exact h01; exact h10⟩
    rw [hpair, Finset.sum_pair hne, ← constantCoeff_eq, ← constantCoeff_eq]
  have hjet_list (l : List d.offCascade) (hl : l.Nodup) :
      (∀ r : G.Index, constantCoeff (applyList l initVec r) = G.lieBasis.repr p.orbitSum r) ∧
      (∀ (r : G.Index) (j : d.offCascade),
        (applyList l initVec r).coeff (Finsupp.single (Sum.inl j) 1) =
          if j ∈ l then G.lieBasis.repr (G.model.ad p.orbitSum (offParam j).vector) r else 0) ∧
      (∀ (r : G.Index) (i : d.cascade),
        (applyList l initVec r).coeff (Finsupp.single (Sum.inr i) 1) =
          G.lieBasis.repr (p.member i).minus.vector r) := by
    induction l with
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro r
        change constantCoeff (initVec r) = _
        rw [p.orbitSum_eq, map_sum G.lieBasis.repr, finsupp_sum_apply_eq]
        simp [initVec, constantCoeff_X, constantCoeff_C]
      · intro r j
        simp only [List.not_mem_nil, ↓reduceIte]
        change (initVec r).coeff (Finsupp.single (Sum.inl j) 1) = 0
        dsimp only [initVec]
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [add_mul, one_mul, mul_comm (X _), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          coeff_C, coeff_C_mul, coeff_X]
        have hne1 : (0 : κ →₀ ℕ) ≠ Finsupp.single (Sum.inl j) 1 :=
          Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
        have hne2 : Finsupp.single (Sum.inr i) 1 ≠ Finsupp.single (Sum.inl j) 1 := by
          intro h
          have h0 := congrArg (fun f : κ →₀ ℕ => f (Sum.inl j)) h
          simp [Finsupp.single_eq_of_ne] at h0
        rw [ite_eq_right hne1, ite_eq_right hne2, mul_zero, zero_add]
      · intro r i
        change (initVec r).coeff (Finsupp.single (Sum.inr i) 1) = _
        dsimp only [initVec]
        rw [coeff_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · rw [add_mul, one_mul, mul_comm (X _), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            coeff_C, coeff_C_mul, coeff_X]
          have hne1 : (0 : κ →₀ ℕ) ≠ Finsupp.single (Sum.inr i) 1 :=
            Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
          rw [ite_eq_right hne1, ite_eq_left rfl, mul_one, zero_add]
        · intro k _ hki
          rw [add_mul, one_mul, mul_comm (X _), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            coeff_C, coeff_C_mul, coeff_X]
          have hne1 : (0 : κ →₀ ℕ) ≠ Finsupp.single (Sum.inr i) 1 :=
            Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
          have hne2 : Finsupp.single (Sum.inr k : κ) (1 : ℕ) ≠ Finsupp.single (Sum.inr i : κ) 1 := by
            intro h
            have h0 := congrArg (fun f : κ →₀ ℕ => f (Sum.inr i)) h
            have hne' : Sum.inr k ≠ (Sum.inr i : κ) := fun heq => hki (Sum.inr.inj heq)
            simp [Finsupp.single_eq_of_ne hne'.symm] at h0
          rw [ite_eq_right hne1, ite_eq_right hne2, mul_zero, zero_add]
    | cons a rest ih =>
      obtain ⟨ha_not, hrest⟩ := List.nodup_cons.mp hl
      obtain ⟨hc, hinl, hinr⟩ := ih hrest
      refine ⟨?_, ?_, ?_⟩
      · intro r
        change constantCoeff (stepVec a (applyList rest initVec) r) = _
        dsimp only [stepVec]
        simp only [map_sum, map_mul, hlift_const, paramMatrix_coeff0 _ hN2, hc]
        rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
        · simp
        · intro s _ hsr; simp [Ne.symm hsr]
      · intro r j
        change (stepVec a (applyList rest initVec) r).coeff (Finsupp.single (Sum.inl j) 1) = _
        dsimp only [stepVec]
        rw [coeff_sum]
        simp only [hmul_coeff1, hlift_const, hlift_coeff1, paramMatrix_coeff0 _ hN2,
          paramMatrix_coeff1 _ hN2, hc, hinl]
        rw [Finset.sum_add_distrib]
        have hpart1 :
            ∑ s : G.Index,
              (if r = s then (1 : K) else 0) *
                (if j ∈ rest then G.lieBasis.repr (G.model.ad p.orbitSum (offParam j).vector) s
                 else 0) =
            if j ∈ rest then G.lieBasis.repr (G.model.ad p.orbitSum (offParam j).vector) r else 0 := by
          rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
          · simp
          · intro s _ hsr; simp [Ne.symm hsr]
        have hpart2 :
            ∑ s : G.Index,
              (if (Sum.inl j : κ) = Sum.inl a then
                G.lieBasis.repr (G.model.ad (G.lieBasis s) (offParam a).vector) r else 0) *
                G.lieBasis.repr p.orbitSum s =
            if j = a then G.lieBasis.repr (G.model.ad p.orbitSum (offParam a).vector) r else 0 := by
          by_cases hja : j = a
          · subst hja
            simp only [↓reduceIte]
            have hlin : G.model.ad p.orbitSum (offParam j).vector =
                ∑ s : G.Index, G.lieBasis.repr p.orbitSum s •
                  G.model.ad (G.lieBasis s) (offParam j).vector := by
              conv_lhs => rw [← G.lieBasis.sum_repr p.orbitSum, G.model.ad_symm, map_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [map_smul, G.model.ad_symm]
            rw [hlin, map_sum, finsupp_sum_apply_eq]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
          · have hne : (Sum.inl j : κ) ≠ Sum.inl a := fun h => hja (Sum.inl.inj h)
            simp [hja, hne]
        rw [hpart1, hpart2]
        by_cases hja : j = a
        · subst hja
          simp [ha_not]
        · simp [hja]
      · intro r i
        change (stepVec a (applyList rest initVec) r).coeff (Finsupp.single (Sum.inr i) 1) = _
        dsimp only [stepVec]
        rw [coeff_sum]
        simp only [hmul_coeff1, hlift_const, hlift_coeff1, paramMatrix_coeff0 _ hN2, hinr]
        have hne : (Sum.inr i : κ) ≠ Sum.inl a := Sum.inr_ne_inl
        simp only [hne, ↓reduceIte, zero_mul, add_zero]
        rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
        · simp
        · intro s _ hsr; simp [Ne.symm hsr]
  obtain ⟨hc, hinl, hinr⟩ := hjet_list L_off hL_nodup
  exact ⟨applyList L_off initVec, heval_list L_off, hc,
    fun r j => (hinl r j).trans (ite_eq_left (hL_mem j)), hinr⟩

section ReductiveQB

variable [IsAlgClosed K] (red : G.Reductive) (F : G.Flag) (d : F.Data)
include red

/-- Coordinate linear functional on `G.lie` for the negative root `i : d.roots`,
factoring through `V_- = g / Lie B`. -/
def VminusCoord {p : d.RootGroups} (hs : p.RootSpaces) (i : d.roots) : G.lie →ₗ[K] K :=
  (LinearMap.proj i).comp ((VminusEquiv red F d hs).symm.toLinearMap.comp (mkVminus F))

theorem VminusCoord_apply {p : d.RootGroups} (hs : p.RootSpaces) (i : d.roots) (v : G.lie) :
    VminusCoord red F d hs i v = (VminusEquiv red F d hs).symm (mkVminus F v) i := rfl

theorem VminusCoord_borel {p : d.RootGroups} (hs : p.RootSpaces) (i : d.roots)
    {w : G.lie} (hw : w ∈ borelLie F) : VminusCoord red F d hs i w = 0 := by
  rw [VminusCoord_apply]
  have h0 : mkVminus F w = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw
  rw [h0, map_zero, Pi.zero_apply]

/-- The algebra isomorphism `MvPolynomial d.roots K ≃ₐ[K] Q_B F` induced by the
negative-root basis of `V_-`. -/
def Q_B_equiv {p : d.RootGroups} (hs : p.RootSpaces) : MvPolynomial d.roots K ≃ₐ[K] Q_B F := by
  let x : d.roots → G.Q := fun i => G.model.linear (VminusCoord red F d hs i)
  have hx_mem (i : d.roots) : x i ∈ Q_B F := by
    intro v w hw
    simp only [x, Restricted.atVector_linear, map_add, VminusCoord_borel red F d hs i hw, add_zero]
  let toFun : MvPolynomial d.roots K →ₐ[K] Q_B F :=
    aeval (fun i => (⟨x i, hx_mem i⟩ : Q_B F))
  have hval (f : MvPolynomial d.roots K) (v : G.lie) :
      G.model.atVector v (toFun f).val =
        aeval ((VminusEquiv red F d hs).symm (mkVminus F v)) f := by
    have hcomp : ((G.model.atVector v).comp (Q_B F).val).comp toFun =
        aeval ((VminusEquiv red F d hs).symm (mkVminus F v)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, toFun, aeval_X, Subalgebra.val_apply, x,
        Restricted.atVector_linear, VminusCoord_apply]
    exact AlgHom.congr_fun hcomp f
  let u : (d.roots → K) →ₗ[K] G.lie :=
    Fintype.linearCombination K fun i : d.roots => (p.root i.val i.property).minus.vector
  let invFunQ : G.Q →ₐ[K] MvPolynomial d.roots K :=
    aeval (fun j : G.Index =>
      ∑ i : d.roots, C (G.model.basis.repr (p.root i.val i.property).minus.vector j) * X i)
  have hinv_eval (g : G.Q) (c : d.roots → K) :
      aeval c (invFunQ g) = G.model.atVector (u c) g := by
    have hcomp : (aeval c).comp invFunQ = G.model.atVector (u c) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, invFunQ, aeval_X, map_sum, map_mul, aeval_C,
        Algebra.algebraMap_self_apply, Restricted.atVector_X, u,
        Fintype.linearCombination_apply]
      rw [finsupp_sum_apply_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    exact AlgHom.congr_fun hcomp g
  have hmk_u (c : d.roots → K) : mkVminus F (u c) = VminusEquiv red F d hs c := rfl
  refine AlgEquiv.ofAlgHom toFun (invFunQ.comp (Q_B F).val) ?_ ?_
  · apply AlgHom.ext
    intro g
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (atVector_eq_zero_iff (G := G) _).mp
    intro v
    rw [map_sub]
    change G.model.atVector v (toFun (invFunQ g.val)).val - G.model.atVector v g.val = 0
    rw [hval, hinv_eval]
    let c := (VminusEquiv red F d hs).symm (mkVminus F v)
    have hdiff : v - u c ∈ borelLie F := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change mkVminus F (v - u c) = 0
      rw [map_sub, hmk_u, LinearEquiv.apply_symm_apply, sub_self]
    have heq : v = u c + (v - u c) := by abel
    change G.model.atVector (u c) g.val - G.model.atVector v g.val = 0
    conv_lhs => arg 2; rw [heq]
    rw [g.property (u c) (v - u c) hdiff, sub_self]
  · apply AlgHom.ext
    intro f
    apply sub_eq_zero.mp
    apply mvPolynomial_eq_zero_of_aeval
    intro c
    rw [map_sub]
    have hv := hinv_eval (toFun f).val c
    rw [hval, hmk_u, LinearEquiv.symm_apply_apply] at hv
    exact sub_eq_zero.mpr hv

theorem Q_B_equiv_X {p : d.RootGroups} (hs : p.RootSpaces) (i : d.roots) :
    (Q_B_equiv red F d hs (X i)).val = G.model.linear (VminusCoord red F d hs i) := by
  change (aeval _ (X i) : Q_B F).val = _
  rw [aeval_X]

theorem Q_B_equiv_eval {p : d.RootGroups} (hs : p.RootSpaces)
    (f : MvPolynomial d.roots K) (v : G.lie) :
    G.model.atVector v (Q_B_equiv red F d hs f).val =
      aeval ((VminusEquiv red F d hs).symm (mkVminus F v)) f := by
  have hcomp : ((G.model.atVector v).comp (Q_B F).val).comp (Q_B_equiv red F d hs).toAlgHom =
      aeval ((VminusEquiv red F d hs).symm (mkVminus F v)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom,
      Q_B_equiv_X, Restricted.atVector_linear, VminusCoord_apply, aeval_X]
  exact AlgHom.congr_fun hcomp f

theorem Q_B_equiv_homogeneous {p : d.RootGroups} (hs : p.RootSpaces)
    (n : ℕ) (f : MvPolynomial d.roots K) :
    (Q_B_equiv red F d hs f).val.IsHomogeneous n ↔ f.IsHomogeneous n := by
  have hlin (i : d.roots) : (Q_B_equiv red F d hs (X i)).val.IsHomogeneous 1 := by
    rw [Q_B_equiv_X, Restricted.linear]
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa only [mul_comm, zero_add] using
      (isHomogeneous_C (G.Index) (VminusCoord red F d hs i (G.model.basis j))).mul
        (isHomogeneous_X K j)
  have hmap (m : ℕ) (g : MvPolynomial d.roots K) (hg : g.IsHomogeneous m) :
      (Q_B_equiv red F d hs g).val.IsHomogeneous m := by
    have hcomp : ∀ e ∈ g.support,
        (Q_B_equiv red F d hs (monomial e (g.coeff e))).val.IsHomogeneous m := by
      intro e he
      have hdeg : Finsupp.degree e = m := by
        rw [Finsupp.degree_eq_weight_one]
        exact hg (MvPolynomial.mem_support_iff.mp he)
      rw [← hdeg]
      have hmon : monomial e (g.coeff e) = C (g.coeff e) * ∏ i ∈ e.support, X i ^ e i := by
        rw [monomial_eq, Finsupp.prod]
      rw [hmon, map_mul, map_prod, Subalgebra.coe_mul]
      change ((Q_B_equiv red F d hs (C (g.coeff e))).val *
          (Q_B F).val (∏ i ∈ e.support, Q_B_equiv red F d hs (X i ^ e i))).IsHomogeneous _
      rw [map_prod (Q_B F).val]
      have hC : ((Q_B_equiv red F d hs) (C (g.coeff e))).val.IsHomogeneous 0 := by
        rw [C_eq_algebraMap, AlgEquiv.commutes]
        exact isHomogeneous_C _ _
      have hprod : (∏ i ∈ e.support, (Q_B F).val (Q_B_equiv red F d hs (X i ^ e i))).IsHomogeneous
          (Finsupp.degree e) := by
        change (∏ i ∈ e.support, (Q_B_equiv red F d hs (X i ^ e i)).val).IsHomogeneous
          (∑ i ∈ e.support, e i)
        refine IsHomogeneous.prod e.support _ (fun i => e i) fun i _ => ?_
        rw [map_pow]
        change ((Q_B_equiv red F d hs (X i)).val ^ e i).IsHomogeneous (e i)
        simpa only [one_mul] using (hlin i).pow (e i)
      simpa only [zero_add] using hC.mul hprod
    rw [g.as_sum, map_sum]
    change ((Q_B F).val (∑ e ∈ g.support, Q_B_equiv red F d hs (monomial e (g.coeff e)))).IsHomogeneous m
    rw [map_sum (Q_B F).val]
    exact IsHomogeneous.sum _ _ _ hcomp
  constructor
  · intro hQ
    have hdecomp : f = ∑ m ∈ Finset.range (f.totalDegree + 1), homogeneousComponent m f :=
      (sum_homogeneousComponent f).symm
    have hQcomp (m : ℕ) :
        homogeneousComponent m (Q_B_equiv red F d hs f).val =
          (Q_B_equiv red F d hs (homogeneousComponent m f)).val := by
      conv_lhs => rw [hdecomp, map_sum]
      change homogeneousComponent m ((Q_B F).val (∑ k ∈ Finset.range (f.totalDegree + 1),
        Q_B_equiv red F d hs (homogeneousComponent k f))) = _
      rw [map_sum (Q_B F).val, map_sum]
      simp only [Subalgebra.val_apply]
      by_cases hm : m ∈ Finset.range (f.totalDegree + 1)
      · rw [Finset.sum_eq_single_of_mem m hm]
        · rw [homogeneousComponent_of_mem (hmap m _ (homogeneousComponent_isHomogeneous m f)),
            ite_eq_left rfl]
        · intro k _ hkm
          rw [homogeneousComponent_of_mem (hmap k _ (homogeneousComponent_isHomogeneous k f)),
            ite_eq_right (Ne.symm hkm)]
      · rw [Finset.sum_eq_zero]
        · have h0 : homogeneousComponent m f = 0 := by
            rw [Finset.mem_range, not_lt] at hm
            exact homogeneousComponent_eq_zero m f (by omega)
          rw [h0, map_zero, ZeroMemClass.coe_zero]
        · intro k hk
          have hmk : m ≠ k := fun heq => hm (heq ▸ hk)
          rw [homogeneousComponent_of_mem (hmap k _ (homogeneousComponent_isHomogeneous k f)),
            ite_eq_right hmk]
    have hfn : homogeneousComponent n f = f := by
      apply (Q_B_equiv red F d hs).injective
      apply Subtype.ext
      rw [← hQcomp n, homogeneousComponent_of_mem hQ, ite_eq_left rfl]
    rw [← hfn]
    exact homogeneousComponent_isHomogeneous n f
  · exact hmap n f

theorem Q_B_homogeneousComponent_mem {f : G.Q} (hf : f ∈ Q_B F) (n : ℕ) :
    homogeneousComponent n f ∈ Q_B F := by
  let := red.domain
  obtain ⟨d'⟩ := F.data_exists red
  obtain ⟨rank, hr⟩ := root_structure K G red F d'
  let p := rank.rootGroups hr
  have hs : p.RootSpaces := rank.spaces hr
  obtain ⟨g, hg⟩ := (Q_B_equiv red F d' hs).surjective ⟨f, hf⟩
  have hfg : f = (Q_B_equiv red F d' hs g).val := (congrArg Subtype.val hg).symm
  rw [hfg]
  have hcomp : homogeneousComponent n (Q_B_equiv red F d' hs g).val =
      (Q_B_equiv red F d' hs (homogeneousComponent n g)).val := by
    have hdecomp : g = ∑ m ∈ Finset.range (g.totalDegree + 1), homogeneousComponent m g :=
      (sum_homogeneousComponent g).symm
    conv_lhs => rw [hdecomp, map_sum]
    change homogeneousComponent n ((Q_B F).val (∑ k ∈ Finset.range (g.totalDegree + 1),
      Q_B_equiv red F d' hs (homogeneousComponent k g))) = _
    rw [map_sum (Q_B F).val, map_sum]
    simp only [Subalgebra.val_apply]
    by_cases hn : n ∈ Finset.range (g.totalDegree + 1)
    · rw [Finset.sum_eq_single_of_mem n hn]
      · rw [homogeneousComponent_of_mem
          ((Q_B_equiv_homogeneous red F d' hs n _).mpr (homogeneousComponent_isHomogeneous n g)),
          ite_eq_left rfl]
      · intro k _ hkn
        rw [homogeneousComponent_of_mem
          ((Q_B_equiv_homogeneous red F d' hs k _).mpr (homogeneousComponent_isHomogeneous k g)),
          ite_eq_right (Ne.symm hkn)]
    · rw [Finset.sum_eq_zero]
      · rw [Finset.mem_range, not_lt] at hn
        rw [homogeneousComponent_eq_zero n g (by omega), map_zero, ZeroMemClass.coe_zero]
      · intro k hk
        rw [homogeneousComponent_of_mem
          ((Q_B_equiv_homogeneous red F d' hs k _).mpr (homogeneousComponent_isHomogeneous k g)),
          ite_eq_right (fun heq : n = k => hn (heq ▸ hk))]
  rw [hcomp]
  exact (Q_B_equiv red F d' hs (homogeneousComponent n g)).property

/-! ### 3. Zariski density of `B · X̄` in `V_-` (Lemma 2.2) -/

/-- Zariski density of `B · X̄` in `V_- = g / Lie B` (Lemma 2.2):
any polynomial in `Q_B = k[V_-]` vanishing on `B · X` (hence on `B · X̄`) is identically zero. -/
theorem borel_orbit_dense_Vminus {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E)
    {f : G.Q} (hf : f ∈ Q_B F)
    (hvan : ∀ g ∈ F.plus, G.model.atVector (localAd g (∑ i, E i)) f = 0) :
    f = 0 := by
  classical
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hs : p.RootSpaces := rank.spaces hr
  let strong := hs.support.strong p
  obtain ⟨t₀, ht₀⟩ := hE.translate hs strong
  have hX0 : localAd (F.T.τ t₀) p.orbitSum = ∑ i, E i := by
    rw [RootGroups.orbitSum, p.tangent_sum strong]
    exact ht₀
  have hvan0 (g : G.Point K) (hg : g ∈ F.plus) :
      G.model.atVector (localAd g p.orbitSum) f = 0 := by
    have hgt : g * (F.T.τ t₀)⁻¹ ∈ F.plus :=
      F.plus.mul_mem hg (F.plus.inv_mem (torus_le_plus F ⟨t₀, rfl⟩))
    have h1 := hvan (g * (F.T.τ t₀)⁻¹) hgt
    rw [← hX0, ← localAd_mul, mul_assoc, inv_mul_cancel, mul_one] at h1
    exact h1
  let offParam (j : d.offCascade) : F.Parameter j.val :=
    (p.root j.val (Finset.mem_sdiff.mp j.property).1).plus
  let L_off : List d.offCascade := Finset.univ.toList
  let κ := d.offCascade ⊕ d.cascade
  let R := MvPolynomial κ K
  obtain ⟨vecR, heval_vec, hconst, hlin_inl, hlin_inr⟩ := orbit_poly_family p
  let π : G.lie →ₗ[K] (d.roots → K) :=
    (VminusEquiv red F d hs).symm.toLinearMap.comp (mkVminus F)
  let Φ : d.roots → R := fun α =>
    ∑ r : G.Index, C (π (G.lieBasis r) α) * (vecR r - C (G.lieBasis.repr p.orbitSum r))
  have hΦ0 (α : d.roots) : constantCoeff (Φ α) = 0 := by
    dsimp only [Φ]
    simp only [map_sum, map_mul, map_sub, constantCoeff_C, hconst, sub_self, mul_zero,
      Finset.sum_const_zero]
  have hπ_expand (x : G.lie) (α : d.roots) :
      π x α = ∑ r : G.Index, π (G.lieBasis r) α * G.lieBasis.repr x r := by
    conv_lhs => rw [← G.lieBasis.sum_repr x, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hΦ_surj : Function.Surjective
      (fun v : κ → K => fun α : d.roots => ∑ e : κ, (Φ α).coeff (Finsupp.single e 1) * v e) := by
    have hL_eq (v : κ → K) :
        (fun α : d.roots => ∑ e : κ, (Φ α).coeff (Finsupp.single e 1) * v e) =
        π (G.model.ad p.orbitSum
              (∑ j : d.offCascade, v (Sum.inl j) • (offParam j).vector) +
            p.orbitMinus (fun i => v (Sum.inr i))) := by
      funext α
      have hcoeff_Φ (e : κ) :
          (Φ α).coeff (Finsupp.single e 1) =
            ∑ r : G.Index, π (G.lieBasis r) α * (vecR r).coeff (Finsupp.single e 1) := by
        dsimp only [Φ]
        rw [coeff_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [coeff_C_mul]
        change _ * ((vecR r).coeff _ - (C _).coeff _) = _
        rw [coeff_C, ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), sub_zero]
      rw [Fintype.sum_sum_type, map_add, Pi.add_apply]
      congr 1
      · rw [map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcoeff_Φ, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, hπ_expand, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hlin_inl r j]
        ring
      · rw [RootGroups.orbitMinus, Fintype.linearCombination_apply, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoeff_Φ, map_smul, Pi.smul_apply, smul_eq_mul, hπ_expand, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hlin_inr r i]
        ring
    intro c
    let x : Vminus F := VminusEquiv red F d hs c
    have hcomp := transverse_rootGroups red F d hs
    have hx_mem : x ∈ adImage F d (fun i => (p.member i).minus.vector) ⊔
        L_K F (fun i => (p.member i).minus.vector) := by
      rw [hcomp.2.eq_top]; trivial
    obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hx_mem
    have hu₁_ex : ∃ w : d.offCascade → K,
        u₁ = mkVminus F (G.model.ad p.orbitSum
          (∑ j : d.offCascade, w j • (offParam j).vector)) := by
      clear hsum hu₂
      obtain ⟨vU, hvU, rfl⟩ := hu₁
      rw [unipotentLie_eq_span red F d hs] at hvU
      induction hvU using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        by_cases hi : i.val ∈ d.cascade
        · refine ⟨0, ?_⟩
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero]
          change mkVminus F (G.model.ad (∑ k : d.cascade, (p.member k).minus.vector)
            (p.root i.val i.property).plus.vector) = 0
          rw [← p.orbitSum_eq]
          change mkVminus F (G.model.ad p.orbitSum (p.member ⟨i.val, hi⟩).plus.vector) = 0
          rw [p.orbitSum_plus hs]
          exact (Submodule.Quotient.mk_eq_zero _).mpr
            (Hull.lie_le (torus_le_plus F) (p.member ⟨i.val, hi⟩).coroot_mem)
        · let j : d.offCascade := ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
          refine ⟨Pi.single j 1, ?_⟩
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · rw [Pi.single_eq_same, one_smul]
            change mkVminus F (G.model.ad (∑ k : d.cascade, (p.member k).minus.vector) _) = _
            rw [← p.orbitSum_eq]
          · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, zero_smul]
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨wa, hwa⟩ := ha
        obtain ⟨wb, hwb⟩ := hb
        refine ⟨wa + wb, ?_⟩
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, ← hwa, ← hwb]
      | smul r a _ ha =>
        obtain ⟨wa, hwa⟩ := ha
        refine ⟨r • wa, ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul, ← hwa]
    have hu₂_ex : ∃ y : d.cascade → K, u₂ = mkVminus F (p.orbitMinus y) := by
      clear hsum hu₁ hu₁_ex
      rw [L_K] at hu₂
      induction hu₂ using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        refine ⟨Pi.single i 1, ?_⟩
        change mkVminus F (p.member i).minus.vector = mkVminus F (p.orbitMinus (Pi.single i 1))
        rw [RootGroups.orbitMinus, Fintype.linearCombination_apply,
          Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · rw [Pi.single_eq_same, one_smul]
        · intro k _ hki; rw [Pi.single_eq_of_ne hki, zero_smul]
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨ya, hya⟩ := ha
        obtain ⟨yb, hyb⟩ := hb
        exact ⟨ya + yb, by rw [map_add, map_add, ← hya, ← hyb]⟩
      | smul r a _ ha =>
        obtain ⟨ya, hya⟩ := ha
        exact ⟨r • ya, by rw [map_smul, map_smul, ← hya]⟩
    obtain ⟨w, hw⟩ := hu₁_ex
    obtain ⟨y, hy⟩ := hu₂_ex
    refine ⟨Sum.elim w y, ?_⟩
    dsimp only
    rw [hL_eq]
    simp only [Sum.elim_inl, Sum.elim_inr]
    change (VminusEquiv red F d hs).symm (mkVminus F _) = c
    rw [map_add, ← hw, ← hy, hsum]
    exact (VminusEquiv red F d hs).symm_apply_apply c
  let f₀ : MvPolynomial d.roots K := (Q_B_equiv red F d hs).symm ⟨f, hf⟩
  let c₀ : d.roots → K := π p.orbitSum
  let f_shift : MvPolynomial d.roots K := aeval (fun α => X α + C (c₀ α)) f₀
  let prodOff (zy : κ → K) : G.Point K :=
    (L_off.map fun j => (offParam j).u (zy (Sum.inl j))).prod
  let vY (zy : κ → K) : G.lie :=
    ∑ i : d.cascade, (1 + zy (Sum.inr i)) • (p.member i).minus.vector
  have hΦ_eval (zy : κ → K) (α : d.roots) :
      aeval zy (Φ α) + c₀ α = π (localAd (prodOff zy) (vY zy)) α := by
    dsimp only [Φ]
    rw [map_sum]
    simp only [map_mul, map_sub, aeval_C, Algebra.algebraMap_self_apply, heval_vec zy,
      mul_sub, Finset.sum_sub_distrib]
    rw [← hπ_expand, ← hπ_expand]
    change _ - c₀ α + c₀ α = _
    rw [sub_add_cancel]
  have hprod_zero :
      (∏ i : d.cascade, (1 + X (Sum.inr i) : R)) * aeval Φ f_shift = 0 := by
    apply mvPolynomial_eq_zero_of_aeval
    intro zy
    rw [map_mul, map_prod]
    by_cases hnz : ∀ i : d.cascade, 1 + zy (Sum.inr i) ≠ 0
    · have hneg : d.NegativeVectors (fun i => (1 + zy (Sum.inr i)) • (p.member i).minus.vector) := by
        intro i
        refine ⟨smul_ne_zero (hnz i) (hs.minus_nonzero (d.recursion.subset i.property)), ?_⟩
        intro t
        rw [map_smul, (p.member i).minus.vector_weight t, smul_comm]
      obtain ⟨t, ht⟩ := hneg.translate hs strong
      have hv_eq : localAd (F.T.τ t) p.orbitSum = vY zy := by
        rw [RootGroups.orbitSum, p.tangent_sum strong]
        exact ht
      have hprod_mem : prodOff zy ∈ F.plus := by
        refine Subgroup.list_prod_mem _ fun g hg => ?_
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
        exact ((p.root j.val (Finset.mem_sdiff.mp j.property).1).positive (zy (Sum.inl j))).1
      have hvan_zy : G.model.atVector (localAd (prodOff zy) (vY zy)) f = 0 := by
        rw [← hv_eq, ← localAd_mul]
        exact hvan0 _ (F.plus.mul_mem hprod_mem (torus_le_plus F ⟨t, rfl⟩))
      have heval_shift : aeval zy (aeval Φ f_shift) = 0 := by
        let sh : MvPolynomial d.roots K →ₐ[K] MvPolynomial d.roots K :=
          aeval (fun α => X α + C (c₀ α))
        have hcomp : (aeval zy).comp ((aeval Φ).comp sh) =
            aeval (π (localAd (prodOff zy) (vY zy))) := by
          apply MvPolynomial.algHom_ext
          intro α
          rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
          rw [map_add, aeval_X, aeval_C, map_add, aeval_X, AlgHom.commutes,
            Algebra.algebraMap_self_apply]
          exact hΦ_eval zy α
        have heq := AlgHom.congr_fun hcomp f₀
        change aeval zy (aeval Φ f_shift) = aeval (π (localAd (prodOff zy) (vY zy))) f₀ at heq
        rw [heq]
        have hf_eq := Q_B_equiv_eval red F d hs f₀ (localAd (prodOff zy) (vY zy))
        rw [AlgEquiv.apply_symm_apply] at hf_eq
        exact hf_eq.symm.trans hvan_zy
      rw [heval_shift, mul_zero]
    · push Not at hnz
      obtain ⟨i, hi⟩ := hnz
      have h0 : ∏ k : d.cascade, aeval zy (1 + X (Sum.inr k) : R) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [map_add, map_one, aeval_X, hi]
      rw [h0, zero_mul]
  have hfactor_ne : (∏ i : d.cascade, (1 + X (Sum.inr i) : R)) ≠ 0 := by
    intro h0
    have hev := congrArg (aeval (0 : κ → K)) h0
    simp only [map_prod, map_add, map_one, aeval_X, Pi.zero_apply, add_zero, Finset.prod_const_one,
      map_zero] at hev
    exact one_ne_zero hev
  have hshift_zero : aeval Φ f_shift = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_left hfactor_ne
  have hf_shift0 : f_shift = 0 :=
    (injective_iff_map_eq_zero _).mp
      (mvPolynomial_aeval_injective_of_linear_surjective Φ hΦ0 hΦ_surj) f_shift hshift_zero
  have hf₀0 : f₀ = 0 := by
    have hback : aeval (fun α => X α - C (c₀ α)) f_shift = f₀ := by
      have hcomp : (aeval (fun α => X α - C (c₀ α))).comp
          (aeval (fun α => X α + C (c₀ α))) = AlgHom.id K (MvPolynomial d.roots K) := by
        apply MvPolynomial.algHom_ext
        intro α
        simp
      exact AlgHom.congr_fun hcomp f₀
    rw [← hback, hf_shift0, map_zero]
  have hfsub : (⟨f, hf⟩ : Q_B F) = 0 := by
    rw [← (Q_B_equiv red F d hs).apply_symm_apply ⟨f, hf⟩]
    change Q_B_equiv red F d hs f₀ = 0
    rw [hf₀0, map_zero]
  exact congrArg Subtype.val hfsub

/-- Quotient formulation of Borel orbit density: any `f ∈ Q_B F` vanishing on
`{ Ad̄(b) X̄ | b ∈ B(K) }` is zero. -/
theorem borel_orbit_dense_Vminus' {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E)
    (f : Q_B F)
    (hvan : ∀ (g : G.Point K) (hg : g ∈ F.plus),
      evalVminus F (barAd F g hg (X_bar F E)) f = 0) :
    f = 0 := by
  apply Subtype.ext
  refine borel_orbit_dense_Vminus red F d hE f.property fun g hg => ?_
  have h := hvan g hg
  rw [X_bar, barAd_mk, evalVminus_mk] at h
  exact h

end ReductiveQB

end PolyOnVminus

/-! ### 4. The subtorus `T₀ = Ann_T Γ` of rank `rank T - rank Γ` -/

section SubtorusT0

variable {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

/-- The annihilator `T₀ = Ann_T Γ` of the self-dual weight lattice `Γ = ker(1 + w₀)`. -/
def T₀ : Subgroup (G.Point K) where
  carrier := {g | ∃ t : TorusPoints K F.rank, g = F.T.τ t ∧ d.Annihilates t}
  one_mem' := ⟨1, (map_one F.T.τ).symm, fun a _ => character_one a⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, rfl, h₁⟩ ⟨t₂, rfl, h₂⟩
    refine ⟨t₁ * t₂, (map_mul F.T.τ t₁ t₂).symm, fun a ha => ?_⟩
    rw [character_mul, h₁ a ha, h₂ a ha, mul_one]
  inv_mem' := by
    rintro _ ⟨t, rfl, h⟩
    refine ⟨t⁻¹, (map_inv F.T.τ t).symm, fun a ha => ?_⟩
    rw [character_inv, h a ha, inv_one]

omit [CharP K 2] in
theorem mem_T₀ (g : G.Point K) :
    g ∈ T₀ d ↔ ∃ t : TorusPoints K F.rank, g = F.T.τ t ∧ d.Annihilates t := Iff.rfl

omit [CharP K 2] in
theorem T₀_le_torus : T₀ d ≤ F.T.τ.range := by
  rintro _ ⟨t, rfl, _⟩; exact ⟨t, rfl⟩

omit [CharP K 2] in
theorem T₀_le_plus : T₀ d ≤ F.plus :=
  (T₀_le_torus d).trans (torus_le_plus F)

omit [CharP K 2] in
/-- `d.Γ = ker(1 + w₀)` is saturated in `F.P`, so `F.P ⧸ d.Γ` is torsion-free over `ℤ`. -/
theorem Γ_saturated (n : ℤ) (hn : n ≠ 0) (a : F.P) (ha : n • a ∈ d.Γ) : a ∈ d.Γ := by
  change a + d.w₀ a = 0
  have h1 : n • (a + d.w₀ a) = 0 := by
    rw [smul_add, ← map_zsmul]
    exact ha
  exact (smul_eq_zero.mp h1).resolve_left hn

omit [CharP K 2] in
theorem quotient_Γ_noZeroSMulDivisors : NoZeroSMulDivisors ℤ (F.P ⧸ d.Γ) := by
  constructor
  intro n x hnx
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective d.Γ x
  by_cases hn : n = 0
  · exact Or.inl hn
  · right
    change n • (Submodule.mkQ d.Γ) a = 0 at hnx
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hnx
    exact (Submodule.Quotient.mk_eq_zero d.Γ).mpr (Γ_saturated d n hn a hnx)

omit [CharP K 2] in
/-- `T₀ = Ann_T Γ` is an embedded closed subtorus of `G` of rank `F.rank - d.r`. -/
theorem T₀_torus : ∃ T : G.Torus (F.rank - d.r), T.τ.range = T₀ d := by
  have : NoZeroSMulDivisors ℤ (F.P ⧸ d.Γ) := quotient_Γ_noZeroSMulDivisors d
  have : Module.Finite ℤ (F.P ⧸ d.Γ) := Module.Finite.of_surjective
    (Submodule.mkQ d.Γ) (Submodule.mkQ_surjective d.Γ)
  have : Module.Free ℤ (F.P ⧸ d.Γ) := Module.free_of_finite_type_torsion_free'
  have hrank_add : Module.finrank ℤ (F.P ⧸ d.Γ) + d.r = F.rank := by
    have h := Submodule.finrank_quotient_add_finrank d.Γ
    have hP : Module.finrank ℤ F.P = F.rank := by
      rw [Module.finrank_pi, Fintype.card_fin]
    simpa only [Flag.Data.r, hP] using h
  have hrank : Module.finrank ℤ (F.P ⧸ d.Γ) = F.rank - d.r := by omega
  let b₀ := Module.Free.chooseBasis ℤ (F.P ⧸ d.Γ)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (F.P ⧸ d.Γ)) = F.rank - d.r := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let eIdx := Fintype.equivFinOfCardEq hcard
  let b : Module.Basis (Fin (F.rank - d.r)) ℤ (F.P ⧸ d.Γ) := b₀.reindex eIdx
  let qEquiv : (F.P ⧸ d.Γ) ≃ₗ[ℤ] Lattice (F.rank - d.r) := b.equivFun
  let π : F.P →ₗ[ℤ] Lattice (F.rank - d.r) := qEquiv.toLinearMap.comp (Submodule.mkQ d.Γ)
  have hker : LinearMap.ker π = d.Γ := by
    ext a
    simp only [LinearMap.mem_ker, π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      map_eq_zero_iff _ qEquiv.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective π := qEquiv.surjective.comp (Submodule.mkQ_surjective d.Γ)
  choose sec hsec using fun i : Fin (F.rank - d.r) => hsurj (Pi.single i 1)
  let s : Lattice (F.rank - d.r) →ₗ[ℤ] F.P := Fintype.linearCombination ℤ sec
  have hπs : ∀ y : Lattice (F.rank - d.r), π (s y) = y := by
    intro y
    ext i
    dsimp only [s]
    rw [Fintype.linearCombination_apply, map_sum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [map_zsmul, hsec i, Pi.smul_apply, zsmul_eq_mul, Pi.single_eq_same, mul_one, Int.cast_id]
    · intro j _ hji
      rw [map_zsmul, hsec j, Pi.smul_apply, zsmul_eq_mul, Pi.single_eq_of_ne hji.symm, mul_zero]
  let τ₀ : TorusPoints K (F.rank - d.r) →* G.Point K :=
    F.T.τ.comp (pullPoints K π)
  have hreg : Torus.LaurentFamily τ₀ := by
    classical
    intro a
    obtain ⟨S, c, hc⟩ := F.T.regular a
    refine ⟨S.image π, fun y => ∑ x ∈ S.filter (fun x => π x = y), c x, fun u => ?_⟩
    change (F.T.τ (pullPoints K π u)).eval a = _
    rw [hc]
    simp only [character_pull]
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun x hx => Finset.mem_image_of_mem π hx)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  have hcoord (i : Fin (F.rank - d.r)) : ∃ a : A, ∀ u, (τ₀ u).eval a = (u i : K) := by
    refine ⟨F.T.charLift (sec i), fun u => ?_⟩
    change (F.T.τ (pullPoints K π u)).eval (F.T.charLift (sec i)) = _
    rw [F.T.charLift_eval, character_pull, hsec i]
    simp [character, Pi.single_apply]
  have hclosed : G.Closed (τ₀.range : Set (G.Point K)) :=
    Torus.closed_of_coordinates τ₀ hreg hcoord
  refine ⟨⟨τ₀, hclosed, hreg, hcoord⟩, ?_⟩
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨pullPoints K π u, rfl, fun a ha => ?_⟩
    have hπa : π a = 0 := by rw [← LinearMap.mem_ker, hker]; exact ha
    rw [character_pull, hπa, character_zero]
  · rintro ⟨t, rfl, ht⟩
    refine ⟨pullPoints K s t, ?_⟩
    change F.T.τ (pullPoints K π (pullPoints K s t)) = F.T.τ t
    congr 1
    apply Lattice.character_separates_points
    intro a
    rw [character_pull, character_pull]
    have hdiff : a - s (π a) ∈ d.Γ := by
      rw [← hker, LinearMap.mem_ker, map_sub, hπs, sub_self]
    have h1 := ht (a - s (π a)) hdiff
    rw [sub_eq_add_neg, character_add, character_neg, mul_inv_eq_one] at h1
    exact h1.symm

end SubtorusT0

end
end CharTwo.Highest
