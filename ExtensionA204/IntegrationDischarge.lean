import Extension.Integration
import Extension.OrbitGeometry
import Extension.ReleaseReconciliation
import ExtensionA204.ChowObstruction
import CharTwo.LocalCoroot
import CharTwo.HighestMonoid
import CharTwo.BarGradedRestrict
import CharTwo.StrongCartan
import CharTwo.ManuscriptB
import CharTwo.VertexUnipotentFixed
import CharTwo.VertexGoodFiltration
import CharTwo.SymbolPGLRoots

/-!
# Unconditional Discharges for Theorem D (`thm:exponential`) and the 6th Criterion

This module unconditionally discharges the substantive bridges of `thm:exponential`
(`Extension.Integration.ExponentialClassificationBridge` and
`Extension.ReleaseReconciliation.ExponentialFiveWayBridge`), removes all opaque `Prop`
parameters, and explicitly incorporates the 6th criterion (abstract variety isomorphism
and stable `× 𝔸ʲ` abstract isomorphism) from `cohomology.tex` (L321–344, L2512–2609):

1. **Unconditional `(3) ⇒ CascadeCorootsMod2Indep`** (`expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep`):
   from any mod-2 dependence `∑ c_β β^∨ = 0` of cascade coroots, constructs an explicit
   positive-cascade vector `v = ∑ c_β E_β ∈ ker(ad X)` and proves that the `(-β)`-weight
   component of `localAd y_* v` is `c_β • localAd n_β E_β ≠ 0`, contradicting `localAd y_* v = v`.
2. **Symmetric Condition (1) & unconditional `(1) ⇒ CascadeCorootsMod2Indep`**
   (`HasDominantEquivariantRationalMapSymm`, `dominantRationalSymm_implies_cascadeCorootsMod2Indep`):
   proves Zariski openness of the open `B`-orbits `B · n ⊆ I` and `B · X ⊆ N`, derives the
   `Trunc K 2` stabilizer inclusion in both directions `N ⇢ I` and `I ⇢ N`, matches dimensions
   via `OrbitRanks`, and kills `v ∈ ker(ad X) ∩ Lie U`.
3. **Concrete Condition (5) & unconditional `(5) ⇒ CascadeCorootsMod2Indep`**
   (`ConeOrNormHasGoodFiltration`, `coneOrNormGoodFilt_implies_cascadeCorootsMod2Indep`):
   replaces opaque `ConeOrNormGoodFilt` with a concrete `d.GoodFiltration` on an integral
   birational `G`-equivariant extension `k[N] ≤ R ≤ k[N]^ν`, proves height-sorting of arbitrary
   good filtrations via Frobenius reciprocity (`Split.matrix`), combines `HighestMonoid.qbuGenerator`
   with `ReleaseReconciliation.poly_growth_forces_a_zero` to force `a_add = 0`.
4. **Unconditional Root-Datum Equivalence & Exclusions for Condition (4)**:
   `cascadeCorootsMod2Indep_iff_antiFixedCocharEqCascadeSpan`,
   `cascadeCorootsMod2Indep_implies_noExtraLongNegatedRoot`,
   `cascadeCorootsMod2Indep_excludes_adjacent_long_fixed`, and
   `cascadeCorootsMod2Indep_excludes_G2_long_A2`.
5. **Explicit 6th Criterion, Unconditional Core (`thm_exponential_unconditional_core`),
   Non-Opaque 7-Way Theorem D (`thm_exponential_six_way`), and Concrete `SL₂`/`PGL₂` Verifications**
   (`sl2_all_six_conditions_hold`, `pgl2_all_conditions_fail`).
-/

namespace CharTwo.ExtensionA204.IntegrationDischarge
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol CharTwo.Symbol.Jets
open CharTwo.Extension.RootWeights CharTwo.Extension.Rigidity
open CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.Splitting CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.Integration
open CharTwo.Extension.ReleaseReconciliation
open CharTwo.ExtensionA204.ChowObstruction
open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## Section 1: Unconditional Discharge of `(3) ⇒ CascadeCorootsMod2Indep` -/

section DischargeCondition3

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- Cast `ZMod 2 →+* K` for any field `K` of characteristic `2`. -/
def zmod2Cast (K : Type) [Field K] [CharP K 2] : ZMod 2 →+* K :=
  ZMod.castHom (dvd_refl 2) K

omit [Field K] [CharP K 2] in
private theorem zmod2Cast_intCast {L : Type} [Field L] [CharP L 2] (z : ℤ) :
    zmod2Cast L (z : ZMod 2) = (z : L) := by
  simp only [zmod2Cast, map_intCast]

omit [Field K] [CharP K 2] in
private theorem zmod2Cast_injective {L : Type} [Field L] [CharP L 2] :
    Function.Injective (zmod2Cast L) :=
  RingHom.injective (zmod2Cast L)

omit [CharP K 2] in
/-- **Strong orthogonality lemma**: for any signed root `α ∈ d.signedRoots` and any cascade roots
`β, γ ∈ d.cascade`, `α + γ ≠ -β`. -/
theorem no_root_add_cascade_eq_neg_cascade [Infinite K] {d : F.Data}
    (hs : d.Signed) (hnod : d.NoDouble)
    {α : F.P} (hα : α ∈ d.signedRoots) (β γ : d.cascade) :
    α + γ.val ≠ -β.val := by
  intro heq
  have hα_eq : α = (-1 : ℤ) • β.val + (-1 : ℤ) • γ.val := by
    rw [neg_one_smul, neg_one_smul]
    exact eq_sub_of_add_eq heq
  by_cases hβγ : β = γ
  · subst hβγ
    have h2 : α = (2 : ℤ) • (-β.val) := by
      rw [hα_eq, neg_one_smul, two_zsmul]
    have hneg_mem : -β.val ∈ d.signedRoots :=
      signed_neg ((d.mem_signedRoots β.val).mpr (Or.inl (d.recursion.subset β.property)))
    exact noDouble_signed hs hnod hneg_mem (h2 ▸ hα)
  · have hne : β.val ≠ γ.val := fun h => hβγ (Subtype.ext h)
    rcases (d.mem_signedRoots α).mp hα with hp | hn
    · rw [hα_eq] at hp
      exact hs.no_mix (Finset.Subset.refl _) d.recursion β.property γ.property hne
        (by decide : (-1 : ℤ) ≠ 0) (by decide : (-1 : ℤ) ≠ 0) hp
    · have hneg_eq : -α = (1 : ℤ) • β.val + (1 : ℤ) • γ.val := by
        rw [hα_eq, neg_add, neg_one_smul, neg_one_smul, neg_neg, neg_neg, one_smul, one_smul]
      rw [hneg_eq] at hn
      exact hs.no_mix (Finset.Subset.refl _) d.recursion β.property γ.property hne
        (by decide : (1 : ℤ) ≠ 0) (by decide : (1 : ℤ) ≠ 0) hn

/-- If `g : G.Point K` commutes with every `q.u t` (`t : K`), then `localAd g q.vector = q.vector`. -/
private theorem localAd_commute_param_vector [Infinite K] {a : F.P} (q : F.Parameter a)
    {g : G.Point K} (hcomm : ∀ t : K, Commute g (q.u t)) :
    localAd g q.vector = q.vector := by
  apply Subtype.ext; apply Dual.ext; intro u
  have hpoly : q.path.eval ((conjugate g⁻¹).pull u) = q.path.eval u := by
    apply Polynomial.funext; intro t
    rw [← Point.specializeAt_eval, ← Point.specializeAt_eval, q.path_at,
      localAd_pull g (q.u t) u]
    have hconj : g * q.u t * g⁻¹ = q.u t := by
      rw [(hcomm t).eq, mul_assoc, mul_inv_cancel, mul_one]
    rw [hconj]
  change q.vector.val.lin ((conjugate g⁻¹).pull u) = q.vector.val.lin u
  rw [q.vector_apply, q.vector_apply, hpoly]

/-- In characteristic 2, `G.model.ad x y = G.model.ad y x`. -/
private theorem model_ad_symm [Algebra.FiniteType K A] (x y : G.lie) :
    G.model.ad x y = G.model.ad y x := by
  apply Subtype.ext
  rw [G.model_ad, G.model_ad]
  exact add_comm _ _

/-- If every `p₁.u t` commutes with every `p₂.u s`, then `G.model.ad p₁.vector p₂.vector = 0`. -/
private theorem model_ad_commute_params [Infinite K] [Algebra.FiniteType K A]
    {a b : F.P} (p₁ : F.Parameter a) (p₂ : F.Parameter b)
    (hcomm : ∀ s t : K, Commute (p₁.u s) (p₂.u t)) :
    G.model.ad p₁.vector p₂.vector = 0 := by
  rw [← p₂.term_one p₁.vector]
  apply Subtype.ext; apply Dual.ext; intro u
  change (p₂.series p₁.vector u).coeff 1 = 0
  have hconst : p₂.series p₁.vector u = Polynomial.C (p₁.vector.val.lin u) := by
    apply Polynomial.funext; intro t
    rw [p₂.series_eval, Polynomial.eval_C]
    have hfix : localAd (p₂.u t) p₁.vector = p₁.vector :=
      localAd_commute_param_vector p₁ (fun s => (hcomm s t).symm)
    rw [hfix]
  rw [hconst, Polynomial.coeff_C_succ]

/-- For a rank-1 root `r : d.Root a` (`a ∈ d.roots`), the weight-`(-a)` projection of
`localAd (r.minus.u 1) r.plus.vector` equals `localAd r.n r.plus.vector`, which is nonzero! -/
private theorem weightProj_neg_root_localAd_minus_plus [Infinite K] [Algebra.FiniteType K A]
    {d : F.Data} (hs : d.RootSupport) (hnod : d.NoDouble)
    {a : F.P} (ha : a ∈ d.roots) (r : d.Root a) :
    d.weightProj (-a) (localAd (r.minus.u 1) r.plus.vector) = localAd r.n r.plus.vector ∧
    localAd r.n r.plus.vector ≠ 0 := by
  have hcomm_plus : ∀ t : K, Commute (r.plus.u 1) (r.plus.u t) := fun t => by
    change r.plus.u 1 * r.plus.u t = r.plus.u t * r.plus.u 1
    rw [← r.plus.add, ← r.plus.add, add_comm]
  have hfix_plus : localAd (r.plus.u 1) r.plus.vector = r.plus.vector :=
    localAd_commute_param_vector r.plus hcomm_plus
  have hgauss : localAd (r.minus.u 1) r.plus.vector =
      localAd (r.plus.u 1) (localAd r.n r.plus.vector) := by
    rw [r.gauss_one, localAd_mul, localAd_mul, hfix_plus]
  have hwn : F.T.Weight (-a) (localAd r.n r.plus.vector) := by
    have h := r.implements.adjoint r.plus.vector_weight
    rwa [d.reflection_neg a ha] at h
  have hproj : d.weightProj (-a) (localAd (r.minus.u 1) r.plus.vector) =
      localAd r.n r.plus.vector := by
    rw [hgauss]
    obtain ⟨N, hN, hexp⟩ := r.plus.expansion (localAd r.n r.plus.vector)
    rw [hexp 1, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [pow_zero, one_smul, r.plus.term_zero, d.weightProj_same hwn]
    · intro i _ hi
      rw [one_pow, one_smul]
      have hwi := r.plus.term_weight hwn i
      apply d.weightProj_other _ hwi
      intro heq
      have hp := congrArg (fun x : F.P => Lattice.pair x (d.coroot a)) heq
      rw [add_pair, neg_pair, smul_pair, (d.reflection a ha).1] at hp
      omega
  refine ⟨hproj, ?_⟩
  intro hz
  have h0 : r.plus.vector = 0 := by
    have h := congrArg (localAd r.n⁻¹) hz
    rw [← localAd_mul, inv_mul_cancel, localAd_one, map_zero] at h
    exact h
  exact r.plus_vector hs hnod ha h0

/-- For `c : d.cascade → ZMod 2` in `ker(β ↦ reduce (d.coroot β))`, the positive-cascade vector
`v = ∑ β, zmod2Cast K (c β) • (p.member β).plus.vector` lies in `ker (G.model.ad X)`. -/
theorem cascade_coroot_kernel_vector [Infinite K] [Algebra.FiniteType K A]
    {d : F.Data} {p : d.RootGroups} (hs : p.RootSpaces)
    (c : d.cascade → ZMod 2)
    (hdep : ∑ β : d.cascade, c β • OrbitLattice.reduce (d.coroot β.val) = 0) :
    let hstr := hs.support.strong p
    let X := (p.curve hstr).tangent
    let v := ∑ β : d.cascade, zmod2Cast K (c β) • (p.member β).plus.vector
    G.model.ad X v = 0 := by
  intro hstr X v
  have hX_sum : X = ∑ γ : d.cascade, (p.member γ).minus.vector := by
    dsimp only [X]
    rw [← p.tangent_sum hstr, ← Finset.sum_attach d.cascade p.vectors, Finset.attach_eq_univ]
    exact Finset.sum_congr rfl fun γ _ => p.vectors_eq (d.recursion.subset γ.property)
  have had_eq : G.model.ad X v =
      ∑ β : d.cascade, zmod2Cast K (c β) • (p.member β).corootTangent := by
    rw [hX_sum]
    change G.model.ad (∑ γ : d.cascade, (p.member γ).minus.vector)
      (∑ β : d.cascade, zmod2Cast K (c β) • (p.member β).plus.vector) = _
    rw [map_sum]
    have hlin : ∀ w : G.lie, G.model.ad (∑ γ : d.cascade, (p.member γ).minus.vector) w =
        ∑ γ : d.cascade, G.model.ad (p.member γ).minus.vector w := fun w => by
      rw [model_ad_symm, map_sum]
      refine Finset.sum_congr rfl fun γ _ => model_ad_symm _ _
    simp_rw [map_smul, hlin]
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    rw [Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
    · exact (p.member β).coroot_bracket (d.recursion.subset β.property)
    · intro γ _ hγβ
      rw [model_ad_symm]
      exact model_ad_commute_params (p.member β).plus (p.member γ).minus
        (hstr.pm β γ (Ne.symm hγβ))
  rw [had_eq]
  have hmem_T : ∑ β : d.cascade, zmod2Cast K (c β) • (p.member β).corootTangent ∈
      subgroupLie F.T.τ.range :=
    Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (p.member β).coroot_mem
  apply F.T.dChar_detect hmem_T
  intro b
  rw [map_sum]
  have hterm : ∀ β : d.cascade,
      F.T.dChar b (zmod2Cast K (c β) • (p.member β).corootTangent) =
        zmod2Cast K (c β * ((Lattice.pair b (d.coroot β.val) : ℤ) : ZMod 2)) := by
    intro β
    rw [map_smul, (p.member β).coroot_pair b, map_mul, zmod2Cast_intCast, smul_eq_mul]
  simp_rw [hterm, ← map_sum]
  have hz : ∑ β : d.cascade, c β * ((Lattice.pair b (d.coroot β.val) : ℤ) : ZMod 2) = 0 := by
    have hpair : ∀ β : d.cascade,
        ((Lattice.pair b (d.coroot β.val) : ℤ) : ZMod 2) =
          ∑ i : Fin F.rank, (b i : ZMod 2) * OrbitLattice.reduce (d.coroot β.val) i := fun β => by
      unfold Lattice.pair OrbitLattice.reduce
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => Int.cast_mul _ _
    simp_rw [hpair, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun hdep i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    calc ∑ β : d.cascade, c β * ((b i : ZMod 2) * OrbitLattice.reduce (d.coroot β.val) i)
        = (b i : ZMod 2) * ∑ β : d.cascade, c β * OrbitLattice.reduce (d.coroot β.val) i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
      _ = (b i : ZMod 2) * 0 := by rw [hi]
      _ = 0 := mul_zero _
  rw [hz, map_zero]

private theorem weightProj_zero_of_all_ne [Infinite K] [Algebra.FiniteType K A]
    {d : F.Data} (v : G.lie) {μ : F.P}
    (h : ∀ ν ∈ d.adSplit.support v, ν ≠ μ) : d.weightProj μ v = 0 := by
  conv_lhs => rw [← d.adSplit.sum_proj v, map_sum]
  refine Finset.sum_eq_zero fun ν hν => ?_
  exact d.weightProj_other (Ne.symm (h ν hν)) (d.adEig.mp (d.adSplit.weight_proj ν v))

/-- Weight-`(-β)` projection of `localAd yStar v` for a positive-cascade vector `v`. -/
private theorem weightProj_neg_cascade_localAd_yStar [IsAlgClosed K] [Algebra.FiniteType K A]
    {d : F.Data} {p : d.RootGroups} (fr : NCompatFrame p)
    (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hp : d.PositiveHeights) (hw : d.InvolutiveLongest)
    (cK : d.cascade → K) (β : d.cascade) :
    let pStar := fr.toRootGroups hs hnod hrank
    let y := yStar hex hp pStar
    let v := ∑ γ : d.cascade, cK γ • (p.member γ).plus.vector
    d.weightProj (-β.val) (localAd y v) =
      cK β • localAd (p.member β).n (p.member β).plus.vector := by
  intro pStar y v
  have hstr : p.Strong := hs.support.strong p
  have hy_eq : y = p.lowerProduct 1 * correctionProduct hex hp pStar 1 := by
    dsimp only [y]
    rw [yStar, correctedPoint, fr.toRootGroups_lowerProduct hs hnod hrank hex hw 1]
  rw [hy_eq, localAd_mul]
  -- Step A: Invariant for `correctionProduct`: preserves all cascade `+2` components, and all
  -- other nonzero weights have `d.degree μ ≤ -6` or (`d.degree μ = -2` and `∀ δ, μ ≠ -δ`).
  let GoodCorr (w : G.lie) : Prop :=
    (∀ μ : F.P, d.weightProj μ w ≠ 0 →
      d.degree μ ≤ -6 ∨
      (d.degree μ = -2 ∧ ∀ δ : d.cascade, μ ≠ -δ.val) ∨
      (d.degree μ = 2 ∧ μ ∈ d.cascade)) ∧
    (∀ δ : d.cascade, d.weightProj δ.val w = d.weightProj δ.val v)
  have hGood_step : ∀ (α : F.P) (hα : α ∈ weightNeg4 d) (w : G.lie),
      GoodCorr w →
      GoodCorr (localAd ((pStar.root (-α) (weightNeg4_neg_mem_roots d hex hp hα)).minus.u 1) w) := by
    intro α hα w ⟨hw_wt, hw_cas⟩
    let q := (pStar.root (-α) (weightNeg4_neg_mem_roots d hex hp hα)).minus
    have hq_wt : -(-α) = α := neg_neg α
    have hα_s : α ∈ d.signedRoots := ((mem_negatedRoots d).mp (Finset.mem_filter.mp hα).1).1
    have hα_deg : d.degree α = -4 := (Finset.mem_filter.mp hα).2
    -- For each weight vector `x` of weight `μ` appearing in `w`, `localAd (q.u 1) x - x`
    -- has only weights `μ + i • α` (`i ≥ 1`).
    have hshift : ∀ (μ : F.P) (x : G.lie), F.T.Weight μ x →
        (d.degree μ ≤ -6 ∨ (d.degree μ = -2 ∧ ∀ δ : d.cascade, μ ≠ -δ.val) ∨
          (d.degree μ = 2 ∧ μ ∈ d.cascade)) →
        ∀ ν : F.P, d.weightProj ν (localAd (q.u 1) x - x) ≠ 0 →
          d.degree ν ≤ -6 ∨ (d.degree ν = -2 ∧ ∀ δ : d.cascade, ν ≠ -δ.val) := by
      intro μ x hx hμ_cases ν hν_ne
      obtain ⟨N, hN, hexp⟩ := q.expansion x
      have hdiff : localAd (q.u 1) x - x =
          ∑ i ∈ (Finset.range N).erase 0, q.term x i := by
        rw [hexp 1, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < N)),
          pow_zero, one_smul, q.term_zero, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun i _ => by rw [one_pow, one_smul]
      rw [hdiff, map_sum] at hν_ne
      have hex_i : ∃ i ∈ (Finset.range N).erase 0, d.weightProj ν (q.term x i) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hν_ne (Finset.sum_eq_zero hall)
      obtain ⟨i, hi_mem, hi_ne⟩ := hex_i
      have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi_mem)
      have hwt_i : F.T.Weight (μ + (i : ℤ) • α) (q.term x i) := by
        have h1 : F.T.Weight (μ + (i : ℤ) • (-(-α))) (q.term x i) := q.term_weight hx i
        have h2 : μ + (i : ℤ) • (-(-α)) = μ + (i : ℤ) • α := by rw [hq_wt]
        exact h2 ▸ h1
      have hν_eq : ν = μ + (i : ℤ) • α := by
        by_contra hne
        exact hi_ne (d.weightProj_other hne hwt_i)
      have hdeg_ν : d.degree ν = d.degree μ - 4 * (i : ℤ) := by
        rw [hν_eq, d.degree_add]
        have hpair : d.degree ((i : ℤ) • α) = (i : ℤ) * d.degree α := smul_pair _ _ _
        rw [hpair, hα_deg]
        ring
      rcases hμ_cases with h6 | ⟨h2, _⟩ | ⟨hp2, hμ_cas⟩
      · left; omega
      · left; omega
      · by_cases hi1 : i = 1
        · right
          refine ⟨by omega, fun δ => ?_⟩
          rw [hν_eq, hi1, Nat.cast_one, one_smul, add_comm]
          exact no_root_add_cascade_eq_neg_cascade hs.support.signed hnod hα_s δ ⟨μ, hμ_cas⟩
        · left; omega
    -- Apply `hshift` to `w = ∑ μ, weightProj μ w`.
    have hdiff_w : ∀ ν : F.P, d.weightProj ν (localAd (q.u 1) w - w) ≠ 0 →
        d.degree ν ≤ -6 ∨ (d.degree ν = -2 ∧ ∀ δ : d.cascade, ν ≠ -δ.val) := by
      intro ν hν_ne
      have hsum_diff : localAd (q.u 1) w - w =
          ∑ μ ∈ d.adSplit.support w, (localAd (q.u 1) (d.weightProj μ w) - d.weightProj μ w) := by
        conv_lhs => rw [← d.adSplit.sum_proj w]
        rw [map_sum, ← Finset.sum_sub_distrib]
        rfl
      rw [hsum_diff, map_sum] at hν_ne
      have hex_μ : ∃ μ ∈ d.adSplit.support w,
          d.weightProj ν (localAd (q.u 1) (d.weightProj μ w) - d.weightProj μ w) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hν_ne (Finset.sum_eq_zero hall)
      obtain ⟨μ, hμ_supp, hμ_ne⟩ := hex_μ
      have hμ_nz : d.weightProj μ w ≠ 0 := by
        intro h0
        rw [h0, map_zero, sub_self, map_zero] at hμ_ne
        exact hμ_ne rfl
      exact hshift μ (d.weightProj μ w) (d.adEig.mp (d.adSplit.weight_proj μ w))
        (hw_wt μ hμ_nz) ν hμ_ne
    refine ⟨fun ν hν => ?_, fun δ => ?_⟩
    · by_cases h0 : d.weightProj ν w = 0
      · have hne' : d.weightProj ν (localAd (q.u 1) w - w) ≠ 0 := by
          rw [map_sub, h0, sub_zero]; exact hν
        rcases hdiff_w ν hne' with h6 | h2
        · exact Or.inl h6
        · exact Or.inr (Or.inl h2)
      · exact hw_wt ν h0
    · rw [← hw_cas δ]
      apply sub_eq_zero.mp
      rw [← map_sub]
      by_contra hne
      have hdegδ : d.degree δ.val = 2 := hex.degree_root hw δ.val δ.property
      rcases hdiff_w δ.val hne with h6 | ⟨h2, _⟩ <;> omega
  have hGood_v : GoodCorr v := by
    refine ⟨fun μ hμ => ?_, fun _ => rfl⟩
    dsimp only [v] at hμ
    rw [map_sum] at hμ
    have hex_γ : ∃ γ : d.cascade, d.weightProj μ (cK γ • (p.member γ).plus.vector) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hμ (Finset.sum_eq_zero fun γ _ => hall γ)
    obtain ⟨γ, hγ⟩ := hex_γ
    rw [map_smul] at hγ
    have hμγ : μ = γ.val := by
      by_contra hne
      rw [d.weightProj_other hne (p.member γ).plus.vector_weight, smul_zero] at hγ
      exact hγ rfl
    rw [hμγ]
    exact Or.inr (Or.inr ⟨hex.degree_root hw γ.val γ.property, γ.property⟩)
  have hGood_w1 : GoodCorr (localAd (correctionProduct hex hp pStar 1) v) := by
    unfold correctionProduct
    simp only [one_pow]
    have h1 : ∀ (l : List ↥(weightNeg4 d)),
        GoodCorr (localAd (l.map fun α =>
          (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1).prod v) := by
      intro l
      induction l with
      | nil => simpa only [List.map_nil, List.prod_nil, localAd_one] using hGood_v
      | cons α l ih =>
        simp only [List.map_cons, List.prod_cons, localAd_mul]
        exact hGood_step α.val α.property _ ih
    exact h1 (neg4List d)
  -- Step B: Decompose `w1 = v + w_rest`. `w_rest` has `RestVec`, preserved by `p.lowerProduct 1`.
  set w1 := localAd (correctionProduct hex hp pStar 1) v
  set w_rest := w1 - v
  have hw1_eq : w1 = v + w_rest := (add_sub_cancel v w1).symm
  let RestVec (u : G.lie) : Prop :=
    ∀ μ : F.P, d.weightProj μ u ≠ 0 →
      d.degree μ ≤ -4 ∨ (d.degree μ = -2 ∧ ∀ δ : d.cascade, μ ≠ -δ.val)
  have hRest_w : RestVec w_rest := by
    intro μ hμ
    have hsub : d.weightProj μ w_rest = d.weightProj μ w1 - d.weightProj μ v := map_sub _ _ _
    by_cases hμ_cas : μ ∈ d.cascade
    · rw [hsub, hGood_w1.2 ⟨μ, hμ_cas⟩, sub_self] at hμ
      exact (hμ rfl).elim
    · have hv0 : d.weightProj μ v = 0 := by
        dsimp only [v]; rw [map_sum]
        refine Finset.sum_eq_zero fun γ _ => ?_
        rw [map_smul, d.weightProj_other (fun h : μ = γ.val => hμ_cas (h ▸ γ.property))
          (p.member γ).plus.vector_weight, smul_zero]
      rw [hsub, hv0, sub_zero] at hμ
      rcases hGood_w1.1 μ hμ with h6 | h2 | ⟨_, hmem⟩
      · exact Or.inl (by omega)
      · exact Or.inr h2
      · exact (hμ_cas hmem).elim
  have hRest_step : ∀ (δ : d.cascade) (u : G.lie), RestVec u →
      RestVec (localAd ((p.member δ).minus.u 1) u) := by
    intro δ u hu
    let q := (p.member δ).minus
    have hdegδ : d.degree (-δ.val) = -2 := by
      have h1 : d.degree (-δ.val) = -d.degree δ.val := neg_pair _ _
      rw [h1, hex.degree_root hw δ.val δ.property]
    have hdiff_u : ∀ ν : F.P, d.weightProj ν (localAd (q.u 1) u - u) ≠ 0 →
        d.degree ν ≤ -4 := by
      intro ν hν_ne
      have hsum_diff : localAd (q.u 1) u - u =
          ∑ μ ∈ d.adSplit.support u, (localAd (q.u 1) (d.weightProj μ u) - d.weightProj μ u) := by
        conv_lhs => rw [← d.adSplit.sum_proj u]
        rw [map_sum, ← Finset.sum_sub_distrib]; rfl
      rw [hsum_diff, map_sum] at hν_ne
      have hex_μ : ∃ μ ∈ d.adSplit.support u,
          d.weightProj ν (localAd (q.u 1) (d.weightProj μ u) - d.weightProj μ u) ≠ 0 := by
        by_contra hall; push Not at hall; exact hν_ne (Finset.sum_eq_zero hall)
      obtain ⟨μ, _, hμ_ne⟩ := hex_μ
      have hμ_nz : d.weightProj μ u ≠ 0 := by
        intro h0; rw [h0, map_zero, sub_self, map_zero] at hμ_ne; exact hμ_ne rfl
      obtain ⟨N, hN, hexp⟩ := q.expansion (d.weightProj μ u)
      have hdiff_μ : localAd (q.u 1) (d.weightProj μ u) - d.weightProj μ u =
          ∑ i ∈ (Finset.range N).erase 0, q.term (d.weightProj μ u) i := by
        rw [hexp 1, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < N)),
          pow_zero, one_smul, q.term_zero, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun i _ => by rw [one_pow, one_smul]
      rw [hdiff_μ, map_sum] at hμ_ne
      have hex_i : ∃ i ∈ (Finset.range N).erase 0,
          d.weightProj ν (q.term (d.weightProj μ u) i) ≠ 0 := by
        by_contra hall; push Not at hall; exact hμ_ne (Finset.sum_eq_zero hall)
      obtain ⟨i, hi_mem, hi_ne⟩ := hex_i
      have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi_mem)
      have hwt_i := q.term_weight (d.adEig.mp (d.adSplit.weight_proj μ u)) i
      have hν_eq : ν = μ + (i : ℤ) • (-δ.val) := by
        by_contra hne; exact hi_ne (d.weightProj_other hne hwt_i)
      have hdeg_ν : d.degree ν = d.degree μ - 2 * (i : ℤ) := by
        rw [hν_eq, d.degree_add]
        unfold Data.degree at hdegδ ⊢
        rw [smul_pair, hdegδ]; ring
      rcases hu μ hμ_nz with h4 | ⟨h2, _⟩ <;> omega
    intro ν hν
    by_cases h0 : d.weightProj ν u = 0
    · have hne' : d.weightProj ν (localAd (q.u 1) u - u) ≠ 0 := by
        rw [map_sub, h0, sub_zero]; exact hν
      exact Or.inl (hdiff_u ν hne')
    · exact hu ν h0
  have hRest_lower : RestVec (localAd (p.lowerProduct 1) w_rest) := by
    unfold RootGroups.lowerProduct
    have h1 : ∀ (l : List d.cascade),
        RestVec (localAd (l.map fun i => (p.member i).minus.u 1).prod w_rest) := by
      intro l
      induction l with
      | nil => simpa only [List.map_nil, List.prod_nil, localAd_one] using hRest_w
      | cons δ l ih =>
        simp only [List.map_cons, List.prod_cons, localAd_mul]
        exact hRest_step δ _ ih
    exact h1 d.order
  have hproj_rest : d.weightProj (-β.val) (localAd (p.lowerProduct 1) w_rest) = 0 := by
    by_contra hne
    have hdegβ : d.degree (-β.val) = -2 := by
      have h1 : d.degree (-β.val) = -d.degree β.val := neg_pair _ _
      rw [h1, hex.degree_root hw β.val β.property]
    rcases hRest_lower (-β.val) hne with h4 | ⟨_, hall⟩
    · omega
    · exact hall β rfl
  -- Step C: Compute `localAd (p.lowerProduct 1) (p.member γ).plus.vector`.
  have hlower_on_plus : ∀ γ : d.cascade,
      localAd (p.lowerProduct 1) (p.member γ).plus.vector =
        localAd ((p.member γ).minus.u 1) (p.member γ).plus.vector := by
    intro γ
    have hlist : ∀ (l : List d.cascade), l.Nodup →
        localAd (l.map fun i => (p.member i).minus.u 1).prod (p.member γ).plus.vector =
          if γ ∈ l then localAd ((p.member γ).minus.u 1) (p.member γ).plus.vector
          else (p.member γ).plus.vector := by
      intro l hl
      induction l with
      | nil => simp [localAd_one]
      | cons a l ih =>
        obtain ⟨ha_not, hl_nd⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.prod_cons, localAd_mul, ih hl_nd, List.mem_cons]
        by_cases hγa : γ = a
        · subst hγa
          rw [ite_eq_right ha_not, ite_eq_left (Or.inl rfl)]
        · have hfix_a : localAd ((p.member a).minus.u 1) (p.member γ).plus.vector =
              (p.member γ).plus.vector :=
            localAd_commute_param_vector (p.member γ).plus (fun t => (hstr.pm γ a hγa t 1).symm)
          by_cases hγl : γ ∈ l
          · rw [ite_eq_left hγl, ite_eq_left (Or.inr hγl), ← localAd_mul,
              (hstr.mm a γ (Ne.symm hγa) 1 1).eq, localAd_mul, hfix_a]
          · rw [ite_eq_right hγl, ite_eq_right (by simp [hγa, hγl]), hfix_a]
    have hmem_ord : γ ∈ d.order := d.order_mem γ
    have hres := hlist d.order (d.ordered_nodup d.ordered)
    rwa [ite_eq_left hmem_ord] at hres
  -- Step D: Project `localAd (p.lowerProduct 1) (v + w_rest)` onto `-β`.
  rw [hw1_eq, map_add, map_add, hproj_rest, add_zero]
  dsimp only [v]
  rw [map_sum, map_sum, Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
  · rw [map_smul, map_smul, hlower_on_plus β,
      (weightProj_neg_root_localAd_minus_plus hs.support hnod (d.recursion.subset β.property)
        (p.member β)).1]
  · intro γ _ hγβ
    rw [map_smul, map_smul, hlower_on_plus γ]
    suffices h0 : d.weightProj (-β.val)
        (localAd ((p.member γ).minus.u 1) (p.member γ).plus.vector) = 0 by
      rw [h0, smul_zero]
    obtain ⟨N, _, hexp⟩ := (p.member γ).minus.expansion (p.member γ).plus.vector
    rw [hexp 1, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [one_pow, one_smul]
    have hwi := (p.member γ).minus.term_weight (p.member γ).plus.vector_weight i
    apply d.weightProj_other _ hwi
    intro heq
    have hp := congrArg (fun x : F.P => Lattice.pair x (d.coroot β.val)) heq
    rw [neg_pair, add_pair, smul_pair, neg_pair,
      (d.reflection β.val (d.recursion.subset β.property)).1,
      hex.orthogonal hw γ.property β.property (fun h => hγβ (Subtype.ext h))] at hp
    omega

/-- **UNCONDITIONAL DISCHARGE OF `(3) ⇒ CascadeCorootsMod2Indep`** (`thm:exponential`,
`cohomology.tex` L2534–2539): if every one-parameter subgroup `t ↦ E(t • x)` acts trivially
on `ker(ad x)`, then for every flag `(F, d)` of `G`, the cascade coroots `{d.coroot β}` are
`𝔽₂`-linearly independent in `F.Y / 2 F.Y`. -/
theorem expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep [IsAlgClosed K]
    [Algebra.FiniteType K A] (red : G.Reductive) :
    ExpActsTriviallyOnKerAd red → CascadeCorootsMod2Indep red := by
  intro h3 F d
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, he⟩ := rc.extend red
  have hex : d.Expansion := hs.lattice hrank.central
  have hp : d.PositiveHeights := hs.support.signed.positive
  have hw : d.InvolutiveLongest := (hs.longestRepresentative hrank.central).involutive
  have himp : F.Implements p.n d.w₀.toLinearMap := hs.longest hrank.central
  have hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus := hs.conjugates hrank.central
  let fr := buildNCompatFrame p hs hnod hrank himp
  let pStar := fr.toRootGroups hs hnod hrank
  let hstr := hs.support.strong p
  let X := (p.curve hstr).tangent
  have hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
  let y := yStar hex hp pStar
  rw [Fintype.linearIndependent_iff]
  intro c hdep β
  let cK : d.cascade → K := fun γ => zmod2Cast K (c γ)
  let v : G.lie := ∑ γ : d.cascade, cK γ • (p.member γ).plus.vector
  have had : G.model.ad X v = 0 := cascade_coroot_kernel_vector hs c hdep
  have hfix := h3 ⟨X, hX⟩ v had 1
  have h1X : (⟨(1 : K) • X, by rw [one_smul]; exact hX⟩ : {w : G.lie // G.rsq w = 0}) = ⟨X, hX⟩ :=
    Subtype.ext (one_smul K X)
  have hexpX : (expPoint red ⟨X, hX⟩).1 = y :=
    expPoint_X_eq_yStar fr red rc hs he hnod hrank hex hp hw himp hopp
  have hy_fix : localAd y v = v := by
    rw [← hexpX, ← h1X]
    exact hfix
  have hproj_eq := congrArg (d.weightProj (-β.val)) hy_fix
  rw [weightProj_neg_cascade_localAd_yStar fr hs hnod hrank hex hp hw cK β] at hproj_eq
  have hv_proj0 : d.weightProj (-β.val) v = 0 := by
    dsimp only [v]
    rw [map_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [map_smul]
    have hne : -β.val ≠ γ.val := by
      intro heq
      have hdeg := congrArg d.degree heq
      have h1 : d.degree (-β.val) = -2 := by
        have hneg : d.degree (-β.val) = -d.degree β.val := neg_pair _ _
        rw [hneg, hex.degree_root hw β.val β.property]
      have h2 : d.degree γ.val = 2 := hex.degree_root hw γ.val γ.property
      omega
    rw [d.weightProj_other hne (p.member γ).plus.vector_weight, smul_zero]
  rw [hv_proj0] at hproj_eq
  have hnz : localAd (p.member β).n (p.member β).plus.vector ≠ 0 :=
    (weightProj_neg_root_localAd_minus_plus hs.support hnod (d.recursion.subset β.property)
      (p.member β)).2
  have hcK0 : cK β = 0 := (smul_eq_zero.mp hproj_eq).resolve_right hnz
  exact zmod2Cast_injective (hcK0.trans (map_zero (zmod2Cast K)).symm)

end DischargeCondition3

/-! ## Section 2: Symmetric Condition (1) & Unconditional Discharge of `(1) ⇒ CascadeCorootsMod2Indep` -/

section DischargeCondition1

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

/-- Lift a `K`-algebra hom `p : B →ₐ[K] R` sending `s` to a unit to `Localization.Away s →ₐ[K] R`. -/
def awayLiftAlgHom {B R : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {s : B} (p : B →ₐ[K] R) (hp : IsUnit (p s)) :
    Localization.Away s →ₐ[K] R where
  toRingHom := IsLocalization.Away.lift s hp
  commutes' k := by
    rw [IsScalarTower.algebraMap_apply K B (Localization.Away s)]
    exact (IsLocalization.Away.lift_eq s hp (algebraMap K B k)).trans (p.commutes k)

omit [CharP K 2] in
@[simp]
theorem awayLiftAlgHom_algebraMap {B R : Type} [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {s : B} (p : B →ₐ[K] R) (hp : IsUnit (p s)) (b : B) :
    awayLiftAlgHom p hp (algebraMap B (Localization.Away s) b) = p b :=
  IsLocalization.Away.lift_eq s hp b

omit [CharP K 2] in
theorem awayLiftAlgHom_comp {B R S : Type} [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : B} (p : B →ₐ[K] R) (hp : IsUnit (p s)) (u : R →ₐ[K] S) :
    awayLiftAlgHom (u.comp p) (hp.map u) = u.comp (awayLiftAlgHom p hp) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext b
  change awayLiftAlgHom (u.comp p) (hp.map u) (algebraMap B (Localization.Away s) b) =
    u (awayLiftAlgHom p hp (algebraMap B (Localization.Away s) b))
  exact (awayLiftAlgHom_algebraMap (u.comp p) (hp.map u) b).trans
    (congrArg u (awayLiftAlgHom_algebraMap p hp b).symm)

/-- **Scheme-theoretic dominant `G`-equivariant rational map `Spec B₂ ⇢ Spec B₁`**:
an injective `K`-algebra homomorphism `f : B₁ →ₐ[K] Localization.Away s₀` for a nonzero `s₀ : B₂`
commuting with the `G(R)`-action on every `R`-point in the principal open `D(s₀)`. -/
def DominantEquivariantRationalMap {B₁ B₂ : Type} [CommRing B₁] [Algebra K B₁]
    [CommRing B₂] [Algebra K B₂]
    (X₁ : G.AlgebraAction B₁) (X₂ : G.AlgebraAction B₂) : Prop :=
  ∃ (s₀ : B₂) (_ : s₀ ≠ 0) (f : B₁ →ₐ[K] Localization.Away s₀),
    Function.Injective f ∧
    ∀ (R : Type) [CommRing R] [Algebra K R]
      (p : B₂ →ₐ[K] R) (hp : IsUnit (p s₀))
      (g : G.Point R) (hgp : IsUnit (X₂.point p g s₀)),
      (awayLiftAlgHom (X₂.point p g) hgp).comp f =
        X₁.point ((awayLiftAlgHom p hp).comp f) g

/-- **Symmetric Condition (1) of `thm:exponential`** (`cohomology.tex` L329–330):
there exists a dominant `G`-equivariant rational map `N ⇢ I` OR `I ⇢ N`. -/
def HasDominantEquivariantRationalMapSymm [Algebra.FiniteType K A] (red : G.Reductive) : Prop :=
  DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∨
  DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth)

/-- **UNCONDITIONAL `(2) ⇒ (1)` (symmetric)**: any equivariant variety isomorphism `E : N ≃ I`
yields a dominant equivariant rational map `N ⇢ I` (with `s₀ = 1`). -/
theorem expIsVarietyIso_implies_dominantRationalSymm [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) :
    ExpIsVarietyIso red → HasDominantEquivariantRationalMapSymm red := by
  rintro ⟨e, heq, _⟩
  left
  have h1ne : (1 : G.Cone) ≠ 0 := by
    have : Nontrivial G.Cone :=
      (coneEval (0 : G.lie) G.local_rsq_zero).toRingHom.domain_nontrivial
    exact one_ne_zero
  let ι : G.Cone →ₐ[K] Localization.Away (1 : G.Cone) :=
    IsScalarTower.toAlgHom K G.Cone (Localization.Away (1 : G.Cone))
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (1 : G.Cone) hxy
    simpa only [one_pow, one_mul] using hn
  refine ⟨1, h1ne, ι.comp e.toAlgHom, hι_inj.comp e.injective, ?_⟩
  intro R _ _ p hp g hgp
  have hcomp : ∀ (q : G.Cone →ₐ[K] R) (hq : IsUnit (q 1)),
      (awayLiftAlgHom q hq).comp (ι.comp e.toAlgHom) = q.comp e.toAlgHom := fun q hq => by
    apply AlgHom.ext; intro b
    exact awayLiftAlgHom_algebraMap q hq (e b)
  rw [hcomp ( (G.coneAction red.smooth).point p g ) hgp, hcomp p hp]
  exact heq.forward p g

/-! #### Dual-number stabilizer helpers (local copy of `Trunc K 2` test lemmas) -/

private def dualPoint (G : AffineGroup K A) (v : G.lie) : G.Point (Trunc K 2) :=
  DualTest.point (G := G) (S := K) (v := v.val.lin) (by
    intro a b
    have h := (G.mem_lie v.val).mp v.property a b
    simpa [Point.one_eval, Algebra.smul_def, mul_comm] using h)

omit [CharP K 2] in
private theorem dualPoint_origin (v : G.lie) (a : A) :
    DualTest.origin K K ((dualPoint G v).eval a) = G.ε a := by
  have h := congrArg (fun p : G.Point K => p.eval a) (DualTest.point_origin (G := G) (S := K)
    (v := v.val.lin) (by
      intro x y
      have hz := (G.mem_lie v.val).mp v.property x y
      simpa [Point.one_eval, Algebra.smul_def, mul_comm] using hz))
  simpa [dualPoint, Point.extend_eval, Point.one_eval] using h

omit [CharP K 2] in
private theorem dualPoint_slope (v : G.lie) (a : A) :
    DualTest.slope K K ((dualPoint G v).eval a) = v.val.lin a := by
  have h := LinearMap.congr_fun (DualTest.point_slope (G := G) (S := K)
    (v := v.val.lin) (by
      intro x y
      have hz := (G.mem_lie v.val).mp v.property x y
      simpa [Point.one_eval, Algebra.smul_def, mul_comm] using hz)) a
  simpa [dualPoint] using h

omit [CharP K 2] in
private theorem trunc2_ext {u v : Trunc K 2}
    (h0 : DualTest.origin K K u = DualTest.origin K K v)
    (h1 : DualTest.slope K K u = DualTest.slope K K v) : u = v := by
  obtain ⟨p, rfl⟩ := cut_surjective (K := K) 2 u
  obtain ⟨q, rfl⟩ := cut_surjective (K := K) 2 v
  rw [DualTest.origin_cut, DualTest.origin_cut] at h0
  rw [DualTest.slope_cut, DualTest.slope_cut] at h1
  apply cut_eq_iff.mpr
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub]
  rcases Nat.lt_succ_iff.mp hd with rfl | h0'
  · exact sub_eq_zero.mpr h1
  · rcases Nat.eq_zero_of_le_zero h0' with rfl
    exact sub_eq_zero.mpr h0

omit [CharP K 2] in
private theorem conv_origin_slope_d (f g : A →ₗ[K] Trunc K 2) (a : A) :
    DualTest.origin K K (G.conv f g a) =
      G.conv ((DualTest.origin K K).toLinearMap.comp f)
        ((DualTest.origin K K).toLinearMap.comp g) a ∧
    DualTest.slope K K (G.conv f g a) =
      G.conv ((DualTest.origin K K).toLinearMap.comp f) ((DualTest.slope K K).comp g) a +
      G.conv ((DualTest.slope K K).comp f) ((DualTest.origin K K).toLinearMap.comp g) a := by
  rw [AffineGroup.conv_apply, AffineGroup.conv_apply, AffineGroup.conv_apply, AffineGroup.conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    refine ⟨?_, ?_⟩
    · rw [map_add, map_add, map_add, h₁.1, h₂.1]
    · rw [map_add, map_add, map_add, map_add, h₁.2, h₂.2]; abel
  | tmul b c =>
    refine ⟨?_, ?_⟩
    · rw [pair_tmul, pair_tmul, map_mul]; rfl
    · rw [pair_tmul, pair_tmul, pair_tmul, DualTest.slope_mul]
      change DualTest.origin K K (f b) * DualTest.slope K K (g c) +
          DualTest.origin K K (g c) * DualTest.slope K K (f b) =
        DualTest.origin K K (f b) * DualTest.slope K K (g c) +
          DualTest.slope K K (f b) * DualTest.origin K K (g c)
      ring

private theorem dualPoint_inv (v : G.lie) : (dualPoint G v)⁻¹ = dualPoint G v := by
  apply inv_eq_of_mul_eq_one_right
  apply Point.ext; apply AlgHom.ext; intro a
  have hmul : (dualPoint G v * dualPoint G v).eval a =
      G.conv (dualPoint G v).eval.toLinearMap (dualPoint G v).eval.toLinearMap a := by
    rw [Point.mul_eval, AffineGroup.conv_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b c => simp only [Algebra.TensorProduct.productMap_apply_tmul, pair_tmul]; rfl
  apply trunc2_ext
  · rw [hmul, Point.one_eval, AlgHom.commutes, (conv_origin_slope_d _ _ a).1]
    have horg : (DualTest.origin K K).toLinearMap.comp (dualPoint G v).eval.toLinearMap =
        (1 : G.Point K).eval.toLinearMap := by ext b; exact dualPoint_origin v b
    rw [horg, AffineGroup.one_conv]; rfl
  · rw [hmul, Point.one_eval, (conv_origin_slope_d _ _ a).2]
    change G.conv ((DualTest.origin K K).toLinearMap.comp (dualPoint G v).eval.toLinearMap)
        ((DualTest.slope K K).comp (dualPoint G v).eval.toLinearMap) a +
      G.conv ((DualTest.slope K K).comp (dualPoint G v).eval.toLinearMap)
        ((DualTest.origin K K).toLinearMap.comp (dualPoint G v).eval.toLinearMap) a =
      DualTest.slope K K (DualTest.constant K K (G.ε a))
    rw [DualTest.slope_constant]
    have horg : (DualTest.origin K K).toLinearMap.comp (dualPoint G v).eval.toLinearMap =
        (1 : G.Point K).eval.toLinearMap := by ext b; exact dualPoint_origin v b
    have hslp : (DualTest.slope K K).comp (dualPoint G v).eval.toLinearMap = v.val.lin := by
      ext b; exact dualPoint_slope v b
    rw [horg, hslp, AffineGroup.one_conv, AffineGroup.conv_one]
    exact CharTwo.add_self_eq_zero _

private theorem dualPoint_cone_stab_iff [Algebra.FiniteType K A] (x v : G.lie) :
    G.adj (dualPoint G v)⁻¹ (G.scalarLie (Trunc K 2) x) = G.scalarLie (Trunc K 2) x ↔
      G.model.ad x v = 0 := by
  have horg_v : (DualTest.origin K K).toLinearMap.comp (dualPoint G v).eval.toLinearMap =
      (1 : G.Point K).eval.toLinearMap := by ext b; exact dualPoint_origin v b
  have hslp_v : (DualTest.slope K K).comp (dualPoint G v).eval.toLinearMap = v.val.lin := by
    ext b; exact dualPoint_slope v b
  have horg_x : (DualTest.origin K K).toLinearMap.comp (G.scalarLie (Trunc K 2) x) = x.val.lin := by
    ext b; exact AlgHom.commutes (DualTest.origin K K) (x.val.lin b)
  have hslp_x : (DualTest.slope K K).comp (G.scalarLie (Trunc K 2) x) = 0 := by
    ext b; exact DualTest.slope_constant (x.val.lin b)
  have hadj_calc : ∀ a : A,
      DualTest.origin K K (G.adj (dualPoint G v)⁻¹ (G.scalarLie (Trunc K 2) x) a) = x.val.lin a ∧
      DualTest.slope K K (G.adj (dualPoint G v)⁻¹ (G.scalarLie (Trunc K 2) x) a) =
        (G.model.ad x v).val.lin a := by
    intro a
    rw [AffineGroup.adj, inv_inv, dualPoint_inv]
    have h1 := conv_origin_slope_d (G := G)
      (G.conv (dualPoint G v).eval.toLinearMap (G.scalarLie (Trunc K 2) x))
      (dualPoint G v).eval.toLinearMap a
    have hmid_org : (DualTest.origin K K).toLinearMap.comp
        (G.conv (dualPoint G v).eval.toLinearMap (G.scalarLie (Trunc K 2) x)) = x.val.lin := by
      ext b; change DualTest.origin K K (G.conv _ _ b) = x.val.lin b
      rw [(conv_origin_slope_d _ _ b).1, horg_v, horg_x, AffineGroup.one_conv]
    have hmid_slp : (DualTest.slope K K).comp
        (G.conv (dualPoint G v).eval.toLinearMap (G.scalarLie (Trunc K 2) x)) =
        G.conv v.val.lin x.val.lin := by
      ext b; change DualTest.slope K K (G.conv _ _ b) = G.conv v.val.lin x.val.lin b
      rw [(conv_origin_slope_d _ _ b).2, hslp_x, AffineGroup.conv_zero_right,
        LinearMap.zero_apply, zero_add, hslp_v, horg_x]
    rw [hmid_org, hmid_slp, horg_v, hslp_v, AffineGroup.conv_one, AffineGroup.conv_one] at h1
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [G.model_ad]; rfl
  constructor
  · intro h
    apply Subtype.ext; apply Dual.ext; intro a
    have hs := congrArg (fun f : A →ₗ[K] Trunc K 2 => DualTest.slope K K (f a)) h
    rw [(hadj_calc a).2] at hs
    exact hs.trans (DualTest.slope_constant (x.val.lin a))
  · intro had
    apply LinearMap.ext; intro a
    apply trunc2_ext
    · rw [(hadj_calc a).1]; exact (AlgHom.commutes (DualTest.origin K K) (x.val.lin a)).symm
    · rw [(hadj_calc a).2, had]; exact (DualTest.slope_constant (x.val.lin a)).symm

private theorem dualPoint_involution_stab_iff {y : G.Point K} (hy : y ^ 2 = 1) (v : G.lie) :
    dualPoint G v * base (Trunc K 2) y * (dualPoint G v)⁻¹ = base (Trunc K 2) y ↔
      localAd y v = v := by
  have hby_sq : base (Trunc K 2) y * base (Trunc K 2) y = 1 := by
    rw [← base_mul, ← sq, hy, base_one]
  have hby_inv : (base (Trunc K 2) y)⁻¹ = base (Trunc K 2) y := inv_eq_of_mul_eq_one_right hby_sq
  have hv_sq : dualPoint G v * dualPoint G v = 1 := by
    nth_rw 1 [← dualPoint_inv v]; exact inv_mul_cancel _
  have hcomm_iff : dualPoint G v * base (Trunc K 2) y * (dualPoint G v)⁻¹ = base (Trunc K 2) y ↔
      (conjugate y⁻¹).point (dualPoint G v) = dualPoint G v := by
    rw [conjugate_point, base_inv, inv_inv, dualPoint_inv, hby_inv]
    constructor
    · intro h
      have h1 : dualPoint G v * base (Trunc K 2) y = base (Trunc K 2) y * dualPoint G v := by
        calc dualPoint G v * base (Trunc K 2) y
            = (dualPoint G v * base (Trunc K 2) y * dualPoint G v) * dualPoint G v := by
              rw [mul_assoc, hv_sq, mul_one]
          _ = base (Trunc K 2) y * dualPoint G v := by rw [h]
      calc base (Trunc K 2) y * dualPoint G v * base (Trunc K 2) y
          = dualPoint G v * (base (Trunc K 2) y * base (Trunc K 2) y) := by rw [← h1, mul_assoc]
        _ = dualPoint G v := by rw [hby_sq, mul_one]
    · intro h
      have h1 : base (Trunc K 2) y * dualPoint G v = dualPoint G v * base (Trunc K 2) y := by
        calc base (Trunc K 2) y * dualPoint G v
            = (base (Trunc K 2) y * dualPoint G v * base (Trunc K 2) y) * base (Trunc K 2) y := by
              rw [mul_assoc, hby_sq, mul_one]
          _ = dualPoint G v * base (Trunc K 2) y := by rw [h]
      calc dualPoint G v * base (Trunc K 2) y * dualPoint G v
          = base (Trunc K 2) y * (dualPoint G v * dualPoint G v) := by rw [← h1, mul_assoc]
        _ = base (Trunc K 2) y := by rw [hv_sq, mul_one]
  rw [hcomm_iff]
  constructor
  · intro hconj
    apply Subtype.ext; apply Dual.ext; intro a
    have he := congrArg (fun p : G.Point (Trunc K 2) => p.eval a) hconj
    rw [Hom.point_eval] at he
    have hs := congrArg (DualTest.slope K K) he
    rw [dualPoint_slope, dualPoint_slope] at hs
    exact hs
  · intro hfix
    apply Point.ext; apply AlgHom.ext; intro a
    apply trunc2_ext
    · rw [Hom.point_eval, dualPoint_origin, dualPoint_origin, (conjugate y⁻¹).counit a]
    · rw [Hom.point_eval, dualPoint_slope, dualPoint_slope]
      exact congrArg (fun w : G.lie => w.val.lin a) hfix

omit [CharP K 2] in
/-- Scheme-theoretic `G(Trunc K 2)`-equivariance of a rational map `f : B₁ →ₐ[K] Away s₀`
transports dual-number stabilizer membership at every `K`-point `p₀ ∈ D(s₀)`. -/
private theorem rationalMap_stab_inclusion {B₁ B₂ : Type} [CommRing B₁] [Algebra K B₁]
    [CommRing B₂] [Algebra K B₂]
    {X₁ : G.AlgebraAction B₁} {X₂ : G.AlgebraAction B₂}
    {s₀ : B₂} {f : B₁ →ₐ[K] Localization.Away s₀}
    (heq : ∀ (R : Type) [CommRing R] [Algebra K R]
      (p : B₂ →ₐ[K] R) (hp : IsUnit (p s₀))
      (g : G.Point R) (hgp : IsUnit (X₂.point p g s₀)),
      (awayLiftAlgHom (X₂.point p g) hgp).comp f =
        X₁.point ((awayLiftAlgHom p hp).comp f) g)
    (p₀ : B₂ →ₐ[K] K) (hp₀ : p₀ s₀ ≠ 0) (v : G.lie) :
    dualPoint G v ∈ (X₂.schemeStabilizer p₀).points (Trunc K 2) →
    dualPoint G v ∈ (X₁.schemeStabilizer
      ((awayLiftAlgHom p₀ (isUnit_iff_ne_zero.mpr hp₀)).comp f)).points (Trunc K 2) := by
  intro hstab
  let hp_u : IsUnit (p₀ s₀) := isUnit_iff_ne_zero.mpr hp₀
  let ι2 : K →ₐ[K] Trunc K 2 := Algebra.ofId K (Trunc K 2)
  let p₂ : B₂ →ₐ[K] Trunc K 2 := ι2.comp p₀
  have hp₂_u : IsUnit (p₂ s₀) := hp_u.map ι2
  have hstab_eq : X₂.point p₂ (dualPoint G v)⁻¹ = p₂ := hstab
  have hgp_u : IsUnit (X₂.point p₂ (dualPoint G v)⁻¹ s₀) := by rw [hstab_eq]; exact hp₂_u
  have hcomm := heq (Trunc K 2) p₂ hp₂_u (dualPoint G v)⁻¹ hgp_u
  have hlift_eq : awayLiftAlgHom p₂ hp₂_u = ι2.comp (awayLiftAlgHom p₀ hp_u) :=
    awayLiftAlgHom_comp p₀ hp_u ι2
  have hlhs : awayLiftAlgHom (X₂.point p₂ (dualPoint G v)⁻¹) hgp_u = awayLiftAlgHom p₂ hp₂_u := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s₀)
    ext b
    change awayLiftAlgHom _ hgp_u (algebraMap B₂ _ b) = awayLiftAlgHom _ hp₂_u (algebraMap B₂ _ b)
    rw [awayLiftAlgHom_algebraMap, awayLiftAlgHom_algebraMap, hstab_eq]
  change X₁.point (ι2.comp ((awayLiftAlgHom p₀ hp_u).comp f)) (dualPoint G v)⁻¹ =
    ι2.comp ((awayLiftAlgHom p₀ hp_u).comp f)
  rw [← AlgHom.comp_assoc, ← hlift_eq, ← hcomm, hlhs]

omit [CharP K 2] in
/-- **Unified Zariski openness of the dense `B`-orbit** (`cohomology.tex` L2532–2533):
for ANY finite-type `K`-algebra `B` with a `G`-action `X` and `y : B →ₐ[K] K` satisfying
`X.BorelDetects y F`, there exists a nonzero `t : B` such that EVERY `K`-point `p : B →ₐ[K] K`
with `p t ≠ 0` lies in the `F.plus`-orbit of `y` (`∃ b ∈ F.plus, p = b.eval.comp (X.orbitAt y)`). -/
theorem borel_orbit_open_of_detects [IsAlgClosed K] [Algebra.FiniteType K A]
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {F : G.Flag} {X : G.AlgebraAction B} {y : B →ₐ[K] K}
    (hdet : X.BorelDetects y F) :
    ∃ t : B, t ≠ 0 ∧ ∀ p : B →ₐ[K] K, p t ≠ 0 →
      ∃ b ∈ F.plus, p = b.eval.comp (X.orbitAt y) := by
  let := Hull.domain F.plus F.positive.1.2.1
  let : Algebra.FiniteType K (Hull.Coord F.plus) :=
    Algebra.FiniteType.of_surjective (Hull.π F.plus) (Hull.onto F.plus)
  let XB : (Hull.scheme F.plus).AlgebraAction B := X.alongHom (Hull.incl F.plus)
  have horb_eq : XB.orbitAt y = (Hull.π F.plus).comp (X.orbitAt y) := by
    apply AlgHom.ext; intro b
    apply (Hull.scheme F.plus).separating_of_reduced
    intro g
    rw [AlgHom.comp_apply]
    change g.eval (XB.orbitAt y b) = ((Hull.incl F.plus).point g).eval (X.orbitAt y b)
    rw [AlgebraAction.orbitAt_eval, AlgebraAction.orbitAt_eval]
    change y (XB.point (AlgHom.id K B) (base B g⁻¹) b) =
      y (X.point (AlgHom.id K B) (base B ((Hull.incl F.plus).point g)⁻¹) b)
    rw [X.alongHom_point]
    congr 2
  have hinj : Function.Injective (XB.orbitAt y) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    apply hdet b
    intro g hg
    have hm : Hull.π F.plus (X.orbitAt y b) = 0 := by
      rw [← AlgHom.comp_apply, ← horb_eq]; exact hb
    have hmem : X.orbitAt y b ∈ Hull.ideal F.plus := Ideal.Quotient.eq_zero_iff_mem.mp hm
    exact hmem g hg
  have hcov : OrbitOpen.Covers (XB.orbitAt y) (OrbitOpen.charts (XB.orbitAt y)) :=
    OrbitOpen.orbit_cover_domain XB y hinj
  have himg := OrbitOpen.spectrum_image hinj hcov
  -- `charts (XB.orbitAt y)` is nonempty since its image spans `⊤`.
  have hne : (OrbitOpen.charts (XB.orbitAt y)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    unfold OrbitOpen.Covers at hcov
    rw [hemp, Set.image_empty, Ideal.span_empty] at hcov
    exact zero_ne_one (Ideal.mem_bot.mp ((Ideal.eq_top_iff_one _).mp hcov)).symm
  obtain ⟨t, ht_chart⟩ := hne
  refine ⟨t, ht_chart.1, fun p hpt => ?_⟩
  let qP : PrimeSpectrum B := ⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime p.toRingHom⟩
  have hq_loc : qP ∈ OrbitOpen.locus (OrbitOpen.charts (XB.orbitAt y)) := by
    change qP ∉ PrimeSpectrum.zeroLocus (OrbitOpen.charts (XB.orbitAt y))
    rw [PrimeSpectrum.mem_zeroLocus]
    intro hsub
    exact hpt (RingHom.mem_ker.mp (hsub ht_chart))
  rw [← himg] at hq_loc
  obtain ⟨P, hP⟩ := hq_loc
  obtain ⟨M, hM_max, hPM⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
  obtain ⟨fM, hfM⟩ := Vertex.maximal_character K M
  have hp_ker_max : (RingHom.ker p.toRingHom).IsMaximal := by
    have hsurj : Function.Surjective p.toRingHom := fun c => ⟨algebraMap K B c, p.commutes c⟩
    exact RingHom.ker_isMaximal_of_surjective p.toRingHom hsurj
  have hker_le : RingHom.ker p.toRingHom ≤ RingHom.ker (fM.comp (XB.orbitAt y)).toRingHom := by
    intro b hb
    change fM (XB.orbitAt y b) = 0
    rw [← RingHom.mem_ker, hfM]
    have hbP : XB.orbitAt y b ∈ P.asIdeal := by
      have : b ∈ (PrimeSpectrum.comap (XB.orbitAt y).toRingHom P).asIdeal := by rwa [hP]
      exact this
    exact hPM hbP
  have hker_eq : RingHom.ker (fM.comp (XB.orbitAt y)).toRingHom = RingHom.ker p.toRingHom :=
    (hp_ker_max.eq_of_le (RingHom.ker_ne_top _) hker_le).symm
  have hp_eq : p = fM.comp (XB.orbitAt y) := by
    apply AlgHom.ext; intro b
    have hsub : b - algebraMap K B (p b) ∈ RingHom.ker p.toRingHom := by
      change p (b - algebraMap K B (p b)) = 0
      rw [map_sub, p.commutes, Algebra.algebraMap_self_apply, sub_self]
    rw [← hker_eq] at hsub
    have h0 : fM (XB.orbitAt y (b - algebraMap K B (p b))) = 0 := hsub
    rw [map_sub, AlgHom.commutes, map_sub, fM.commutes, sub_eq_zero] at h0
    exact h0.symm
  let bpt : (Hull.scheme F.plus).Point K := ⟨fM⟩
  let b : G.Point K := (Hull.incl F.plus).point bpt
  have hb_mem : b ∈ F.plus := by
    rw [← Hull.rational F.plus F.positive.1.1]
    exact ⟨bpt, rfl⟩
  refine ⟨b, hb_mem, ?_⟩
  rw [hp_eq, horb_eq]
  rfl

/-- `F.plus` preserves `Highest.unipotentLie F d = subgroupLie (F.T.rising d.twiceRho)` under `localAd`. -/
private theorem unipotentLie_localAd_mem_of_borel [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) {F : G.Flag} (d : F.Data)
    {b : G.Point K} (hb : b ∈ F.plus) {v : G.lie} (hv : v ∈ Highest.unipotentLie F d) :
    localAd b v ∈ Highest.unipotentLie F d := by
  apply Highest.subgroupLie_localAd_mem _ hv
  intro u hu
  have huU : u ∈ F.U := by
    have hrad := (d.radicals red).1
    have hmem : u ∈ (F.T.rising d.twiceRho : Set (G.Point K)) := hu
    rwa [← hrad] at hmem
  have hconjU : b * u * b⁻¹ ∈ F.U := by
    have h1 := unipotents_conj (B := F.plus) (C := F.plus) (t := b⁻¹) huU
      (by rw [inv_inv]; exact F.plus.mul_mem (F.plus.mul_mem hb huU.1) (F.plus.inv_mem hb))
    rwa [inv_inv] at h1
  have hrad := (d.radicals red).1
  change b * u * b⁻¹ ∈ (F.T.rising d.twiceRho : Set (G.Point K))
  rwa [← hrad]

/-- `localAd p.n` has no nonzero fixed vectors in `Highest.unipotentLie F d` (`ker(1 - Ad n) ∩ Lie U = 0`). -/
private theorem unipotentLie_inter_ker_involution_eq_bot [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    (hs : p.RootSpaces) (himp : F.Implements p.n d.w₀.toLinearMap) (ho : d.Opposes)
    {v : G.lie} (hvU : v ∈ Highest.unipotentLie F d) (hfix : localAd p.n v = v) :
    v = 0 := by
  -- Every weight of `v ∈ unipotentLie F d` lies in `d.roots`.
  have hv_pos : ∀ μ : F.P, d.weightProj μ v ≠ 0 → μ ∈ d.roots := by
    have hspan := Highest.unipotentLie_eq_span red F d hs
    rw [hspan] at hvU
    intro μ hμ
    by_contra hnot
    apply hμ
    refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hvU
    rintro _ ⟨α, rfl⟩
    exact d.weightProj_other (fun h => hnot (h ▸ α.property)) (p.root α.val α.property).plus.vector_weight
  -- `localAd p.n` maps every weight `μ ∈ d.roots` to `d.w₀ μ ∈ -d.roots`, disjoint from `d.roots`.
  rw [← d.adSplit.sum_proj v]
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_contra hμ_nz
  have hμ_r : μ ∈ d.roots := hv_pos μ hμ_nz
  have hneg_w : -d.w₀ μ ∈ d.roots := ho μ hμ_r
  have hw_not : d.w₀ μ ∉ d.roots := fun h => hs.support.signed.asymmetric hneg_w (by rwa [neg_neg])
  have hwt_n : F.T.Weight (d.w₀ μ) (localAd p.n (d.weightProj μ v)) :=
    himp.adjoint (d.adEig.mp (d.adSplit.weight_proj μ v))
  have hproj_n : d.weightProj (d.w₀ μ) (localAd p.n v) = localAd p.n (d.weightProj μ v) := by
    conv_lhs => rw [← d.adSplit.sum_proj v, map_sum, map_sum]
    have hμ_supp : μ ∈ d.adSplit.support v := by
      by_contra hnot
      exact hμ_nz (weightProj_zero_of_all_ne v fun ν hν h => hnot (h ▸ hν))
    rw [Finset.sum_eq_single_of_mem μ hμ_supp]
    · exact d.weightProj_same hwt_n
    · intro ν _ hνμ
      exact d.weightProj_other (fun h => hνμ (d.w₀.injective h.symm))
        (himp.adjoint (d.adEig.mp (d.adSplit.weight_proj ν v)))
  rw [hfix] at hproj_n
  have h0 : d.weightProj (d.w₀ μ) v = 0 := by
    by_contra hne; exact hw_not (hv_pos (d.w₀ μ) hne)
  rw [h0] at hproj_n
  have hnz' : localAd p.n (d.weightProj μ v) ≠ 0 := by
    intro hz
    have hback := congrArg (localAd p.n⁻¹) hz
    rw [← localAd_mul, inv_mul_cancel, localAd_one, map_zero] at hback
    exact hμ_nz hback
  exact hnz' hproj_n.symm

/-- **UNCONDITIONAL DISCHARGE OF `(1) ⇒ CascadeCorootsMod2Indep`** (`thm:exponential`,
`cohomology.tex` L2530–2539): ANY dominant `G`-equivariant rational map in EITHER direction
(`N ⇢ I` OR `I ⇢ N`) unconditionally forces `CascadeCorootsMod2Indep red`! -/
theorem dominantRationalSymm_implies_cascadeCorootsMod2Indep [IsAlgClosed K]
    [Algebra.FiniteType K A] (red : G.Reductive) :
    HasDominantEquivariantRationalMapSymm red → CascadeCorootsMod2Indep red := by
  intro h1 F d
  let := red.domain
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, he⟩ := rc.extend red
  have hex : d.Expansion := hs.lattice hrank.central
  have hw : d.InvolutiveLongest := (hs.longestRepresentative hrank.central).involutive
  have himp : F.Implements p.n d.w₀.toLinearMap := hs.longest hrank.central
  have ho : d.Opposes := hs.opposition hrank.central
  let hstr := hs.support.strong p
  let E : ↥d.cascade → G.lie := fun i => (p.member i).minus.vector
  have hE : d.NegativeVectors E := fun i =>
    ⟨(p.member i).minus_vector hs.support hnod (d.recursion.subset i.property),
      (p.member i).minus.vector_weight⟩
  have hX_eq : ∑ i : d.cascade, E i = (p.curve hstr).tangent := by
    rw [← p.tangent_sum hstr, ← Finset.sum_attach d.cascade p.vectors, Finset.attach_eq_univ]
    exact Finset.sum_congr rfl fun i _ => (p.vectors_eq (d.recursion.subset i.property)).symm
  have hpn_eq : rc.n = p.n := by
    change (d.order.map fun i => (rc.root i).n).prod = (d.order.map fun i => (p.member i).n).prod
    congr 1; exact List.map_congr_left fun i _ => congrArg Root.n (he i).symm
  obtain ⟨hn_rc, hX_sum_rsq, o, r_ranks, _, _⟩ := (d.degrees red).both rc hE
  set X := ∑ i : d.cascade, E i
  have hn : p.n ^ 2 = 1 := hpn_eq ▸ hn_rc
  -- Helper: from `ker(ad X) ∩ unipotentLie F d = ⊥`, conclude `LinearIndependent` of cascade coroots.
  have finish_of_ker_disjoint :
      (∀ v : G.lie, G.model.ad X v = 0 → v ∈ Highest.unipotentLie F d → v = 0) →
      LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)) := by
    intro hdisj
    rw [Fintype.linearIndependent_iff]
    intro c hdep β
    let cK : d.cascade → K := fun γ => zmod2Cast K (c γ)
    let v : G.lie := ∑ γ : d.cascade, cK γ • (p.member γ).plus.vector
    have had : G.model.ad X v = 0 := by
      rw [hX_eq]
      exact cascade_coroot_kernel_vector hs c hdep
    have hvU : v ∈ Highest.unipotentLie F d := by
      rw [Highest.unipotentLie_eq_span red F d hs]
      refine Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨γ.val, d.recursion.subset γ.property⟩, rfl⟩
    have hv0 : v = 0 := hdisj v had hvU
    have hproj := congrArg (d.weightProj β.val) hv0
    rw [map_zero] at hproj
    have hlhs : d.weightProj β.val v = cK β • (p.member β).plus.vector := by
      dsimp only [v]
      rw [map_sum, Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
      · rw [map_smul, d.weightProj_same (p.member β).plus.vector_weight]
      · intro γ _ hγβ
        rw [map_smul, d.weightProj_other (fun h => hγβ (Subtype.ext h.symm))
          (p.member γ).plus.vector_weight, smul_zero]
    rw [hlhs] at hproj
    have hnz : (p.member β).plus.vector ≠ 0 :=
      (p.member β).plus_vector hs.support hnod (d.recursion.subset β.property)
    have hcK0 : cK β = 0 := (smul_eq_zero.mp hproj).resolve_right hnz
    exact zmod2Cast_injective (hcK0.trans (map_zero (zmod2Cast K)).symm)
  -- Helper: evaluate `b.eval.comp (orbitAt ...)` on `involutionEval` and `coneEval`.
  have hinv_orbit_pt : ∀ (b : G.Point K),
      b.eval.comp ((G.involutionAction red.smooth).orbitAt (involutionEval rc.n hn_rc)) =
        involutionEval (b * rc.n * b⁻¹) (by
          rw [sq]; calc b * rc.n * b⁻¹ * (b * rc.n * b⁻¹) = b * (rc.n * rc.n) * b⁻¹ := by group
            _ = 1 := by rw [← sq, hn_rc, mul_one, mul_inv_cancel]) := by
    intro b
    apply AlgHom.ext; intro z
    obtain ⟨a, rfl⟩ := Inversion.restrict_surjective G.σ z
    have h := DFunLike.congr_fun (involution_orbit_test rc.n hn_rc red.smooth b) a
    have hbase : base K rc.n = rc.n := Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
    rw [hbase] at h
    exact h
  have hcone_orbit_pt : ∀ (b : G.Point K),
      b.eval.comp ((G.coneAction red.smooth).orbitAt (coneEval X hX_sum_rsq)) =
        coneEval (localAd b X) (by rw [localAd_sq, hX_sum_rsq, map_zero]) := by
    intro b
    rw [coneEval_translate red.smooth X hX_sum_rsq b (by rw [localAd_sq, hX_sum_rsq, map_zero]) rfl]
    apply AlgHom.ext; intro z
    exact AlgebraAction.orbitAt_eval _ _ b z
  -- Helper: `G.Cone` and `G.Involutions` are integral domains (via `BorelDetects` into `Hull.Coord F.plus`).
  have isDomain_of_borelDetects :
      ∀ {B : Type} [CommRing B] [Algebra K B] {X_B : G.AlgebraAction B} {y : B →ₐ[K] K},
        X_B.BorelDetects y F → IsDomain B := by
    intro B _ _ X_B y hdet
    let := Hull.domain F.plus F.positive.1.2.1
    have hinj : Function.Injective ((Hull.π F.plus).comp (X_B.orbitAt y)) := by
      rw [injective_iff_map_eq_zero]
      intro b hb
      apply hdet b
      intro g hg
      exact (Ideal.Quotient.eq_zero_iff_mem.mp hb) g hg
    exact Function.Injective.isDomain ((Hull.π F.plus).comp (X_B.orbitAt y)).toRingHom hinj
  let : IsDomain G.Cone := isDomain_of_borelDetects o.lie.detects
  let : IsDomain G.Involutions := isDomain_of_borelDetects o.group.detects
  rcases h1 with ⟨s₀, hs₀_ne, f, hf_inj, hf_eq⟩ | ⟨s₀, hs₀_ne, f, hf_inj, hf_eq⟩
  · -- Direction 1: `N ⇢ I` (`f : G.Involutions →ₐ[K] Localization.Away s₀`, `s₀ : G.Cone`).
    obtain ⟨t_I, ht_I_ne, ht_I_open⟩ := borel_orbit_open_of_detects o.group.detects
    have hft_ne : f t_I ≠ 0 := fun h => ht_I_ne (hf_inj (h.trans (map_zero f).symm))
    obtain ⟨⟨a₁, ⟨_, ⟨k, rfl⟩⟩⟩, hfrac⟩ := IsLocalization.surj (Submonoid.powers s₀) (f t_I)
    have ha₁_ne : a₁ ≠ 0 := by
      intro ha₁0
      rw [ha₁0, map_zero] at hfrac
      have hu : IsUnit (algebraMap G.Cone (Localization.Away s₀) (s₀ ^ k)) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit s₀).pow k
      exact hft_ne (hu.mul_left_eq_zero.mp hfrac)
    have hprod_ne : s₀ * a₁ ≠ 0 := mul_ne_zero hs₀_ne ha₁_ne
    have hnot_zero : ¬ ∀ b ∈ F.plus, b.eval ((G.coneAction red.smooth).orbitAt
        (coneEval X hX_sum_rsq) (s₀ * a₁)) = 0 :=
      fun hall => hprod_ne (o.lie.detects (s₀ * a₁) hall)
    push Not at hnot_zero
    obtain ⟨b₁, hb₁_mem, hb₁_ne⟩ := hnot_zero
    let hX₁ : G.rsq (localAd b₁ X) = 0 := by rw [localAd_sq, hX_sum_rsq, map_zero]
    let p₀ : G.Cone →ₐ[K] K := coneEval (localAd b₁ X) hX₁
    have hp₀_eq : b₁.eval.comp ((G.coneAction red.smooth).orbitAt (coneEval X hX_sum_rsq)) = p₀ :=
      hcone_orbit_pt b₁
    have hp₀_prod : p₀ (s₀ * a₁) ≠ 0 := by
      rwa [← hp₀_eq, AlgHom.comp_apply]
    rw [map_mul] at hp₀_prod
    have hp₀_s₀ : p₀ s₀ ≠ 0 := left_ne_zero_of_mul hp₀_prod
    have hp₀_a₁ : p₀ a₁ ≠ 0 := right_ne_zero_of_mul hp₀_prod
    let hp₀_u : IsUnit (p₀ s₀) := isUnit_iff_ne_zero.mpr hp₀_s₀
    let q₀ : G.Involutions →ₐ[K] K := (awayLiftAlgHom p₀ hp₀_u).comp f
    have hq₀_tI : q₀ t_I ≠ 0 := by
      have hmul_eval := congrArg (awayLiftAlgHom p₀ hp₀_u) hfrac
      rw [map_mul, awayLiftAlgHom_algebraMap, awayLiftAlgHom_algebraMap] at hmul_eval
      change q₀ t_I * p₀ (s₀ ^ k) = p₀ a₁ at hmul_eval
      intro h0
      rw [h0, zero_mul] at hmul_eval
      exact hp₀_a₁ hmul_eval.symm
    obtain ⟨b₂, hb₂_mem, hq₀_orb⟩ := ht_I_open q₀ hq₀_tI
    let hn₂ : (b₂ * rc.n * b₂⁻¹) ^ 2 = 1 := by
      rw [sq]; calc b₂ * rc.n * b₂⁻¹ * (b₂ * rc.n * b₂⁻¹) = b₂ * (rc.n * rc.n) * b₂⁻¹ := by group
        _ = 1 := by rw [← sq, hn_rc, mul_one, mul_inv_cancel]
    have hq₀_eq : q₀ = involutionEval (b₂ * rc.n * b₂⁻¹) hn₂ :=
      hq₀_orb.trans (hinv_orbit_pt b₂)
    apply finish_of_ker_disjoint
    intro v had hvU
    let w := localAd b₁ v
    have hwad : G.model.ad (localAd b₁ X) w = 0 := by
      rw [AffineGroup.localAd_ad, had, map_zero]
    have hw_cone : dualPoint G w ∈
        ((G.coneAction red.smooth).schemeStabilizer p₀).points (Trunc K 2) :=
      (cone_stabilizer_test red.smooth (localAd b₁ X) hX₁ (dualPoint G w)).mpr
        ((dualPoint_cone_stab_iff (localAd b₁ X) w).mpr hwad)
    have hw_inv : dualPoint G w ∈
        ((G.involutionAction red.smooth).schemeStabilizer q₀).points (Trunc K 2) :=
      rationalMap_stab_inclusion hf_eq p₀ hp₀_s₀ w hw_cone
    rw [hq₀_eq] at hw_inv
    have hw_fix : localAd (b₂ * rc.n * b₂⁻¹) w = w :=
      (dualPoint_involution_stab_iff hn₂ w).mp
        ((involution_stabilizer_test (b₂ * rc.n * b₂⁻¹) hn₂ red.smooth (dualPoint G w)).mp hw_inv)
    let g := b₂⁻¹ * b₁
    have hg_mem : g ∈ F.plus := F.plus.mul_mem (F.plus.inv_mem hb₂_mem) hb₁_mem
    have hgv_fix : localAd p.n (localAd g v) = localAd g v := by
      have h1 := congrArg (localAd b₂⁻¹) hw_fix
      dsimp only [w, g] at h1 ⊢
      rw [← localAd_mul, ← localAd_mul, ← localAd_mul, hpn_eq] at h1
      rw [← localAd_mul]
      have hassoc : b₂⁻¹ * (b₂ * p.n * b₂⁻¹) * b₁ = p.n * (b₂⁻¹ * b₁) := by group
      rwa [hassoc] at h1
    have hgv_U : localAd g v ∈ Highest.unipotentLie F d :=
      unipotentLie_localAd_mem_of_borel red d hg_mem hvU
    have hgv_zero : localAd g v = 0 :=
      unipotentLie_inter_ker_involution_eq_bot red hs himp ho hgv_U hgv_fix
    have hv_back := congrArg (localAd g⁻¹) hgv_zero
    rw [← localAd_mul, inv_mul_cancel, localAd_one, map_zero] at hv_back
    exact hv_back
  · -- Direction 2: `I ⇢ N` (`f : G.Cone →ₐ[K] Localization.Away s₀`, `s₀ : G.Involutions`).
    obtain ⟨t_N, ht_N_ne, ht_N_open⟩ := borel_orbit_open_of_detects o.lie.detects
    have hft_ne : f t_N ≠ 0 := fun h => ht_N_ne (hf_inj (h.trans (map_zero f).symm))
    obtain ⟨⟨a₁, ⟨_, ⟨k, rfl⟩⟩⟩, hfrac⟩ := IsLocalization.surj (Submonoid.powers s₀) (f t_N)
    have ha₁_ne : a₁ ≠ 0 := by
      intro ha₁0
      rw [ha₁0, map_zero] at hfrac
      have hu : IsUnit (algebraMap G.Involutions (Localization.Away s₀) (s₀ ^ k)) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit s₀).pow k
      exact hft_ne (hu.mul_left_eq_zero.mp hfrac)
    have hprod_ne : s₀ * a₁ ≠ 0 := mul_ne_zero hs₀_ne ha₁_ne
    have hnot_zero : ¬ ∀ b ∈ F.plus, b.eval ((G.involutionAction red.smooth).orbitAt
        (involutionEval rc.n hn_rc) (s₀ * a₁)) = 0 :=
      fun hall => hprod_ne (o.group.detects (s₀ * a₁) hall)
    push Not at hnot_zero
    obtain ⟨b₁, hb₁_mem, hb₁_ne⟩ := hnot_zero
    let hn₁ : (b₁ * rc.n * b₁⁻¹) ^ 2 = 1 := by
      rw [sq]; calc b₁ * rc.n * b₁⁻¹ * (b₁ * rc.n * b₁⁻¹) = b₁ * (rc.n * rc.n) * b₁⁻¹ := by group
        _ = 1 := by rw [← sq, hn_rc, mul_one, mul_inv_cancel]
    let p₀ : G.Involutions →ₐ[K] K := involutionEval (b₁ * rc.n * b₁⁻¹) hn₁
    have hp₀_eq : b₁.eval.comp ((G.involutionAction red.smooth).orbitAt
        (involutionEval rc.n hn_rc)) = p₀ := hinv_orbit_pt b₁
    have hp₀_prod : p₀ (s₀ * a₁) ≠ 0 := by
      rwa [← hp₀_eq, AlgHom.comp_apply]
    rw [map_mul] at hp₀_prod
    have hp₀_s₀ : p₀ s₀ ≠ 0 := left_ne_zero_of_mul hp₀_prod
    have hp₀_a₁ : p₀ a₁ ≠ 0 := right_ne_zero_of_mul hp₀_prod
    let hp₀_u : IsUnit (p₀ s₀) := isUnit_iff_ne_zero.mpr hp₀_s₀
    let q₀ : G.Cone →ₐ[K] K := (awayLiftAlgHom p₀ hp₀_u).comp f
    have hq₀_tN : q₀ t_N ≠ 0 := by
      have hmul_eval := congrArg (awayLiftAlgHom p₀ hp₀_u) hfrac
      rw [map_mul, awayLiftAlgHom_algebraMap, awayLiftAlgHom_algebraMap] at hmul_eval
      change q₀ t_N * p₀ (s₀ ^ k) = p₀ a₁ at hmul_eval
      intro h0
      rw [h0, zero_mul] at hmul_eval
      exact hp₀_a₁ hmul_eval.symm
    obtain ⟨b₂, hb₂_mem, hq₀_orb⟩ := ht_N_open q₀ hq₀_tN
    let hX₂ : G.rsq (localAd b₂ X) = 0 := by rw [localAd_sq, hX_sum_rsq, map_zero]
    have hq₀_eq : q₀ = coneEval (localAd b₂ X) hX₂ :=
      hq₀_orb.trans (hcone_orbit_pt b₂)
    -- Transport stabilizer: `Ad(b₂⁻¹ * b₁) (ker (id + Ad rc.n)) ≤ ker (ad X)`.
    let g := b₂⁻¹ * b₁
    have hg_mem : g ∈ F.plus := F.plus.mul_mem (F.plus.inv_mem hb₂_mem) hb₁_mem
    let K_inv : Submodule K G.lie := LinearMap.ker (LinearMap.id + localAd rc.n)
    let K_cone : Submodule K G.lie := LinearMap.ker (G.model.ad X)
    have hsub : Submodule.map (localAd g) K_inv ≤ K_cone := by
      rintro _ ⟨u, hu, rfl⟩
      dsimp only [K_inv] at hu
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hu
      have hu_fix : localAd rc.n u = u := by
        have h2 : u + u = 0 := by
          rw [← one_smul K u, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
        exact add_left_cancel (hu.trans h2.symm)
      let w := localAd b₁ u
      have hw_fix : localAd (b₁ * rc.n * b₁⁻¹) w = w := by
        dsimp only [w]
        rw [← localAd_mul]
        have hmul : b₁ * rc.n * b₁⁻¹ * b₁ = b₁ * rc.n := by group
        rw [hmul, localAd_mul, hu_fix]
      have hw_inv : dualPoint G w ∈
          ((G.involutionAction red.smooth).schemeStabilizer p₀).points (Trunc K 2) :=
        (involution_stabilizer_test (b₁ * rc.n * b₁⁻¹) hn₁ red.smooth (dualPoint G w)).mpr
          ((dualPoint_involution_stab_iff hn₁ w).mpr hw_fix)
      have hw_cone : dualPoint G w ∈
          ((G.coneAction red.smooth).schemeStabilizer q₀).points (Trunc K 2) :=
        rationalMap_stab_inclusion hf_eq p₀ hp₀_s₀ w hw_inv
      rw [hq₀_eq] at hw_cone
      have hwad : G.model.ad (localAd b₂ X) w = 0 :=
        (dualPoint_cone_stab_iff (localAd b₂ X) w).mp
          ((cone_stabilizer_test red.smooth (localAd b₂ X) hX₂ (dualPoint G w)).mp hw_cone)
      have hw_eq : w = localAd b₂ (localAd g u) := by
        dsimp only [w, g]
        rw [← localAd_mul]
        congr 1; group
      rw [hw_eq, AffineGroup.localAd_ad] at hwad
      have hback := congrArg (localAd b₂⁻¹) hwad
      rw [← localAd_mul, inv_mul_cancel, localAd_one, map_zero] at hback
      exact hback
    -- Both kernels have equal `Module.finrank K` via `r_ranks`, so `hsub` is an EQUALITY!
    let := G.finite_lie
    have hfin_inv : Module.finrank K (LinearMap.range
        ((G.involutionAction red.smooth).orbitDifferential (involutionEval rc.n hn_rc))) +
        Module.finrank K K_inv = Module.finrank K G.lie := by
      have h := LinearMap.finrank_range_add_finrank_ker
        ((G.involutionAction red.smooth).orbitDifferential (involutionEval rc.n hn_rc))
      rwa [involutionDifferential_ker red.smooth rc.n hn_rc] at h
    have hfin_cone : Module.finrank K (LinearMap.range
        ((G.coneAction red.smooth).orbitDifferential (coneEval X hX_sum_rsq))) +
        Module.finrank K K_cone = Module.finrank K G.lie := by
      have h := LinearMap.finrank_range_add_finrank_ker
        ((G.coneAction red.smooth).orbitDifferential (coneEval X hX_sum_rsq))
      rwa [coneDifferential_ker red.smooth X hX_sum_rsq] at h
    have hfin_eq : Module.finrank K K_inv = Module.finrank K K_cone := by
      rw [r_ranks.group.rank] at hfin_inv
      rw [r_ranks.lie.rank] at hfin_cone
      omega
    have hfin_map : Module.finrank K (Submodule.map (localAd g) K_inv) = Module.finrank K K_cone := by
      rw [← hfin_eq]
      exact (LinearEquiv.finrank_map_eq (localAdEquiv g) K_inv)
    have hker_eq : Submodule.map (localAd g) K_inv = K_cone :=
      Submodule.eq_of_le_of_finrank_eq hsub hfin_map
    apply finish_of_ker_disjoint
    intro v had hvU
    have hv_mem : v ∈ Submodule.map (localAd g) K_inv := by rw [hker_eq]; exact had
    obtain ⟨u, hu_ker, hgu⟩ := hv_mem
    dsimp only [K_inv] at hu_ker
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hu_ker
    have hu_fix : localAd p.n u = u := by
      rw [← hpn_eq]
      have h2 : u + u = 0 := by
        rw [← one_smul K u, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
      exact add_left_cancel (hu_ker.trans h2.symm)
    have hu_eq : u = localAd g⁻¹ v := by
      rw [← hgu, ← localAd_mul, inv_mul_cancel, localAd_one]
    have hu_U : u ∈ Highest.unipotentLie F d := by
      rw [hu_eq]
      exact unipotentLie_localAd_mem_of_borel red d (F.plus.inv_mem hg_mem) hvU
    have hu0 : u = 0 := unipotentLie_inter_ker_involution_eq_bot red hs himp ho hu_U hu_fix
    rw [← hgu, hu0, map_zero]

end DischargeCondition1

/-! ## Section 3: Concrete Condition (5) & Unconditional Discharge of `(5) ⇒ CascadeCorootsMod2Indep` -/

section DischargeCondition5

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- **Concrete Condition (5) of `thm:exponential`** (`cohomology.tex` L335–336):
`k[N]` or its normalization `k[N]^ν` (more generally, some integral birational `G`-equivariant
domain extension `k[N] ↪ R`) admits a genuine `d.GoodFiltration` for every flag `(F, d)`.
Zero opaque `Prop` parameters! -/
def ConeOrNormHasGoodFiltration (red : G.Reductive) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra K R)
    (X_R : G.AlgebraAction R) (ι : G.Cone →ₐ[K] R),
    Function.Injective ι ∧
    (G.coneAction red.smooth).Equivariant X_R ι ∧
    (∀ r : R, ∃ a b : G.Cone, b ≠ 0 ∧ r * ι b = ι a) ∧
    (∀ r : R, letI := ι.toAlgebra; IsIntegral G.Cone r) ∧
    (∀ (F : G.Flag) (d : F.Data), Nonempty (d.GoodFiltration X_R))

/-! #### 3.1 Lattice index decomposition: `2 ^ a_add * [d.Γ : ℤ K] = 2 ^ d.f` -/

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem cascade_lattice_index_decomposition {F : G.Flag} {d : F.Data}
    (hex : d.Expansion) (hw : d.InvolutiveLongest) :
    let K_span : Submodule ℤ F.P := Submodule.span ℤ (d.cascade : Set F.P)
    let K_in_Γ : Submodule ℤ d.Γ := K_span.comap d.Γ.subtype
    let a_add : ℕ := Module.finrank (ZMod 2) (LinearMap.ker (d.orbitPsi (ZMod 2)))
    2 ^ a_add * Nat.card (d.Γ ⧸ K_in_Γ) = 2 ^ d.f ∧
    Finite (d.Γ ⧸ K_in_Γ) ∧
    0 < Nat.card (d.Γ ⧸ K_in_Γ) ∧
    (a_add = 0 ↔ LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val))) := by
  classical
  intro K_span K_in_Γ a_add
  -- Every cascade root lies in `d.Γ`.
  have hmem_Γ : ∀ β : d.cascade, β.val ∈ d.Γ := fun β => by
    rw [d.mem_Γ]
    have h1 := hex β.val
    rw [Finset.sum_eq_single_of_mem β.val β.property] at h1
    · rw [(d.reflection β.val (d.recursion.subset β.property)).1, two_smul] at h1
      have hneg : -d.w₀ β.val = β.val := by
        have := congrArg (fun x => x - β.val) h1
        rw [sub_sub_cancel_left, add_sub_cancel_right] at this
        exact this
      exact hneg.symm
    · intro γ hγ hγβ
      rw [hex.orthogonal hw β.property hγ (Ne.symm hγβ), zero_smul]
  -- `d.orbitImage ≤ K_in_Γ` since `a - d.w₀ a = ∑ γ ∈ d.cascade, ⟨a, γ^∨⟩ • γ`.
  have horb_le : d.orbitImage ≤ K_in_Γ := by
    intro x hx
    obtain ⟨a, ha⟩ := (d.mem_orbitImage x).mp hx
    change x.val ∈ K_span
    rw [← ha, hex a]
    exact Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (Submodule.subset_span hγ)
  -- Integral basis isomorphism `eK : (↥d.cascade → ℤ) ≃ₗ[ℤ] K_in_Γ`.
  let toK : (↥d.cascade → ℤ) →ₗ[ℤ] K_in_Γ :=
    { toFun := fun c => ⟨⟨∑ γ : d.cascade, c γ • γ.val,
        Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ (hmem_Γ γ)⟩,
        Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span γ.property)⟩
      map_add' := fun c₁ c₂ => Subtype.ext (Subtype.ext (by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl))
      map_smul' := fun r c => Subtype.ext (Subtype.ext (by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
        exact (Finset.smul_sum).symm)) }
  have htoK_inj : Function.Injective toK := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hval : (∑ γ : d.cascade, c γ • γ.val) = 0 := congrArg (fun z => z.val.val) hc
    funext β
    have hp := congrArg (fun x : F.P => Lattice.pair x (d.coroot β.val)) hval
    rw [sum_pair, zero_pair, Finset.sum_eq_single_of_mem β (Finset.mem_univ _)] at hp
    · rw [smul_pair, (d.reflection β.val (d.recursion.subset β.property)).1] at hp
      change c β = 0
      omega
    · intro γ _ hγβ
      rw [smul_pair, hex.orthogonal hw γ.property β.property (fun h => hγβ (Subtype.ext h)), mul_zero]
  have htoK_surj : Function.Surjective toK := by
    rintro ⟨⟨x, hxΓ⟩, hxK⟩
    change x ∈ Submodule.span ℤ (d.cascade : Set F.P) at hxK
    rw [Submodule.mem_span_finset] at hxK
    obtain ⟨f, _, hfsum⟩ := hxK
    refine ⟨fun γ => f γ.val, Subtype.ext (Subtype.ext ?_)⟩
    change (∑ γ : d.cascade, f γ.val • γ.val) = x
    rw [← hfsum]
    exact Finset.sum_coe_sort d.cascade (fun a => f a • a)
  let eK : (↥d.cascade → ℤ) ≃ₗ[ℤ] K_in_Γ := LinearEquiv.ofBijective toK ⟨htoK_inj, htoK_surj⟩
  -- Mod-2 reduction `redK : K_in_Γ →ₗ[ℤ] (↥d.cascade → ZMod 2)` via `eK.symm`.
  let redK : K_in_Γ →ₗ[ℤ] (↥d.cascade → ZMod 2) :=
    (OrbitLattice.reduceLinear ↥d.cascade).comp eK.symm.toLinearMap
  have hredK_surj : Function.Surjective redK :=
    OrbitLattice.reduce_surjective.comp eK.symm.surjective
  -- Transpose of `d.orbitPsi (ZMod 2)`: `ψT : (Fin F.rank → ZMod 2) →ₗ[ZMod 2] (↥d.cascade → ZMod 2)`.
  let M : Matrix (Fin F.rank) ↥d.cascade (ZMod 2) := d.orbitCorootZ.map (Int.castRingHom (ZMod 2))
  let ψT : (Fin F.rank → ZMod 2) →ₗ[ZMod 2] (↥d.cascade → ZMod 2) := M.transpose.mulVecLin
  -- Map `q : K_in_Γ →ₗ[ℤ] ((↥d.cascade → ZMod 2) ⧸ LinearMap.range ψT)`.
  let Rψ : Submodule ℤ (↥d.cascade → ZMod 2) := (LinearMap.range ψT).restrictScalars ℤ
  let qmap : K_in_Γ →ₗ[ℤ] ((↥d.cascade → ZMod 2) ⧸ Rψ) := Rψ.mkQ.comp redK
  have hqmap_surj : Function.Surjective qmap := Rψ.mkQ_surjective.comp hredK_surj
  have hqmap_ker : LinearMap.ker qmap = d.orbitImage.comap K_in_Γ.subtype := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, d.mem_orbitImage]
    obtain ⟨c, rfl⟩ := eK.surjective z
    have hrc : redK (eK c) = OrbitLattice.reduce c := by
      simp [redK, OrbitLattice.reduceLinear_apply]
    rw [hrc]
    change OrbitLattice.reduce c ∈ LinearMap.range ψT ↔ ∃ a : F.P, a - d.w₀ a = (eK c).val.val
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨a, rfl⟩ := OrbitLattice.reduce_surjective v
      -- For each `γ`, `⟨a, γ^∨⟩ ≡ c γ (mod 2)`, so `c γ - ⟨a, γ^∨⟩ = 2 * k γ`.
      have hmod : ∀ γ : d.cascade, ((c γ - Lattice.pair a (d.coroot γ.val) : ℤ) : ZMod 2) = 0 := by
        intro γ
        have hγ := congrFun hv γ
        have hψ : ψT (OrbitLattice.reduce a) γ = ((Lattice.pair a (d.coroot γ.val) : ℤ) : ZMod 2) := by
          change (∑ i : Fin F.rank, (d.coroot γ.val i : ZMod 2) * (a i : ZMod 2)) = _
          unfold Lattice.pair
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul, mul_comm]
        rw [hψ] at hγ
        rw [Int.cast_sub, sub_eq_zero]
        exact hγ.symm
      have heven : ∀ γ : d.cascade, ∃ k : ℤ, c γ - Lattice.pair a (d.coroot γ.val) = 2 * k := by
        intro γ
        have hdvd : (2 : ℤ) ∣ c γ - Lattice.pair a (d.coroot γ.val) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hmod γ)
        exact hdvd
      choose k hk using heven
      refine ⟨a + ∑ γ : d.cascade, k γ • γ.val, ?_⟩
      rw [hex (a + ∑ γ : d.cascade, k γ • γ.val)]
      change (∑ β ∈ d.cascade, Lattice.pair (a + ∑ γ : d.cascade, k γ • γ.val) (d.coroot β) • β) =
        ∑ β : d.cascade, c β • β.val
      rw [← Finset.sum_coe_sort d.cascade]
      refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      rw [add_pair, sum_pair, Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
      · rw [smul_pair, (d.reflection β.val (d.recursion.subset β.property)).1]
        linarith [hk β]
      · intro γ _ hγβ
        rw [smul_pair, hex.orthogonal hw γ.property β.property (fun h => hγβ (Subtype.ext h)), mul_zero]
    · rintro ⟨a, ha⟩
      refine ⟨OrbitLattice.reduce a, ?_⟩
      have hex_eq : eK (fun γ => Lattice.pair a (d.coroot γ.val)) = eK c := by
        apply Subtype.ext; apply Subtype.ext
        change (∑ γ : d.cascade, Lattice.pair a (d.coroot γ.val) • γ.val) = (eK c).val.val
        rw [← ha, hex a]
        exact Finset.sum_coe_sort d.cascade (fun b => Lattice.pair a (d.coroot b) • b)
      have hc_eq : c = fun γ => Lattice.pair a (d.coroot γ.val) := (eK.injective hex_eq).symm
      funext γ
      rw [hc_eq]
      change (∑ i : Fin F.rank, (d.coroot γ.val i : ZMod 2) * (a i : ZMod 2)) =
        ((Lattice.pair a (d.coroot γ.val) : ℤ) : ZMod 2)
      unfold Lattice.pair
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul, mul_comm]
  have heq_quot : (K_in_Γ ⧸ d.orbitImage.comap K_in_Γ.subtype) ≃ₗ[ℤ]
      ((↥d.cascade → ZMod 2) ⧸ Rψ) :=
    (Submodule.quotEquivOfEq _ _ hqmap_ker.symm).trans (qmap.quotKerEquivOfSurjective hqmap_surj)
  have hcard_quot : Nat.card (K_in_Γ ⧸ d.orbitImage.comap K_in_Γ.subtype) = 2 ^ a_add := by
    rw [Nat.card_congr heq_quot.toEquiv]
    change Nat.card ((↥d.cascade → ZMod 2) ⧸ LinearMap.range ψT) = 2 ^ a_add
    let := Fintype.ofFinite ((↥d.cascade → ZMod 2) ⧸ LinearMap.range ψT)
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    congr 1
    have hq_rk := Submodule.finrank_quotient_add_finrank (LinearMap.range ψT)
    have hrk_eq : Module.finrank (ZMod 2) (LinearMap.range ψT) =
        Module.finrank (ZMod 2) (LinearMap.range (d.orbitPsi (ZMod 2))) := by
      change M.transpose.rank = M.rank
      exact Matrix.rank_transpose M
    have hrn := LinearMap.finrank_range_add_finrank_ker (d.orbitPsi (ZMod 2))
    rw [hrk_eq] at hq_rk
    dsimp only [a_add]
    omega
  have hmul : 2 ^ a_add * Nat.card (d.Γ ⧸ K_in_Γ) = 2 ^ d.f := by
    rw [← hcard_quot, OrbitLattice.index_mul d.Γ d.orbitImage K_in_Γ horb_le, hw.orbit_index]
  have hpos : 0 < Nat.card (d.Γ ⧸ K_in_Γ) := by
    by_contra h0
    have hz : Nat.card (d.Γ ⧸ K_in_Γ) = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hmul
    exact (by positivity : (0 : ℕ) < 2 ^ d.f).ne hmul
  have hfin : Finite (d.Γ ⧸ K_in_Γ) := Nat.finite_of_card_ne_zero hpos.ne'
  refine ⟨hmul, hfin, hpos, ?_⟩
  rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot, Fintype.linearIndependent_iff]
  constructor
  · intro hinj c hdep β
    have h0 : d.orbitPsi (ZMod 2) c = 0 := by
      rw [d.orbitPsi_sum]
      exact hdep
    exact congrFun (hinj (h0.trans (map_zero _).symm)) β
  · intro hind
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext β
    rw [d.orbitPsi_sum] at hc
    exact hind c hc β

/-! #### 3.2 Polynomial growth of `hex.size m` from `d.cartan_inputs red` -/

private theorem cartan_height_poly_growth (red : G.Reductive) {F : G.Flag} (d : F.Data)
    (hex : d.Expansion) (fin : d.FiniteSections) :
    ∃ C k : ℕ, ∀ m : ℕ, hex.size m ≤ C * (m + 1) ^ k := by
  classical
  obtain ⟨hft, _, _, hfin0, _⟩ := d.cartan_inputs red
  -- Height truncation submodule `CartanUpto m ≤ d.Cartan`.
  let Upto (m : ℕ) : Submodule K d.Cartan :=
    { carrier := {x | ∀ i : d.Λ, (m : ℤ) < d.height i.val → x.val.coeff i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {x y} hx hy i hi => by
        change (x.val + y.val).coeff i = 0
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx i hi, hy i hi, add_zero]
      smul_mem' := fun c {x} hx i hi => by
        change (c • x.val).coeff i = 0
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx i hi, smul_zero] }
  -- `Upto m ≃ₗ[K] (∀ i : hex.upto m, d.nabla i.val.val)`.
  let toPi (m : ℕ) : Upto m →ₗ[K] (∀ i : hex.upto m, d.nabla i.val.val) :=
    { toFun := fun x i => ⟨x.val.val.coeff i.val, x.val.property i.val⟩
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }
  have htoPi_bij (m : ℕ) : Function.Bijective (toPi m) := by
    constructor
    · intro x y hxy
      apply Subtype.ext; apply Subtype.ext
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
      by_cases hi : d.height i.val ≤ m
      · have him : i ∈ hex.upto m := hex.mem_upto.mpr hi
        exact congrArg Subtype.val (congrFun hxy ⟨i, him⟩)
      · push Not at hi
        exact (x.property i hi).trans (y.property i hi).symm
    · intro f
      let z : d.Cartan := ∑ i : hex.upto m, d.cartanFamily.incl i.val (f i)
      have hsum_coeff : ∀ {α : Type} (s : Finset α) (g : α → d.Cartan) (j : d.Λ),
          (∑ i ∈ s, g i).val.coeff j = ∑ i ∈ s, (g i).val.coeff j := by
        intro α s g j
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change ((g a).val + (∑ i ∈ s, g i).val).coeff j = _
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
      have hz_coeff : ∀ j : d.Λ, z.val.coeff j =
          if h : j ∈ hex.upto m then (f ⟨j, h⟩).val else 0 := by
        intro j
        rw [hsum_coeff]
        split_ifs with hj
        · rw [Finset.sum_eq_single_of_mem ⟨j, hj⟩ (Finset.mem_univ _)]
          · exact Finsupp.single_eq_same
          · intro i _ hij
            exact Finsupp.single_eq_of_ne (fun h => hij (Subtype.ext h.symm))
        · refine Finset.sum_eq_zero fun i _ => ?_
          exact Finsupp.single_eq_of_ne (fun h => hj (h ▸ i.property))
      refine ⟨⟨z, fun j hj => by
        rw [hz_coeff j]
        split_ifs with hm
        · exact absurd (hex.mem_upto.mp hm) hj.not_ge
        · rfl⟩, ?_⟩
      funext i
      apply Subtype.ext
      rw [show (toPi m ⟨z, _⟩ i).val = z.val.coeff i.val from rfl, hz_coeff i.val]
      split_ifs with hi
      · rfl
      · exact absurd i.property hi
  have hfin_upto (m : ℕ) : Module.finrank K (Upto m) = hex.size m := by
    let : ∀ i : hex.upto m, Module.Finite K (d.nabla i.val.val) := fun i => fin i.val
    rw [(LinearEquiv.ofBijective (toPi m) (htoPi_bij m)).finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_attach (hex.upto m) (fun i : d.Λ => Module.finrank K (d.nabla i.val))
  -- Projection `projUpto m : d.Cartan →ₗ[K] Upto m` keeping only weights of height `≤ m`.
  let extractPi (m : ℕ) : d.Cartan →ₗ[K] (∀ i : hex.upto m, d.nabla i.val.val) :=
    { toFun := fun x i => ⟨x.val.coeff i.val, x.property i.val⟩
      map_add' := fun x y => by funext i; rfl
      map_smul' := fun c x => by funext i; rfl }
  let projUpto (m : ℕ) : d.Cartan →ₗ[K] Upto m :=
    (LinearEquiv.ofBijective (toPi m) (htoPi_bij m)).symm.toLinearMap.comp (extractPi m)
  have hproj_self (m : ℕ) (x : Upto m) : projUpto m x.val = x :=
    (LinearEquiv.ofBijective (toPi m) (htoPi_bij m)).symm_apply_apply x
  have hproj_high (m : ℕ) {q : ℤ} (hq : (m : ℤ) < q) {x : d.Cartan}
      (hx : x ∈ d.cartanPiece d.height q) : projUpto m x = 0 := by
    apply (LinearEquiv.ofBijective (toPi m) (htoPi_bij m)).injective
    dsimp only [projUpto]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, map_zero]
    funext i
    apply Subtype.ext
    have hi : d.height i.val ≤ m := hex.mem_upto.mp i.property
    exact hx i.val (by omega)
  -- Multiplication respects `d.cartanPiece d.height`.
  have hpiece_mul : ∀ {p q : ℤ} {x y : d.Cartan},
      x ∈ d.cartanPiece d.height p → y ∈ d.cartanPiece d.height q →
      x * y ∈ d.cartanPiece d.height (p + q) := by
    intro p q x y hx hy k hk
    change (x.val * y.val).coeff k = 0
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun m₁ _ => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun m₂ _ => ?_
    split_ifs with hsum
    · by_cases ha : d.height m₁.val = p
      · have hb : d.height m₂.val ≠ q := by
          intro hbq; apply hk
          rw [← hsum, AddSubmonoid.coe_add, d.height_add, ha, hbq]
        rw [hy m₂ hb, mul_zero]
      · rw [hx m₁ ha, zero_mul]
    · rfl
  have hpiece_one : (1 : d.Cartan) ∈ d.cartanPiece d.height 0 := by
    intro i hi
    have hi0 : i ≠ 0 := fun h => hi (by rw [h, ZeroMemClass.coe_zero, d.height_zero])
    exact Finsupp.single_eq_of_ne hi0
  -- Decompose generators of `d.Cartan` into height-0 and height-`≥ 1` homogeneous components.
  obtain ⟨S, hS_top⟩ := hft.out
  let allComps : Finset (d.Λ × d.Cartan) :=
    S.biUnion fun s => s.val.coeff.support.image fun i =>
      (i, d.cartanFamily.incl i ⟨s.val.coeff i, s.property i⟩)
  let posComps : Finset (d.Λ × d.Cartan) := allComps.filter fun p => 0 < d.height p.1.val
  let posList := posComps.toList
  let s := posList.length
  let g : Fin s → d.Cartan := fun r => (posList.get r).2
  let h : Fin s → ℤ := fun r => d.height (posList.get r).1.val
  have hg_piece : ∀ r : Fin s, g r ∈ d.cartanPiece d.height (h r) := by
    intro r i hi
    have hmem : posList.get r ∈ allComps :=
      (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem posList r))).1
    obtain ⟨sc, _, h1⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
    have h1' : (posList.get r).1 = j := (congrArg Prod.fst hj).symm
    have h2' : g r = d.cartanFamily.incl j ⟨sc.val.coeff j, sc.property j⟩ :=
      (congrArg Prod.snd hj).symm
    change (g r).val.coeff i = 0
    rw [h2']
    have hij : i ≠ j := fun heq => hi (by dsimp only [h]; rw [heq, h1'])
    exact Finsupp.single_eq_of_ne hij
  have hh_pos : ∀ r : Fin s, 1 ≤ h r := by
    intro r
    have hgt : 0 < d.height (posList.get r).1.val :=
      (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem posList r))).2
    dsimp only [h]
    omega
  -- Basis of `d.cartanPiece d.height 0` (which is isomorphic to `d.nabla 0`, finite-dimensional!).
  have hpiece0_equiv : d.cartanPiece d.height 0 ≃ₗ[K] d.nabla 0 :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨x.val.val.coeff 0, x.val.property 0⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ⟨fun x y hxy => by
        apply Subtype.ext; apply Subtype.ext
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
        by_cases hi : i = 0
        · subst hi; exact congrArg Subtype.val hxy
        · have hne : d.height i.val ≠ 0 := fun h0 => hi (hex.height_eq_zero.mp h0)
          exact (x.property i hne).trans (y.property i hne).symm,
       fun f => ⟨⟨d.cartanFamily.incl 0 f, fun i hi =>
         Finsupp.single_eq_of_ne (fun h0 => hi (by rw [h0, ZeroMemClass.coe_zero, d.height_zero]))⟩,
         Subtype.ext Finsupp.single_eq_same⟩⟩
  let t := Module.finrank K (d.nabla 0)
  let B₀ : Module.Basis (Fin t) K (d.cartanPiece d.height 0) :=
    (Module.finBasis K (d.nabla 0)).map hpiece0_equiv.symm
  -- Show monomials `b₀ j * ∏ r, g r ^ (e r)` span ALL of `d.Cartan`.
  let monom (j : Fin t) (e : Fin s → ℕ) : d.Cartan := (B₀ j).val * ∏ r : Fin s, g r ^ e r
  have hmonom_piece (j : Fin t) (e : Fin s → ℕ) :
      monom j e ∈ d.cartanPiece d.height (∑ r : Fin s, (e r : ℤ) * h r) := by
    have hprod : ∀ (T : Finset (Fin s)),
        (∏ r ∈ T, g r ^ e r) ∈ d.cartanPiece d.height (∑ r ∈ T, (e r : ℤ) * h r) := by
      intro T
      induction T using Finset.induction with
      | empty => simpa using hpiece_one
      | insert r T hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr]
        have hpow : ∀ n : ℕ, g r ^ n ∈ d.cartanPiece d.height ((n : ℤ) * h r) := by
          intro n
          induction n with
          | zero => simpa using hpiece_one
          | succ n ihn =>
            rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
            exact hpiece_mul ihn (hg_piece r)
        exact hpiece_mul (hpow (e r)) ih
    have hm := hpiece_mul (B₀ j).property (hprod Finset.univ)
    rwa [zero_add] at hm
  let spanAll : Submodule K d.Cartan :=
    Submodule.span K (Set.range fun p : Fin t × (Fin s → ℕ) => monom p.1 p.2)
  have hbasis_val : ∀ z : d.cartanPiece d.height 0,
      z.val = ∑ j : Fin t, B₀.repr z j • (B₀ j).val := fun z => by
    have h1 := congrArg Subtype.val (B₀.sum_repr z).symm
    rwa [Submodule.coe_sum] at h1
  have hspan_one : (1 : d.Cartan) ∈ spanAll := by
    have h1_eq : (1 : d.Cartan) = ∑ j : Fin t, B₀.repr ⟨1, hpiece_one⟩ j • (B₀ j).val :=
      hbasis_val ⟨1, hpiece_one⟩
    rw [h1_eq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have heq : (B₀ j).val = monom j 0 := by simp [monom]
    rw [heq]
    exact Submodule.subset_span ⟨(j, 0), rfl⟩
  have hspan_mul : ∀ x ∈ spanAll, ∀ y ∈ spanAll, x * y ∈ spanAll := by
    intro x hx
    refine Submodule.span_induction ?_ (fun y _ => by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb y hy => by rw [add_mul]; exact Submodule.add_mem _ (ha y hy) (hb y hy))
      (fun c a _ ha y hy => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (ha y hy)) hx
    rintro _ ⟨⟨j₁, e₁⟩, rfl⟩ y hy
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha) hy
    rintro _ ⟨⟨j₂, e₂⟩, rfl⟩
    have hprod0 : (B₀ j₁).val * (B₀ j₂).val ∈ d.cartanPiece d.height 0 := by
      simpa using hpiece_mul (B₀ j₁).property (B₀ j₂).property
    let z0 : d.cartanPiece d.height 0 := ⟨(B₀ j₁).val * (B₀ j₂).val, hprod0⟩
    have hrep : (B₀ j₁).val * (B₀ j₂).val = ∑ j : Fin t, B₀.repr z0 j • (B₀ j).val :=
      hbasis_val z0
    have hmul_eq : monom j₁ e₁ * monom j₂ e₂ =
        ∑ j : Fin t, B₀.repr z0 j • monom j (e₁ + e₂) := by
      dsimp only [monom]
      calc (B₀ j₁).val * (∏ r, g r ^ e₁ r) * ((B₀ j₂).val * (∏ r, g r ^ e₂ r))
          = ((B₀ j₁).val * (B₀ j₂).val) * ((∏ r, g r ^ e₁ r) * (∏ r, g r ^ e₂ r)) := by ring
        _ = (∑ j : Fin t, B₀.repr z0 j • (B₀ j).val) * (∏ r, g r ^ (e₁ + e₂) r) := by
            rw [hrep, ← Finset.prod_mul_distrib]
            congr 1; exact Finset.prod_congr rfl fun r _ => (pow_add _ _ _).symm
        _ = ∑ j : Fin t, B₀.repr z0 j • ((B₀ j).val * ∏ r, g r ^ (e₁ + e₂) r) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _
    rw [hmul_eq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨(j, e₁ + e₂), rfl⟩
  let A' : Subalgebra K d.Cartan :=
    { carrier := spanAll
      add_mem' := fun hx hy => spanAll.add_mem hx hy
      zero_mem' := spanAll.zero_mem
      one_mem' := hspan_one
      mul_mem' := fun hx hy => hspan_mul _ hx _ hy
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ hspan_one }
  have hS_sub : (S : Set d.Cartan) ⊆ (A' : Set d.Cartan) := by
    have hsum_coeff : ∀ {α : Type} (s : Finset α) (f : α → d.Cartan) (j : d.Λ),
        (∑ i ∈ s, f i).val.coeff j = ∑ i ∈ s, (f i).val.coeff j := by
      intro α s f j
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change ((f a).val + (∑ i ∈ s, f i).val).coeff j = _
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    intro x hxS
    have hx_sum : x = ∑ i ∈ x.val.coeff.support, d.cartanFamily.incl i ⟨x.val.coeff i, x.property i⟩ := by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro j
      rw [hsum_coeff]
      by_cases hj : j ∈ x.val.coeff.support
      · rw [Finset.sum_eq_single_of_mem j hj]
        · exact Finsupp.single_eq_same.symm
        · intro i _ hij; exact Finsupp.single_eq_of_ne hij.symm
      · rw [Finsupp.notMem_support_iff.mp hj]
        symm
        refine Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (fun hij => hj (hij ▸ hi))
    change x ∈ spanAll
    rw [hx_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    let c_i : d.Cartan := d.cartanFamily.incl i ⟨x.val.coeff i, x.property i⟩
    have hnn : 0 ≤ d.height i.val := d.height_nonneg i
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · have hc0 : c_i ∈ d.cartanPiece d.height 0 := fun j hj =>
        Finsupp.single_eq_of_ne (fun hij => hj (by rw [hij, ← h0]))
      have hci_eq : c_i = ∑ j : Fin t, B₀.repr ⟨c_i, hc0⟩ j • (B₀ j).val := hbasis_val ⟨c_i, hc0⟩
      change c_i ∈ spanAll
      rw [hci_eq]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      have heq : (B₀ j).val = monom j 0 := by simp [monom]
      rw [heq]; exact Submodule.subset_span ⟨(j, 0), rfl⟩
    · have hmem_pos : (i, c_i) ∈ posComps := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩, hpos⟩
      obtain ⟨r, hr⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hmem_pos)
      have hci_eq : c_i = g r := by dsimp only [g]; rw [hr]
      have h1_rep : (1 : d.Cartan) = ∑ j : Fin t, B₀.repr ⟨1, hpiece_one⟩ j • (B₀ j).val :=
        hbasis_val ⟨1, hpiece_one⟩
      have hci_mon : c_i = ∑ j : Fin t, B₀.repr ⟨1, hpiece_one⟩ j • monom j (Pi.single r 1) := by
        have hprod1 : (∏ u : Fin s, g u ^ (Pi.single r (1 : ℕ) u)) = g r := by
          rw [Finset.prod_eq_single_of_mem r (Finset.mem_univ _)]
          · simp
          · intro u _ hur; simp [Pi.single_eq_of_ne hur]
        calc c_i = 1 * g r := by rw [one_mul, hci_eq]
          _ = (∑ j : Fin t, B₀.repr ⟨1, hpiece_one⟩ j • (B₀ j).val) * g r := by rw [← h1_rep]
          _ = ∑ j : Fin t, B₀.repr ⟨1, hpiece_one⟩ j • ((B₀ j).val * g r) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _
          _ = ∑ j : Fin t, B₀.repr ⟨1, hpiece_one⟩ j • monom j (Pi.single r 1) := by
              exact Finset.sum_congr rfl fun j _ => by simp only [monom, hprod1]
      change c_i ∈ spanAll
      rw [hci_mon]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨(j, Pi.single r 1), rfl⟩
  have hA'_top : A' = ⊤ := eq_top_iff.mpr (hS_top ▸ Algebra.adjoin_le hS_sub)
  -- Projecting onto `Upto m` kills every monomial with any exponent `> m`!
  refine ⟨t, s, fun m => ?_⟩
  let box : Finset (Fin t × (Fin s → Fin (m + 1))) := Finset.univ
  let img : Finset (Upto m) :=
    box.image fun p => projUpto m (monom p.1 (fun r => (p.2 r).val))
  have hspan_upto : (⊤ : Submodule K (Upto m)) ≤ Submodule.span K (img : Set (Upto m)) := by
    intro x _
    have hx_mem : x.val ∈ spanAll := by
      have : x.val ∈ A' := hA'_top.symm ▸ Algebra.mem_top
      exact this
    have hx_proj : x = projUpto m x.val := (hproj_self m x).symm
    rw [hx_proj]
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hx_mem
    rintro _ ⟨⟨j, e⟩, rfl⟩
    by_cases hle : (∑ r : Fin s, (e r : ℤ) * h r) ≤ m
    · have he_lt : ∀ r : Fin s, e r < m + 1 := fun r => by
        have hterm : (e r : ℤ) * h r ≤ ∑ u : Fin s, (e u : ℤ) * h u :=
          Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [hh_pos u]))
            (Finset.mem_univ r)
        have h1 : (e r : ℤ) ≤ (e r : ℤ) * h r := by nlinarith [hh_pos r]
        omega
      refine Submodule.subset_span ?_
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨(j, fun r => ⟨e r, he_lt r⟩), Finset.mem_univ _, rfl⟩
    · push Not at hle
      rw [hproj_high m hle (hmonom_piece j e)]
      exact Submodule.zero_mem _
  rw [← hfin_upto]
  calc Module.finrank K (Upto m)
      = Module.finrank K (⊤ : Submodule K (Upto m)) := (finrank_top K (Upto m)).symm
    _ ≤ Module.finrank K (Submodule.span K (img : Set (Upto m))) :=
        Submodule.finrank_mono hspan_upto
    _ ≤ (img : Set (Upto m)).toFinset.card := finrank_span_le_card (img : Set (Upto m))
    _ = img.card := by simp
    _ ≤ box.card := Finset.card_image_le
    _ = t * (m + 1) ^ s := by
        simp only [box, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
          Finset.prod_const]

/-! #### 3.3 Monotonicity of `dim ∇(λ)` under shifting by `μ ∈ d.Λ` -/

private theorem nabla_finrank_le_add (red : G.Reductive) {F : G.Flag} (d : F.Data)
    (fin : d.FiniteSections) (lam μ : d.Λ) :
    Module.finrank K (d.nabla lam.val) ≤ Module.finrank K (d.nabla (lam + μ).val) := by
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  let p := hrank.ordinary red hnod
  let : Module.Finite K (d.nabla lam.val) := fin lam
  let : Module.Finite K (d.nabla (lam + μ).val) := fin (lam + μ)
  -- `G.regular` identifies `d.inducedSpace a` with `d.nabla a`.
  let regIso (a : F.P) : d.inducedSpace a ≃ₗ[K] d.nabla a :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨G.regular x.val, (d.mem_inducedSpace.mp x.property)⟩
        map_add' := fun x y => Subtype.ext (map_add G.regular x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul G.regular c x.val) }
      ⟨fun x y hxy => Subtype.ext (p.separates fun g => congrFun (congrArg Subtype.val hxy) g),
       fun f => by
         obtain ⟨a, ha⟩ := f.property.1
         refine ⟨⟨a, d.mem_inducedSpace.mpr (ha.symm ▸ f.property)⟩, Subtype.ext ha⟩⟩
  let mulMap : d.inducedSpace lam.val →ₗ[K] d.inducedSpace (lam + μ).val :=
    { toFun := fun x => ⟨x.val * p.topSection μ,
        inducedSpace_mul (d := d) x.property (p.topSection_mem μ)⟩
      map_add' := fun x y => Subtype.ext (add_mul x.val y.val _)
      map_smul' := fun c x => Subtype.ext (smul_mul_assoc c x.val _) }
  have hmul_inj : Function.Injective mulMap := fun x y hxy =>
    Subtype.ext (mul_right_cancel₀ (p.topSection_ne μ) (congrArg Subtype.val hxy))
  let : Module.Finite K (d.inducedSpace (lam + μ).val) :=
    Module.Finite.of_injective (regIso (lam + μ).val).toLinearMap (regIso _).injective
  rw [← (regIso lam.val).finrank_eq, ← (regIso (lam + μ).val).finrank_eq]
  exact LinearMap.finrank_le_finrank_of_injective hmul_inj

/-! #### 3.4 Height-sorting for arbitrary finite good filtrations -/

/-- Weight-height bound on `d.nabla a`: every nonzero weight `j` of `d.nabla a` has `d.height j ≤ d.height a`. -/
private theorem nabla_weight_height_le (red : G.Reductive) {F : G.Flag} (d : F.Data)
    {a j : F.P} {f : d.nabla a} (hf : f ∈ d.weights.eig (inducedAct d.weights a) j)
    (hne : f ≠ 0) : d.height j ≤ d.height a := by
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  let p := hrank.ordinary red hnod
  obtain ⟨x, hx⟩ := f.property.1
  have hx_ind : x ∈ d.inducedSpace a := d.mem_inducedSpace.mpr (hx.symm ▸ f.property)
  have hx_ne : x ≠ 0 := fun h0 => hne (Subtype.ext (by rw [← hx, h0, map_zero]; rfl))
  have hx_eig : x ∈ d.weights.eig G.regularL j := by
    intro t ht
    apply p.separates
    intro g
    have h1 := congrFun (congrArg Subtype.val ((d.weights.mem_eig _).mp hf t ht)) g
    change f.val (t⁻¹ * g) = d.weights.χ j t * f.val g at h1
    rw [← hx] at h1
    change G.regular (G.regularL t x) g = G.regular (d.weights.χ j t • x) g
    rw [G.regular_left, map_smul, Pi.smul_apply, smul_eq_mul]
    exact h1
  exact inducedSpace_height p.big (p.parameters.contracts p.positive) hx_ind hx_eig hx_ne

/-- Uniqueness of highest weight in `d.nabla a`: a nonzero `U`-fixed weight-`j` vector forces `j = a`. -/
private theorem nabla_highest_weight_eq (red : G.Reductive) {F : G.Flag} (d : F.Data)
    {a j : F.P} {f : d.nabla a} (hhi : d.weights.Highest (inducedAct d.weights a) j f)
    (hne : f ≠ 0) : j = a := by
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  let p := hrank.ordinary red hnod
  have hf1 : f.val 1 ≠ 0 := fun h0 => hne (p.big.oppositeCell.zero f hhi.2 h0)
  have hχ : ∀ t : TorusPoints K F.rank, (character j t : K) = (character a t : K) := by
    intro t
    have ht : F.T.τ t ∈ d.weights.torus := ⟨t, rfl⟩
    have h1 := congrFun (congrArg Subtype.val ((d.weights.mem_eig _).mp hhi.1 _ ht)) 1
    change f.val ((F.T.τ t)⁻¹ * 1) = F.T.χ j (F.T.τ t) * f.val 1 at h1
    rw [mul_one, ← one_mul (F.T.τ t)⁻¹, f.property.2.2 1 _ ht] at h1
    change F.T.χ a (F.T.τ t) * f.val 1 = F.T.χ j (F.T.τ t) * f.val 1 at h1
    rw [F.T.χ_apply, F.T.χ_apply] at h1
    exact mul_right_cancel₀ hf1 h1.symm
  by_contra hne
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
  exact ht (Units.ext (hχ t))

/-- A finite good-filtration chain of `G`-stable submodules inside `R` with quotient weights `as`. -/
private structure FiniteGoodChain {R : Type} [CommRing R] [Algebra K R] {F : G.Flag}
    (d : F.Data) (X_R : G.AlgebraAction R) (M : Submodule K R) (as : List F.P) where
  stage : Fin (as.length + 1) → Submodule K R
  zero : stage 0 = ⊥
  top : stage (Fin.last as.length) = M
  mono : Monotone stage
  stable : ∀ i (g : G.Point K), ∀ x ∈ stage i, X_R.act g x ∈ stage i
  quot : ∀ i : Fin as.length, ∃ p : stage i.succ →ₗ[K] d.nabla (as.get i),
    Function.Surjective p ∧
    (∀ x : stage i.succ, p x = 0 ↔ x.val ∈ stage i.castSucc) ∧
    (∀ (g : G.Point K) (x : stage i.succ),
      p ⟨X_R.act g x.val, stable _ g _ x.property⟩ = inducedAct d.weights (as.get i) g (p x))

/-- **Adjacent height-swap lemma**: given `M₀ ≤ M₁ ≤ M₂ ≤ R` (`G`-stable) with
`M₁ / M₀ ≃_G ∇(b)` and `M₂ / M₁ ≃_G ∇(a)` where `d.height a < d.height b`, constructs a
`G`-stable submodule `M'₁` (`M₀ ≤ M'₁ ≤ M₂`) with `M'₁ / M₀ ≃_G ∇(a)` and `M₂ / M'₁ ≃_G ∇(b)`
via an explicit `Split.matrix` retraction on `Q = M₂ / M₀`. -/
private theorem goodChain_adjacent_swap {R : Type} [CommRing R] [Algebra K R]
    (red : G.Reductive) {F : G.Flag} (d : F.Data) (X_R : G.AlgebraAction R)
    {M₀ M₁ M₂ : Submodule K R} (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂)
    (hs0 : ∀ g : G.Point K, ∀ x ∈ M₀, X_R.act g x ∈ M₀)
    (hs1 : ∀ g : G.Point K, ∀ x ∈ M₁, X_R.act g x ∈ M₁)
    (hs2 : ∀ g : G.Point K, ∀ x ∈ M₂, X_R.act g x ∈ M₂)
    {b a : F.P} (hlt : d.height a < d.height b)
    (p₁ : M₁ →ₗ[K] d.nabla b) (hp₁_surj : Function.Surjective p₁)
    (hp₁_ker : ∀ x : M₁, p₁ x = 0 ↔ x.val ∈ M₀)
    (hp₁_eq : ∀ g (x : M₁), p₁ ⟨X_R.act g x.val, hs1 g _ x.property⟩ = inducedAct d.weights b g (p₁ x))
    (p₂ : M₂ →ₗ[K] d.nabla a) (hp₂_surj : Function.Surjective p₂)
    (hp₂_ker : ∀ x : M₂, p₂ x = 0 ↔ x.val ∈ M₁)
    (hp₂_eq : ∀ g (x : M₂), p₂ ⟨X_R.act g x.val, hs2 g _ x.property⟩ = inducedAct d.weights a g (p₂ x)) :
    ∃ (M'₁ : Submodule K R), M₀ ≤ M'₁ ∧ M'₁ ≤ M₂ ∧
      ∃ (hs'₁ : ∀ g : G.Point K, ∀ x ∈ M'₁, X_R.act g x ∈ M'₁),
      (∃ p'₁ : M'₁ →ₗ[K] d.nabla a, Function.Surjective p'₁ ∧
        (∀ x : M'₁, p'₁ x = 0 ↔ x.val ∈ M₀) ∧
        (∀ g (x : M'₁), p'₁ ⟨X_R.act g x.val, hs'₁ g _ x.property⟩ = inducedAct d.weights a g (p'₁ x))) ∧
      (∃ p'₂ : M₂ →ₗ[K] d.nabla b, Function.Surjective p'₂ ∧
        (∀ x : M₂, p'₂ x = 0 ↔ x.val ∈ M'₁) ∧
        (∀ g (x : M₂), p'₂ ⟨X_R.act g x.val, hs2 g _ x.property⟩ = inducedAct d.weights b g (p'₂ x))) := by
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  let ord := hrank.ordinary red hnod
  have hcb : d.ContractsBoth := ord.parameters.contracts ord.positive
  have hsep : G.separating := G.separating_of_smooth red.smooth
  -- Induce rational representation `V₂` on `M₂`.
  have hs2_coeff : ∀ (u : G.Dual) (x : M₂), X_R.rep.action u x.val ∈ M₂ := fun u x =>
    Representation.stable_of_points hsep X_R.rep M₂ (fun g y hy => by rw [X_R.act_rep]; exact hs2 g y hy) x.property u
  obtain ⟨V₂, hV₂⟩ := Representation.induce X_R.rep M₂.subtype M₂.subtype_injective
    (fun u x => by rw [Submodule.range_subtype]; exact hs2_coeff u x)
  have hV₂_pts : ∀ (g : G.Point K) (x : M₂), V₂.onPoints g x = ⟨X_R.act g x.val, hs2 g _ x.property⟩ := by
    intro g x; apply Subtype.ext
    exact ((Representation.intertwines_points hsep _ _ _).mp hV₂ g x).symm.trans (X_R.act_rep g x.val)
  -- Quotient `Q = M₂ ⧸ W₀` where `W₀ = M₀.comap M₂.subtype`.
  let W₀ : Submodule K M₂ := M₀.comap M₂.subtype
  let W₁ : Submodule K M₂ := M₁.comap M₂.subtype
  have hW₀_coeff : V₂.CoeffStable W₀ := fun u x hx =>
    Representation.stable_of_points hsep V₂ W₀
      (fun g y hy => by change (V₂.onPoints g y).val ∈ M₀; rw [hV₂_pts]; exact hs0 g y.val hy) hx u
  obtain ⟨VQ, hVQ⟩ := V₂.quotient_rep W₀ hW₀_coeff
  let Q := M₂ ⧸ W₀
  have hVQ_pts : ∀ (g : G.Point K) (x : M₂), VQ.onPoints g (W₀.mkQ x) = W₀.mkQ (V₂.onPoints g x) :=
    fun g x => (Representation.intertwines_points hsep _ _ _).mp hVQ g x
  -- Induced quotient map `q₂ : Q →ₗ[K] d.nabla a` with kernel `S₁ = W₁.map W₀.mkQ`.
  have hW₀_le_p₂ : W₀ ≤ LinearMap.ker p₂ := fun x hx =>
    LinearMap.mem_ker.mpr ((hp₂_ker x).mpr (h01 hx))
  let q₂ : Q →ₗ[K] d.nabla a := W₀.liftQ p₂ hW₀_le_p₂
  have hq₂_mk : ∀ y : M₂, q₂ (W₀.mkQ y) = p₂ y := fun _ => rfl
  have hq₂_eq : ∀ g (x : Q), q₂ (VQ.onPoints g x) = inducedAct d.weights a g (q₂ x) := by
    intro g x; obtain ⟨y, rfl⟩ := W₀.mkQ_surjective x
    rw [hVQ_pts, hq₂_mk, hq₂_mk, hV₂_pts, hp₂_eq]
  let S₁ : Submodule K Q := W₁.map W₀.mkQ
  have hq₂_ker : ∀ x : Q, q₂ x = 0 ↔ x ∈ S₁ := by
    intro x; obtain ⟨y, rfl⟩ := W₀.mkQ_surjective x
    rw [hq₂_mk, hp₂_ker]
    constructor
    · intro hy; exact ⟨y, hy, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      have hsub : y - z ∈ W₀ := (Submodule.Quotient.eq W₀).mp hzy.symm
      have : y.val = (y - z).val + z.val := by simp
      rw [this]; exact M₁.add_mem (h01 hsub) hz
  -- Equivariant isomorphism `e₁ : S₁ →ₗ[K] d.nabla b` directly via well-defined representatives.
  have he₁_wd : ∀ (x₁ x₂ : M₂) (hx₁ : x₁.val ∈ M₁) (hx₂ : x₂.val ∈ M₁),
      W₀.mkQ x₁ = W₀.mkQ x₂ → p₁ ⟨x₁.val, hx₁⟩ = p₁ ⟨x₂.val, hx₂⟩ := by
    intro x₁ x₂ hx₁ hx₂ hq
    have hdiff : x₁ - x₂ ∈ W₀ := (Submodule.Quotient.eq W₀).mp hq
    have h0 : p₁ (⟨x₁.val, hx₁⟩ - ⟨x₂.val, hx₂⟩) = 0 := (hp₁_ker _).mpr hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have he₁_exists : ∃ e₁ : S₁ →ₗ[K] d.nabla b,
      (∀ (x : M₂) (hx : x.val ∈ M₁), e₁ ⟨W₀.mkQ x, ⟨x, hx, rfl⟩⟩ = p₁ ⟨x.val, hx⟩) := by
    let rep : S₁ → M₂ := fun y => y.property.choose
    have hrep_mem : ∀ y : S₁, (rep y).val ∈ M₁ := fun y => y.property.choose_spec.1
    have hrep_eq : ∀ y : S₁, W₀.mkQ (rep y) = y.val := fun y => y.property.choose_spec.2
    let e₁Fun : S₁ → d.nabla b := fun y => p₁ ⟨(rep y).val, hrep_mem y⟩
    have he₁_at : ∀ (x : M₂) (hx : x.val ∈ M₁), e₁Fun ⟨W₀.mkQ x, ⟨x, hx, rfl⟩⟩ = p₁ ⟨x.val, hx⟩ :=
      fun x hx => he₁_wd _ x (hrep_mem _) hx (hrep_eq _)
    refine ⟨{
      toFun := e₁Fun
      map_add' := fun y₁ y₂ => by
        have hmem_add : (rep y₁ + rep y₂).val ∈ M₁ := M₁.add_mem (hrep_mem y₁) (hrep_mem y₂)
        have hadd : y₁ + y₂ = ⟨W₀.mkQ (rep y₁ + rep y₂), ⟨rep y₁ + rep y₂, hmem_add, rfl⟩⟩ :=
          Subtype.ext (by
            change y₁.val + y₂.val = W₀.mkQ (rep y₁ + rep y₂)
            rw [map_add, hrep_eq, hrep_eq])
        exact (congrArg e₁Fun hadd).trans
          ((he₁_at _ hmem_add).trans
            (map_add p₁ ⟨(rep y₁).val, hrep_mem y₁⟩ ⟨(rep y₂).val, hrep_mem y₂⟩))
      map_smul' := fun c y => by
        have hmem_sm : (c • rep y).val ∈ M₁ := M₁.smul_mem c (hrep_mem y)
        have hsm : c • y = ⟨W₀.mkQ (c • rep y), ⟨c • rep y, hmem_sm, rfl⟩⟩ :=
          Subtype.ext (by
            change c • y.val = W₀.mkQ (c • rep y)
            rw [map_smul, hrep_eq])
        exact (congrArg e₁Fun hsm).trans
          ((he₁_at _ hmem_sm).trans
            (map_smul p₁ c ⟨(rep y).val, hrep_mem y⟩))
    }, he₁_at⟩
  obtain ⟨e₁, he₁_mk⟩ := he₁_exists
  have he₁_inj : Function.Injective e₁ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, ⟨x, hx, rfl⟩⟩ h0
    rw [he₁_mk x hx, hp₁_ker] at h0
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero W₀).mpr h0)
  have he₁_surj : Function.Surjective e₁ := by
    intro f
    obtain ⟨y, hy⟩ := hp₁_surj f
    exact ⟨⟨W₀.mkQ ⟨y.val, h12 y.property⟩, ⟨⟨y.val, h12 y.property⟩, y.property, rfl⟩⟩,
      (he₁_mk _ y.property).trans hy⟩
  have hS₁_stable : ∀ g (x : Q), x ∈ S₁ → VQ.onPoints g x ∈ S₁ := by
    rintro g _ ⟨x, hx, rfl⟩
    rw [hVQ_pts, hV₂_pts]
    exact ⟨⟨X_R.act g x.val, hs2 g _ x.property⟩, hs1 g _ hx, rfl⟩
  have he₁_eq : ∀ g (x : S₁), e₁ ⟨VQ.onPoints g x.val, hS₁_stable g _ x.property⟩ =
      inducedAct d.weights b g (e₁ x) := by
    rintro g ⟨_, ⟨x, hx, rfl⟩⟩
    have hx1 : x.val ∈ M₁ := hx
    have hpt : (⟨VQ.onPoints g (W₀.mkQ x), hS₁_stable g _ ⟨x, hx1, rfl⟩⟩ : S₁) =
        ⟨W₀.mkQ ⟨X_R.act g x.val, hs2 g _ x.property⟩,
          ⟨⟨X_R.act g x.val, hs2 g _ x.property⟩, hs1 g _ hx1, rfl⟩⟩ := by
      apply Subtype.ext
      change VQ.onPoints g (W₀.mkQ x) = W₀.mkQ ⟨X_R.act g x.val, hs2 g _ x.property⟩
      rw [hVQ_pts, hV₂_pts]
    rw [hpt, he₁_mk _ (hs1 g _ hx1), he₁_mk x hx1]
    exact hp₁_eq g ⟨x.val, hx1⟩
  -- Weight splitting `sQ := d.split VQ` on `Q`.
  let sQ := d.split VQ
  -- Every weight of `Q` has height `≤ d.height b`, and weight `b` lands in `S₁`!
  have hQ_proj_S₁ : ∀ {μ : F.P}, d.height a < d.height μ → ∀ x : Q, sQ.proj μ x ∈ S₁ := by
    intro μ hμ x
    rw [← hq₂_ker]
    by_contra hnz
    have heig : q₂ (sQ.proj μ x) ∈ d.weights.eig (inducedAct d.weights a) μ := by
      intro t ht
      rw [← hq₂_eq, (d.weights.mem_eig _).mp (sQ.weight_proj μ x) t ht, map_smul]
    exact hμ.not_ge (nabla_weight_height_le red d heig hnz)
  have hQ_level : ∀ x : Q, x ∈ sQ.level (d.height b) := by
    intro x g μ hμ
    have hmem : sQ.proj μ (VQ.onPoints g x) ∈ S₁ := hQ_proj_S₁ (lt_trans hlt hμ) _
    by_contra hnz
    have heig : e₁ ⟨sQ.proj μ (VQ.onPoints g x), hmem⟩ ∈ d.weights.eig (inducedAct d.weights b) μ := by
      intro t ht
      rw [← he₁_eq]
      have h1 := (d.weights.mem_eig _).mp (sQ.weight_proj μ (VQ.onPoints g x)) t ht
      have hsub : (⟨VQ.onPoints t (sQ.proj μ (VQ.onPoints g x)), hS₁_stable t _ hmem⟩ : S₁) =
          d.weights.χ μ t • ⟨sQ.proj μ (VQ.onPoints g x), hmem⟩ := Subtype.ext h1
      rw [hsub, map_smul]
    have hnz' : e₁ ⟨sQ.proj μ (VQ.onPoints g x), hmem⟩ ≠ 0 := fun h0 =>
      hnz (congrArg Subtype.val (he₁_inj (h0.trans (map_zero e₁).symm)))
    exact hμ.not_ge (nabla_weight_height_le red d heig hnz')
  -- Functional `efun : Q →ₗ[K] K` sending `x ↦ (e₁ ⟨sQ.proj b x, _⟩).val 1`.
  let efun : Q →ₗ[K] K :=
    { toFun := fun x => (e₁ ⟨sQ.proj b x, hQ_proj_S₁ hlt x⟩).val 1
      map_add' := fun x y => by
        have hsum : (⟨sQ.proj b (x + y), hQ_proj_S₁ hlt (x + y)⟩ : S₁) =
            ⟨sQ.proj b x, hQ_proj_S₁ hlt x⟩ + ⟨sQ.proj b y, hQ_proj_S₁ hlt y⟩ :=
          Subtype.ext (map_add _ x y)
        rw [hsum, map_add]; rfl
      map_smul' := fun c x => by
        have hsm : (⟨sQ.proj b (c • x), hQ_proj_S₁ hlt (c • x)⟩ : S₁) =
            c • ⟨sQ.proj b x, hQ_proj_S₁ hlt x⟩ := Subtype.ext (map_smul _ c x)
        rw [hsm, map_smul]; rfl }
  -- Construct the `G`-equivariant retraction `Φ : Q →ₗ[K] d.nabla b` via `sQ.matrix efun b`!
  have hΦ_mem : ∀ x : Q, sQ.matrix efun b x ∈ d.nabla b := fun x => by
    refine ⟨?_, fun g _ hu => sQ.matrix_lower (hcb.rational VQ).2 efun (hQ_level x) g hu,
      fun g _ ht => sQ.matrix_torus efun b x g ht⟩
    let f := efun.comp (sQ.proj b)
    refine ⟨G.σ (Representation.coeff VQ f x), funext fun g => ?_⟩
    change g.eval (G.σ _) = _
    rw [← Point.inv_eval]
    exact Representation.coeff_eval VQ f (G.pointDual g⁻¹) x
  let Φ : Q →ₗ[K] d.nabla b :=
    { toFun := fun x => ⟨sQ.matrix efun b x, hΦ_mem x⟩
      map_add' := fun x y => Subtype.ext (map_add (sQ.matrix efun b) x y)
      map_smul' := fun c x => Subtype.ext (map_smul (sQ.matrix efun b) c x) }
  have hΦ_eq : ∀ g (x : Q), Φ (VQ.onPoints g x) = inducedAct d.weights b g (Φ x) := by
    intro g x; apply Subtype.ext; funext h
    change efun (sQ.proj b (VQ.onPoints h⁻¹ (VQ.onPoints g x))) =
      efun (sQ.proj b (VQ.onPoints (g⁻¹ * h)⁻¹ x))
    rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
  -- On `S₁`, `Φ` coincides with `e₁`!
  have hΦ_retract : ∀ x : S₁, Φ x.val = e₁ x := by
    intro x; apply Subtype.ext; funext g
    let y : S₁ := ⟨VQ.onPoints g⁻¹ x.val, hS₁_stable g⁻¹ _ x.property⟩
    have hsum : y.val = ∑ μ ∈ sQ.support y.val, sQ.proj μ y.val := (sQ.sum_proj y.val).symm
    have hproj_S₁ : ∀ μ : F.P, sQ.proj μ y.val ∈ S₁ := fun μ =>
      sQ.proj_mem (fun t _ => hS₁_stable t) y.property μ
    have he₁_y : e₁ y = ∑ μ ∈ sQ.support y.val, e₁ ⟨sQ.proj μ y.val, hproj_S₁ μ⟩ := by
      have hsub : y = ∑ μ ∈ sQ.support y.val, (⟨sQ.proj μ y.val, hproj_S₁ μ⟩ : S₁) := by
        apply Subtype.ext; rw [Submodule.coe_sum]; exact hsum
      conv_lhs => rw [hsub]
      rw [map_sum]
    have hvanish : ∀ μ : F.P, μ ≠ b → (e₁ ⟨sQ.proj μ y.val, hproj_S₁ μ⟩).val 1 = 0 := by
      intro μ hμb
      by_contra h1nz
      have hχ : ∀ t : TorusPoints K F.rank, (character μ t : K) = (character b t : K) := by
        intro t
        have ht : F.T.τ t ∈ d.weights.torus := ⟨t, rfl⟩
        have heig : inducedAct d.weights b (F.T.τ t) (e₁ ⟨sQ.proj μ y.val, hproj_S₁ μ⟩) =
            F.T.χ μ (F.T.τ t) • e₁ ⟨sQ.proj μ y.val, hproj_S₁ μ⟩ := by
          rw [← he₁_eq]
          have h1 := (d.weights.mem_eig _).mp (sQ.weight_proj μ y.val) _ ht
          have hs : (⟨VQ.onPoints (F.T.τ t) (sQ.proj μ y.val), hS₁_stable _ _ (hproj_S₁ μ)⟩ : S₁) =
              F.T.χ μ (F.T.τ t) • ⟨sQ.proj μ y.val, hproj_S₁ μ⟩ := Subtype.ext h1
          rw [hs, map_smul]
        have hev := congrFun (congrArg Subtype.val heig) 1
        change (e₁ ⟨sQ.proj μ y.val, hproj_S₁ μ⟩).val ((F.T.τ t)⁻¹ * 1) =
          F.T.χ μ (F.T.τ t) * (e₁ ⟨sQ.proj μ y.val, hproj_S₁ μ⟩).val 1 at hev
        rw [mul_one, ← one_mul (F.T.τ t)⁻¹, (e₁ _).property.2.2 1 _ ht] at hev
        change F.T.χ b (F.T.τ t) * (e₁ ⟨sQ.proj μ y.val, hproj_S₁ μ⟩).val 1 =
          F.T.χ μ (F.T.τ t) * (e₁ ⟨sQ.proj μ y.val, hproj_S₁ μ⟩).val 1 at hev
        rw [F.T.χ_apply, F.T.χ_apply] at hev
        exact mul_right_cancel₀ h1nz hev.symm
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) hμb
      exact ht (Units.ext (hχ t))
    have heval1 : (e₁ y).val 1 = (e₁ ⟨sQ.proj b y.val, hproj_S₁ b⟩).val 1 := by
      rw [he₁_y, Submodule.coe_sum, Finset.sum_apply]
      by_cases hb : b ∈ sQ.support y.val
      · rw [Finset.sum_eq_single_of_mem b hb]
        intro μ _ hμb; exact hvanish μ hμb
      · have h0 : sQ.proj b y.val = 0 := sQ.zero_outside hb
        have hzero : (⟨sQ.proj b y.val, hproj_S₁ b⟩ : S₁) = 0 := Subtype.ext h0
        rw [hzero, map_zero]
        refine Finset.sum_eq_zero fun μ hμ => hvanish μ (fun heq => hb (heq ▸ hμ))
    have hRHS : (e₁ y).val 1 = (e₁ x).val g := by
      have h1 := he₁_eq g⁻¹ x
      change e₁ y = inducedAct d.weights b g⁻¹ (e₁ x) at h1
      rw [h1]
      change (e₁ x).val ((g⁻¹)⁻¹ * 1) = (e₁ x).val g
      rw [inv_inv, mul_one]
    rw [← hRHS, heval1]
    exact congrFun (congrArg (fun f : d.nabla b => f.val)
      (congrArg e₁ (Subtype.ext (sQ.proj_same (sQ.weight_proj b y.val))))) 1
  -- Define `p'₂ : M₂ →ₗ[K] d.nabla b := Φ ∘ W₀.mkQ` and `M'₁ := ker p'₂` mapped into `R`!
  let p'₂ : M₂ →ₗ[K] d.nabla b := Φ.comp W₀.mkQ
  have hp'₂_eq : ∀ g (x : M₂), p'₂ ⟨X_R.act g x.val, hs2 g _ x.property⟩ =
      inducedAct d.weights b g (p'₂ x) := by
    intro g x
    have hx_eq : (⟨X_R.act g x.val, hs2 g _ x.property⟩ : M₂) = V₂.onPoints g x := (hV₂_pts g x).symm
    rw [hx_eq]
    change Φ (W₀.mkQ (V₂.onPoints g x)) = inducedAct d.weights b g (Φ (W₀.mkQ x))
    rw [← hVQ_pts, hΦ_eq]
  have hp'₂_surj : Function.Surjective p'₂ := by
    intro f
    obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, hfx⟩ := he₁_surj f
    refine ⟨x, ?_⟩
    change Φ (W₀.mkQ x) = f
    exact (hΦ_retract ⟨W₀.mkQ x, ⟨x, hx, rfl⟩⟩).trans hfx
  let M'₁ : Submodule K R := (LinearMap.ker p'₂).map M₂.subtype
  have hM'₁_mem : ∀ x : M₂, x.val ∈ M'₁ ↔ p'₂ x = 0 := fun x => by
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      exact this ▸ hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have h0_le : M₀ ≤ M'₁ := fun x hx => by
    refine ⟨⟨x, h12 (h01 hx)⟩, ?_, rfl⟩
    change Φ (W₀.mkQ ⟨x, h12 (h01 hx)⟩) = 0
    have h0 : W₀.mkQ ⟨x, h12 (h01 hx)⟩ = 0 := (Submodule.Quotient.mk_eq_zero W₀).mpr hx
    rw [h0, map_zero]
  have h_le2 : M'₁ ≤ M₂ := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hs'₁ : ∀ g : G.Point K, ∀ x ∈ M'₁, X_R.act g x ∈ M'₁ := by
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨⟨X_R.act g x.val, hs2 g _ x.property⟩, ?_, rfl⟩
    change p'₂ ⟨X_R.act g x.val, hs2 g _ x.property⟩ = 0
    rw [hp'₂_eq, LinearMap.mem_ker.mp hx, map_zero]
  let p'₁ : M'₁ →ₗ[K] d.nabla a := p₂.comp (Submodule.inclusion h_le2)
  have hp'₁_ker : ∀ x : M'₁, p'₁ x = 0 ↔ x.val ∈ M₀ := fun x => by
    change p₂ ⟨x.val, h_le2 x.property⟩ = 0 ↔ x.val ∈ M₀
    rw [hp₂_ker]
    constructor
    · intro hx1
      have h0 : p'₂ ⟨x.val, h_le2 x.property⟩ = 0 := (hM'₁_mem ⟨x.val, h_le2 x.property⟩).mp x.property
      have hret : Φ (W₀.mkQ ⟨x.val, h_le2 x.property⟩) = p₁ ⟨x.val, hx1⟩ :=
        (hΦ_retract ⟨W₀.mkQ ⟨x.val, h_le2 x.property⟩, ⟨⟨x.val, h_le2 x.property⟩, hx1, rfl⟩⟩).trans
          (he₁_mk _ hx1)
      exact (hp₁_ker ⟨x.val, hx1⟩).mp (hret.symm.trans h0)
    · intro hx0; exact h01 hx0
  have hp'₁_surj : Function.Surjective p'₁ := by
    intro f
    obtain ⟨x, hx⟩ := hp₂_surj f
    obtain ⟨y, hy⟩ := hp₁_surj (p'₂ x)
    let y₂ : M₂ := ⟨y.val, h12 y.property⟩
    have hy_p'₂ : p'₂ y₂ = p'₂ x := by
      change Φ (W₀.mkQ y₂) = p'₂ x
      exact ((hΦ_retract ⟨W₀.mkQ y₂, ⟨y₂, y.property, rfl⟩⟩).trans (he₁_mk y₂ y.property)).trans hy
    have hdiff_mem : (x - y₂).val ∈ M'₁ := (hM'₁_mem (x - y₂)).mpr (by rw [map_sub, hy_p'₂, sub_self])
    refine ⟨⟨(x - y₂).val, hdiff_mem⟩, ?_⟩
    change p₂ (x - y₂) = f
    rw [map_sub, hx, (hp₂_ker y₂).mpr y.property, sub_zero]
  exact ⟨M'₁, h0_le, h_le2, hs'₁,
    ⟨p'₁, hp'₁_surj, hp'₁_ker, fun g x => hp₂_eq g ⟨x.val, h_le2 x.property⟩⟩,
    ⟨p'₂, hp'₂_surj, fun x => (hM'₁_mem x).symm, hp'₂_eq⟩⟩

/-- Swap two adjacent entries `i` and `i + 1` in a `FiniteGoodChain` when `height (i+1) < height i`. -/
private theorem finiteGoodChain_swap_at {R : Type} [CommRing R] [Algebra K R]
    (red : G.Reductive) {F : G.Flag} {d : F.Data} {X_R : G.AlgebraAction R}
    {M : Submodule K R} {l₁ l₂ : List F.P} {b a : F.P} (hlt : d.height a < d.height b)
    (C : FiniteGoodChain d X_R M (l₁ ++ b :: a :: l₂)) :
    Nonempty (FiniteGoodChain d X_R M (l₁ ++ a :: b :: l₂)) := by
  let L := (l₁ ++ b :: a :: l₂).length
  let L' := (l₁ ++ a :: b :: l₂).length
  have hlen : L' = L := by simp [L, L']
  let i₀ : Fin (L + 1) := ⟨l₁.length, by simp [L]⟩
  let i₁ : Fin (L + 1) := ⟨l₁.length + 1, by simp [L]⟩
  let i₂ : Fin (L + 1) := ⟨l₁.length + 2, by simp [L]⟩
  let j₀ : Fin L := ⟨l₁.length, by simp [L]⟩
  let j₁ : Fin L := ⟨l₁.length + 1, by simp [L]⟩
  have hget0 : (l₁ ++ b :: a :: l₂).get j₀ = b := by simp [j₀]
  have hget1 : (l₁ ++ b :: a :: l₂).get j₁ = a := by simp [j₁]
  have hq0 := C.quot j₀
  rw [hget0] at hq0
  obtain ⟨p₁, hp₁_s, hp₁_k, hp₁_e⟩ := hq0
  have hq1 := C.quot j₁
  rw [hget1] at hq1
  obtain ⟨p₂, hp₂_s, hp₂_k, hp₂_e⟩ := hq1
  have h01 : C.stage i₀ ≤ C.stage i₁ := C.mono (show i₀ ≤ i₁ from Nat.le_succ _)
  have h12 : C.stage i₁ ≤ C.stage i₂ := C.mono (show i₁ ≤ i₂ from Nat.le_succ _)
  obtain ⟨M'₁, h0', h'2, hs'₁, ⟨p'₁, hp'₁_s, hp'₁_k, hp'₁_e⟩, ⟨p'₂, hp'₂_s, hp'₂_k, hp'₂_e⟩⟩ :=
    goodChain_adjacent_swap red d X_R h01 h12 (C.stable i₀) (C.stable i₁) (C.stable i₂) hlt
      p₁ hp₁_s hp₁_k hp₁_e p₂ hp₂_s hp₂_k hp₂_e
  let st : Fin (L' + 1) → Submodule K R := fun k =>
    if k.val = l₁.length + 1 then M'₁ else C.stage (k.cast (by omega))
  refine ⟨⟨st, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [st]; split_ifs with h0
    · exact absurd h0 (Nat.succ_ne_zero l₁.length).symm
    · exact C.zero
  · dsimp only [st]; split_ifs with h0
    · simp only [Fin.val_last] at h0; simp at h0
    · convert C.top using 2; ext; simp [L']
  · intro u v huv
    dsimp only [st]
    split_ifs with hu hv hv
    · exact le_rfl
    · have hlt_v : l₁.length + 2 ≤ v.val := by omega
      exact h'2.trans (C.mono (show i₂ ≤ v.cast (by omega) from hlt_v))
    · have hle_u : u.val ≤ l₁.length := by omega
      exact (C.mono (show u.cast (by omega) ≤ i₀ from hle_u)).trans h0'
    · exact C.mono huv
  · intro k g x hx
    dsimp only [st] at hx ⊢
    split_ifs at hx ⊢ with hk
    · exact hs'₁ g x hx
    · exact C.stable _ g x hx
  · intro k
    by_cases hk0 : k.val = l₁.length
    · have hget' : (l₁ ++ a :: b :: l₂).get k = a := by
        simp [List.get_eq_getElem, hk0]
      rw [hget']
      have hst_succ : st k.succ = M'₁ := by
        dsimp only [st]; split_ifs with h1
        · rfl
        · exact absurd (by simp [hk0]) h1
      have hst_cast : st k.castSucc = C.stage i₀ := by
        dsimp only [st]; split_ifs with h1
        · simp only [Fin.val_castSucc, hk0] at h1; omega
        · congr 1; ext; simp [i₀, hk0]
      let eS : st k.succ ≃ₗ[K] M'₁ := LinearEquiv.ofEq _ _ hst_succ
      refine ⟨p'₁.comp eS.toLinearMap, hp'₁_s.comp eS.surjective, fun x => ?_, fun g x => ?_⟩
      · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hp'₁_k, hst_cast]; rfl
      · exact hp'₁_e g (eS x)
    · by_cases hk1 : k.val = l₁.length + 1
      · have hget' : (l₁ ++ a :: b :: l₂).get k = b := by
          simp [List.get_eq_getElem, hk1]
        rw [hget']
        have hst_succ : st k.succ = C.stage i₂ := by
          dsimp only [st]; split_ifs with h1
          · simp only [Fin.val_succ, hk1] at h1; omega
          · congr 1; ext; simp [i₂, hk1]
        have hst_cast : st k.castSucc = M'₁ := by
          dsimp only [st]; split_ifs with h1
          · rfl
          · exact absurd (by simp [hk1]) h1
        let eS : st k.succ ≃ₗ[K] C.stage i₂ := LinearEquiv.ofEq _ _ hst_succ
        refine ⟨p'₂.comp eS.toLinearMap, hp'₂_s.comp eS.surjective, fun x => ?_, fun g x => ?_⟩
        · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hp'₂_k, hst_cast]; rfl
        · exact hp'₂_e g (eS x)
      · have hget_eq : (l₁ ++ a :: b :: l₂).get k = (l₁ ++ b :: a :: l₂).get (k.cast hlen) := by
          simp only [List.get_eq_getElem, Fin.val_cast]
          by_cases hlt' : k.val < l₁.length
          · rw [List.getElem_append_left hlt', List.getElem_append_left hlt']
          · have hge : l₁.length + 2 ≤ k.val := by omega
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            set d_idx := k.val - l₁.length - 2
            have hidx : k.val - l₁.length = d_idx + 2 := by omega
            simp only [hidx]; rfl
        rw [hget_eq]
        have hst_succ : st k.succ = C.stage (k.cast hlen).succ := by
          dsimp only [st]; split_ifs with h1
          · simp only [Fin.val_succ] at h1; omega
          · congr 1
        have hst_cast : st k.castSucc = C.stage (k.cast hlen).castSucc := by
          dsimp only [st]; split_ifs with h1
          · simp only [Fin.val_castSucc] at h1; omega
          · congr 1
        obtain ⟨pk, hpk_s, hpk_k, hpk_e⟩ := C.quot (k.cast hlen)
        let eS : st k.succ ≃ₗ[K] C.stage (k.cast hlen).succ := LinearEquiv.ofEq _ _ hst_succ
        refine ⟨pk.comp eS.toLinearMap, hpk_s.comp eS.surjective, fun x => ?_, fun g x => ?_⟩
        · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hpk_k, hst_cast]; rfl
        · exact hpk_e g (eS x)

/-- Partition any `FiniteGoodChain` at height threshold `k`: bubble all weights with `height ≤ k`
before all weights with `height > k`! -/
private theorem finiteGoodChain_partition {R : Type} [CommRing R] [Algebra K R]
    (red : G.Reductive) {F : G.Flag} {d : F.Data} {X_R : G.AlgebraAction R}
    {M : Submodule K R} (k : ℤ) :
    ∀ (as : List F.P), FiniteGoodChain d X_R M as →
      ∃ (as_le as_gt : List F.P),
        (as_le ++ as_gt).Perm as ∧
        (∀ a ∈ as_le, d.height a ≤ k) ∧
        (∀ a ∈ as_gt, k < d.height a) ∧
        Nonempty (FiniteGoodChain d X_R M (as_le ++ as_gt)) := by
  -- Bubble a single element `a` (with `height a ≤ k`) past a block `gt` (all `height > k`).
  have bubble_left : ∀ (l₁ gt l₂ : List F.P) (a : F.P),
      d.height a ≤ k → (∀ b ∈ gt, k < d.height b) →
      FiniteGoodChain d X_R M (l₁ ++ gt ++ a :: l₂) →
      Nonempty (FiniteGoodChain d X_R M (l₁ ++ a :: gt ++ l₂)) := by
    intro l₁ gt
    induction gt using List.reverseRecOn generalizing l₁ with
    | nil => intro l₂ a _ _ C; exact ⟨by simpa only [List.append_nil, List.append_assoc, List.singleton_append] using C⟩
    | append_singleton gt b ih =>
      intro l₂ a ha hgt C
      have hb : k < d.height b := hgt b (by simp)
      have hgt' : ∀ c ∈ gt, k < d.height c := fun c hc => hgt c (by simp [hc])
      have hC1 : FiniteGoodChain d X_R M ((l₁ ++ gt) ++ b :: a :: l₂) := by
        simpa [List.append_assoc] using C
      obtain ⟨C2⟩ := finiteGoodChain_swap_at red (lt_of_le_of_lt ha hb) hC1
      have hC2' : FiniteGoodChain d X_R M (l₁ ++ gt ++ a :: (b :: l₂)) := by
        simpa [List.append_assoc] using C2
      obtain ⟨C3⟩ := ih l₁ (b :: l₂) a ha hgt' hC2'
      exact ⟨by simpa [List.append_assoc] using C3⟩
  -- Main proof by induction on `as` from the right (splitting off the last element).
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro C
    exact ⟨[], [], List.Perm.refl _, by simp, by simp, ⟨C⟩⟩
  | append_singleton init a ih =>
    intro C
    -- Wait: inducting on `(l_done, l_rem)` with `l_done = le ++ gt` is even cleaner!
    -- Actually, we can prove the general invariant `∀ rem le gt, ...` by induction on `rem`!
    clear ih
    have go : ∀ (rem le gt : List F.P),
        (∀ x ∈ le, d.height x ≤ k) → (∀ x ∈ gt, k < d.height x) →
        FiniteGoodChain d X_R M (le ++ gt ++ rem) →
        ∃ (le' gt' : List F.P), (le' ++ gt').Perm (le ++ gt ++ rem) ∧
          (∀ x ∈ le', d.height x ≤ k) ∧ (∀ x ∈ gt', k < d.height x) ∧
          Nonempty (FiniteGoodChain d X_R M (le' ++ gt')) := by
      intro rem
      induction rem with
      | nil =>
        intro le gt hle hgt C0
        exact ⟨le, gt, by simp, hle, hgt, ⟨by simpa using C0⟩⟩
      | cons x xs ih_rem =>
        intro le gt hle hgt C0
        by_cases hx : d.height x ≤ k
        · obtain ⟨C1⟩ := bubble_left le gt xs x hx hgt C0
          have hC1' : FiniteGoodChain d X_R M ((le ++ [x]) ++ gt ++ xs) := by
            simpa [List.append_assoc] using C1
          obtain ⟨le', gt', hperm, hle', hgt', hC'⟩ :=
            ih_rem (le ++ [x]) gt (fun y hy => by
              simp only [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy | rfl; exact hle y hy; exact hx) hgt hC1'
          refine ⟨le', gt', hperm.trans ?_, hle', hgt', hC'⟩
          simp only [List.append_assoc, List.singleton_append]
          exact List.Perm.append_left le List.perm_middle.symm
        · push Not at hx
          have hC1 : FiniteGoodChain d X_R M (le ++ (gt ++ [x]) ++ xs) := by
            simpa [List.append_assoc] using C0
          obtain ⟨le', gt', hperm, hle', hgt', hC'⟩ :=
            ih_rem le (gt ++ [x]) hle (fun y hy => by
              simp only [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy | rfl; exact hgt y hy; exact hx) hC1
          exact ⟨le', gt', by simpa [List.append_assoc] using hperm, hle', hgt', hC'⟩
    exact go (init ++ [a]) [] [] (by simp) (by simp) (by simpa using C)

/-- **Good-filtration height lower bound**: if `X_R` admits a `d.GoodFiltration`, then for any
`k : ℤ` and any finite set `S : Finset d.Λ` of weights of height `≤ k` that each possess a nonzero
highest vector in `(R, X_R)`, we have
`∑ λ ∈ S, finrank K (d.nabla λ.val) ≤ finrank K (d.W X_R.rep k)`. -/
private theorem goodFiltration_height_lower_bound {R : Type} [CommRing R] [Algebra K R]
    (red : G.Reductive) {F : G.Flag} (d : F.Data) (X_R : G.AlgebraAction R)
    (J : d.GoodFiltration X_R)
    (k : ℤ) (S : Finset d.Λ)
    (hS_ht : ∀ lam ∈ S, d.height lam.val ≤ k)
    (hS_hi : ∀ lam ∈ S, ∃ u : R, u ≠ 0 ∧ d.weights.Highest X_R.rep.onPoints lam.val u)
    (hfin_W : Module.Finite K (d.W X_R.rep k)) :
    ∑ lam ∈ S, Module.finrank K (d.nabla lam.val) ≤ Module.finrank K (d.W X_R.rep k) := by
  classical
  -- Choose `u_lam` for each `lam ∈ S` and a single stage `N` containing all `u_lam`.
  choose u hu_ne hu_hi using hS_hi
  have hexN : ∃ N : ℕ, ∀ lam (h : lam ∈ S), u lam h ∈ J.stage N := by
    have hstage : ∀ lam : S, ∃ n : ℕ, u lam.val lam.property ∈ J.stage n :=
      fun lam => J.exhaustive (u lam.val lam.property)
    choose fn hfn using hstage
    refine ⟨Finset.univ.sup fn, fun lam h => J.mono (Finset.le_sup (Finset.mem_univ ⟨lam, h⟩)) (hfn ⟨lam, h⟩)⟩
  obtain ⟨N, hN⟩ := hexN
  -- Build a `FiniteGoodChain` for `J.stage N` by induction on `N`, dropping trivial steps!
  have build_chain : ∀ n : ℕ, ∃ as : List F.P,
      (∀ a ∈ as, d.Dominant a) ∧ Nonempty (FiniteGoodChain d X_R (J.stage n) as) := by
    intro n
    induction n with
    | zero =>
      refine ⟨[], by simp, ⟨⟨fun _ => ⊥, rfl, J.zero.symm, fun _ _ _ => le_rfl,
        fun _ g x hx => by rw [(Submodule.mem_bot K).mp hx, map_zero]; exact Submodule.zero_mem _,
        fun i => Fin.elim0 i⟩⟩⟩
    | succ n ih =>
      obtain ⟨as, hdom, ⟨C⟩⟩ := ih
      rcases J.factor n with heq | ⟨a, ha_dom, p, hp_s, hp_k, hp_e⟩
      · refine ⟨as, hdom, ⟨⟨C.stage, C.zero, C.top.trans heq, C.mono, C.stable, C.quot⟩⟩⟩
      · let as' := as ++ [a]
        have hlen : as'.length = as.length + 1 := by simp [as']
        let st : Fin (as'.length + 1) → Submodule K R := fun idx =>
          if hlt : idx.val < as.length + 1 then C.stage ⟨idx.val, hlt⟩ else J.stage (n + 1)
        refine ⟨as', fun b hb => by
          simp only [as', List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl; exact hdom b hb; exact ha_dom, ⟨⟨st, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
        · dsimp only [st]; split_ifs with h0
          · exact C.zero
          · exact absurd (Nat.zero_lt_succ as.length) h0
        · dsimp only [st]; split_ifs with h0
          · simp only [Fin.val_last, hlen] at h0; omega
          · rfl
        · intro i j hij
          dsimp only [st]
          split_ifs with hi hj hj
          · exact C.mono hij
          · exact (C.mono (Fin.le_last _)).trans (C.top.le.trans (J.mono (Nat.le_succ n)))
          · omega
          · exact le_rfl
        · intro i g x hx
          dsimp only [st] at hx ⊢
          split_ifs at hx ⊢ with hi
          · exact C.stable _ g x hx
          · exact J.stable (n + 1) g x hx
        · intro i
          by_cases hi : i.val < as.length
          · have hget : as'.get i = as.get ⟨i.val, hi⟩ := by
              simp only [as', List.get_eq_getElem, List.getElem_append_left hi]
            rw [hget]
            have hs1 : st i.succ = C.stage (⟨i.val, hi⟩ : Fin as.length).succ := by
              dsimp only [st]; split_ifs with h1
              · rfl
              · exact absurd (Nat.succ_lt_succ hi) h1
            have hs0 : st i.castSucc = C.stage (⟨i.val, hi⟩ : Fin as.length).castSucc := by
              dsimp only [st]; split_ifs with h0
              · rfl
              · exact absurd (Nat.lt_succ_of_lt hi) h0
            obtain ⟨q, hq_s, hq_k, hq_e⟩ := C.quot ⟨i.val, hi⟩
            let eS : st i.succ ≃ₗ[K] C.stage (⟨i.val, hi⟩ : Fin as.length).succ :=
              LinearEquiv.ofEq _ _ hs1
            refine ⟨q.comp eS.toLinearMap, hq_s.comp eS.surjective, fun x => ?_, fun g x => ?_⟩
            · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq_k, hs0]; rfl
            · exact hq_e g (eS x)
          · have hi_eq : i.val = as.length := by have := i.isLt; omega
            have hget : as'.get i = a := by simp [as', List.get_eq_getElem, hi_eq]
            rw [hget]
            have hs1 : st i.succ = J.stage (n + 1) := by
              dsimp only [st]; split_ifs with h1
              · simp only [Fin.val_succ, hi_eq] at h1; omega
              · rfl
            have hs0 : st i.castSucc = J.stage n := by
              dsimp only [st]; split_ifs with h0
              · convert C.top using 2; ext; simp [Fin.last, hi_eq]
              · simp only [Fin.val_castSucc, hi_eq] at h0; omega
            let eS : st i.succ ≃ₗ[K] J.stage (n + 1) := LinearEquiv.ofEq _ _ hs1
            refine ⟨p.comp eS.toLinearMap, hp_s.comp eS.surjective, fun x => ?_, fun g x => ?_⟩
            · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hp_k, hs0]; rfl
            · exact hp_e g (eS x)
  obtain ⟨as, _, ⟨C0⟩⟩ := build_chain N
  -- Partition `C0` at height `k`!
  obtain ⟨as_le, as_gt, hperm, hle, hgt, ⟨C⟩⟩ := finiteGoodChain_partition red k as C0
  -- Every `lam ∈ S` MUST appear in `as_le`!
  have hS_in_le : ∀ lam ∈ S, lam.val ∈ as_le := by
    intro lam hlam
    -- Find the smallest stage `i` of `C` with `u lam hlam ∈ C.stage (i + 1)`.
    have hmem_last : u lam hlam ∈ C.stage (Fin.last (as_le ++ as_gt).length) := by
      rw [C.top]; exact hN lam hlam
    have hex_i : ∃ i : ℕ, ∃ hi : i < (as_le ++ as_gt).length,
        u lam hlam ∈ C.stage ⟨i + 1, Nat.succ_lt_succ hi⟩ := by
      have hpos : 0 < (as_le ++ as_gt).length := by
        by_contra h0
        have hlen0 : (as_le ++ as_gt).length = 0 := Nat.eq_zero_of_not_pos h0
        have hlast0 : Fin.last (as_le ++ as_gt).length = 0 := Fin.ext hlen0
        rw [hlast0, C.zero, Submodule.mem_bot] at hmem_last
        exact hu_ne lam hlam hmem_last
      refine ⟨(as_le ++ as_gt).length - 1, Nat.sub_lt hpos Nat.one_pos, ?_⟩
      convert hmem_last using 2
      exact Fin.ext (Nat.sub_add_cancel hpos)
    let i := Nat.find hex_i
    have hi_spec := Nat.find_spec hex_i
    have hi_lt : i < (as_le ++ as_gt).length := hi_spec.1
    have hi_not : u lam hlam ∉ C.stage ⟨i, Nat.lt_succ_of_lt hi_lt⟩ := by
      by_cases hi0 : i = 0
      · have hfin0 : (⟨i, Nat.lt_succ_of_lt hi_lt⟩ : Fin ((as_le ++ as_gt).length + 1)) = 0 :=
          Fin.ext hi0
        rw [hfin0, C.zero, Submodule.mem_bot]
        exact hu_ne lam hlam
      · intro hm
        have hpos : 0 < i := Nat.pos_of_ne_zero hi0
        have hj_lt : i - 1 < Nat.find hex_i := Nat.sub_lt hpos Nat.one_pos
        refine Nat.find_min hex_i hj_lt ⟨by omega, ?_⟩
        convert hm using 2
        exact Fin.ext (Nat.sub_add_cancel hpos)
    let idx : Fin (as_le ++ as_gt).length := ⟨i, hi_lt⟩
    obtain ⟨p, _, hp_k, hp_e⟩ := C.quot idx
    let x : C.stage idx.succ := ⟨u lam hlam, hi_spec.2⟩
    have hpx_ne : p x ≠ 0 := fun h0 => hi_not ((hp_k x).mp h0)
    have hpx_hi : d.weights.Highest (inducedAct d.weights ((as_le ++ as_gt).get idx)) lam.val (p x) := by
      refine ⟨fun t ht => ?_, fun g hg => ?_⟩
      · have hact : X_R.act t (u lam hlam) = d.weights.χ lam.val t • u lam hlam := by
          rw [← X_R.act_rep]; exact (d.weights.mem_eig _).mp (hu_hi lam hlam).1 t ht
        rw [← hp_e t x]
        have hsub : (⟨X_R.act t x.val, C.stable _ t _ x.property⟩ : C.stage idx.succ) =
            d.weights.χ lam.val t • x := Subtype.ext hact
        rw [hsub, map_smul]
      · have hact : X_R.act g (u lam hlam) = u lam hlam := by
          rw [← X_R.act_rep]; exact (hu_hi lam hlam).2 g hg
        rw [← hp_e g x]
        have hsub : (⟨X_R.act g x.val, C.stable _ g _ x.property⟩ : C.stage idx.succ) = x :=
          Subtype.ext hact
        rw [hsub]
    have heq_a : lam.val = (as_le ++ as_gt).get idx := nabla_highest_weight_eq red d hpx_hi hpx_ne
    have hmem_app : lam.val ∈ as_le ++ as_gt := heq_a ▸ List.get_mem _ idx
    rw [List.mem_append] at hmem_app
    exact hmem_app.resolve_right (fun hgt_mem => (hgt _ hgt_mem).not_ge (hS_ht lam hlam))
  -- Intermediate stage `M_le := C.stage ⟨as_le.length, _⟩` lies inside `d.W X_R.rep k`!
  let i_cut : Fin ((as_le ++ as_gt).length + 1) := ⟨as_le.length, by simp⟩
  let M_le : Submodule K R := C.stage i_cut
  have hM_le_sub : M_le ≤ d.W X_R.rep k := by
    apply d.W_maximal X_R.rep (fun g x hx => by rw [X_R.act_rep]; exact C.stable i_cut g x hx)
    -- Prove by induction on `m ≤ as_le.length` that every nonzero weight in `C.stage m` has height `≤ k`.
    suffices ∀ (m : ℕ) (hm : m ≤ as_le.length) (μ : F.P) (x : R),
        x ∈ C.stage ⟨m, by simp; omega⟩ → x ∈ d.weight X_R.rep μ → x ≠ 0 → d.height μ ≤ k by
      exact this as_le.length le_rfl
    intro m
    induction m with
    | zero =>
      intro _ μ x hx _ hne
      rw [show (⟨0, by simp⟩ : Fin ((as_le ++ as_gt).length + 1)) = 0 from Fin.ext rfl,
        C.zero, Submodule.mem_bot] at hx
      exact absurd hx hne
    | succ m ih =>
      intro hm μ x hx hx_wt hne
      let idx : Fin (as_le ++ as_gt).length := ⟨m, by simp; omega⟩
      obtain ⟨p, _, hp_k, hp_e⟩ := C.quot idx
      by_cases hp0 : p ⟨x, hx⟩ = 0
      · exact ih (by omega) μ x ((hp_k ⟨x, hx⟩).mp hp0) hx_wt hne
      · have hpeig : p ⟨x, hx⟩ ∈ d.weights.eig (inducedAct d.weights ((as_le ++ as_gt).get idx)) μ := by
          intro t ht
          have hact : X_R.act t x = d.weights.χ μ t • x := by
            rw [← X_R.act_rep]; exact (d.weights.mem_eig _).mp hx_wt t ht
          rw [← hp_e t ⟨x, hx⟩]
          have hsub : (⟨X_R.act t x, C.stable _ t _ hx⟩ : C.stage idx.succ) =
              d.weights.χ μ t • ⟨x, hx⟩ := Subtype.ext hact
          rw [hsub, map_smul]
        have hle_step := nabla_weight_height_le red d hpeig hp0
        have hmem_le : (as_le ++ as_gt).get idx ∈ as_le := by
          simp only [List.get_eq_getElem, idx, List.getElem_append_left (by omega : m < as_le.length)]
          exact List.getElem_mem _
        exact hle_step.trans (hle _ hmem_le)
  -- Compute `finrank K M_le = (as_le.map (fun a => finrank K (d.nabla a))).sum`.
  have hfin_M_le : Module.Finite K M_le :=
    Module.Finite.of_injective (Submodule.inclusion hM_le_sub) (Submodule.inclusion_injective _)
  have hM_le_rank : ∀ (m : ℕ) (hm : m ≤ as_le.length),
      Module.finrank K (C.stage ⟨m, by simp; omega⟩) =
        ((as_le.take m).map fun a => Module.finrank K (d.nabla a)).sum := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [show (⟨0, by simp⟩ : Fin ((as_le ++ as_gt).length + 1)) = 0 from Fin.ext rfl,
        C.zero, finrank_bot, List.take_zero, List.map_nil, List.sum_nil]
    | succ m ih =>
      intro hm
      let idx : Fin (as_le ++ as_gt).length := ⟨m, by simp; omega⟩
      obtain ⟨p, hp_s, hp_k, _⟩ := C.quot idx
      have hsub_le : C.stage idx.succ ≤ M_le := C.mono (show idx.succ ≤ i_cut from hm)
      let : Module.Finite K (C.stage idx.succ) :=
        Module.Finite.of_injective (Submodule.inclusion hsub_le) (Submodule.inclusion_injective _)
      have hrn := LinearMap.finrank_range_add_finrank_ker p
      rw [LinearMap.range_eq_top.mpr hp_s, finrank_top] at hrn
      have hker_iso : LinearMap.ker p ≃ₗ[K] C.stage idx.castSucc :=
        LinearEquiv.ofBijective
          { toFun := fun x => ⟨x.val.val, (hp_k x.val).mp x.property⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          ⟨fun x y h => Subtype.ext (Subtype.ext (by
            have h' : (⟨x.val.val, (hp_k x.val).mp x.property⟩ : C.stage idx.castSucc) =
                ⟨y.val.val, (hp_k y.val).mp y.property⟩ := h
            exact congrArg (fun z : C.stage idx.castSucc => z.val) h')),
           fun y => ⟨⟨⟨y.val, C.mono (Nat.le_succ m) y.property⟩, (hp_k _).mpr y.property⟩, rfl⟩⟩
      have hih : Module.finrank K (C.stage idx.castSucc) =
          ((as_le.take m).map fun a => Module.finrank K (d.nabla a)).sum := ih (by omega)
      rw [hker_iso.finrank_eq, hih] at hrn
      have htake : as_le.take (m + 1) = as_le.take m ++ [(as_le ++ as_gt).get idx] := by
        have hlt_m : m < as_le.length := by omega
        rw [List.take_succ_eq_append_getElem hlt_m]
        simp [idx, List.get_eq_getElem, List.getElem_append_left hlt_m]
      rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      rw [add_comm ((as_le.take m).map _).sum]
      exact hrn.symm
  have hrank_cut : Module.finrank K M_le = (as_le.map fun a => Module.finrank K (d.nabla a)).sum := by
    have h := hM_le_rank as_le.length le_rfl
    rwa [List.take_length] at h
  -- Sum over `S` is `≤` sum over `as_le.toFinset` `≤` `(as_le.map ...).sum = finrank M_le ≤ finrank W_k`!
  have hS_sub_fin : S.image Subtype.val ⊆ as_le.toFinset := by
    intro a ha
    obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (hS_in_le lam hlam)
  have hdedup_le : ∀ l : List F.P,
      ∑ a ∈ l.toFinset, Module.finrank K (d.nabla a) ≤
        (l.map fun a => Module.finrank K (d.nabla a)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t iht =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases ha : a ∈ t.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        exact iht.trans (Nat.le_add_left _ _)
      · rw [Finset.sum_insert ha]
        exact Nat.add_le_add_left iht _
  calc ∑ lam ∈ S, Module.finrank K (d.nabla lam.val)
      = ∑ a ∈ S.image Subtype.val, Module.finrank K (d.nabla a) :=
        (Finset.sum_image (f := fun a => Module.finrank K (d.nabla a))
          (fun _ _ _ _ h => Subtype.ext h)).symm
    _ ≤ ∑ a ∈ as_le.toFinset, Module.finrank K (d.nabla a) :=
        Finset.sum_le_sum_of_subset hS_sub_fin
    _ ≤ (as_le.map fun a => Module.finrank K (d.nabla a)).sum := hdedup_le as_le
    _ = Module.finrank K M_le := hrank_cut.symm
    _ ≤ Module.finrank K (d.W X_R.rep k) := Submodule.finrank_mono hM_le_sub

/-! #### 3.5 Modular Assembly & Main Unconditional Discharge Theorem for Condition (5) -/

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Any `G.Point K`-equivariant `K`-algebra hom `φ : B₁ →ₐ[K] B₂` maps `d.W X₁.rep m` into `d.W X₂.rep m`. -/
private theorem algHom_maps_W {F : G.Flag} (d : F.Data)
    {B₁ B₂ : Type} [CommRing B₁] [Algebra K B₁] [CommRing B₂] [Algebra K B₂]
    (X₁ : G.AlgebraAction B₁) (X₂ : G.AlgebraAction B₂) (φ : B₁ →ₐ[K] B₂)
    (hφ : ∀ (g : G.Point K) (x : B₁), φ (X₁.act g x) = X₂.act g (φ x))
    (m : ℤ) {x : B₁} (hx : x ∈ d.W X₁.rep m) : φ x ∈ d.W X₂.rep m := by
  have hφ_eig : ∀ (μ : F.P) (y : B₁), y ∈ d.weight X₁.rep μ → φ y ∈ d.weight X₂.rep μ := by
    intro μ y hy t ht
    rw [X₂.act_rep, ← hφ, ← X₁.act_rep, (d.weights.mem_eig _).mp hy t ht, map_smul]
  intro g μ hμ
  change m < d.height μ at hμ
  rw [X₂.act_rep, ← hφ, ← X₁.act_rep]
  let y := X₁.rep.onPoints g x
  have hsum : φ y = ∑ ν ∈ (d.split X₁.rep).support y, φ ((d.split X₁.rep).proj ν y) := by
    conv_lhs => rw [← (d.split X₁.rep).sum_proj y, map_sum]
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_cases hν : m < d.height ν
  · rw [hx g ν hν, map_zero, map_zero]
  · exact (d.split X₂.rep).proj_other (fun heq => by subst heq; exact hν hμ)
      (hφ_eig ν _ ((d.split X₁.rep).weight_proj ν y))

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Any `G.Point K`-equivariant `K`-algebra equivalence induces a `K`-linear equivalence on `d.W`. -/
private theorem W_equiv_of_algEquiv {F : G.Flag} (d : F.Data)
    {B₁ B₂ : Type} [CommRing B₁] [Algebra K B₁] [CommRing B₂] [Algebra K B₂]
    (X₁ : G.AlgebraAction B₁) (X₂ : G.AlgebraAction B₂) (e : B₁ ≃ₐ[K] B₂)
    (he : ∀ (g : G.Point K) (x : B₁), e (X₁.act g x) = X₂.act g (e x)) (m : ℤ) :
    Nonempty (d.W X₁.rep m ≃ₗ[K] d.W X₂.rep m) := by
  have he_symm : ∀ (g : G.Point K) (z : B₂), e.symm (X₂.act g z) = X₁.act g (e.symm z) := by
    intro g z; apply e.injective
    rw [AlgEquiv.apply_symm_apply, he, AlgEquiv.apply_symm_apply]
  have he_W : ∀ x : B₁, x ∈ d.W X₁.rep m ↔ e x ∈ d.W X₂.rep m := fun x =>
    ⟨algHom_maps_W d X₁ X₂ e.toAlgHom he m, fun hx => by
      have h := algHom_maps_W d X₂ X₁ e.symm.toAlgHom he_symm m hx
      rwa [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h⟩
  exact ⟨LinearEquiv.ofBijective
    { toFun := fun x => ⟨e x.val, (he_W x.val).mp x.property⟩
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul e c x.val) }
    ⟨fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val hxy)),
     fun z => ⟨⟨e.symm z.val, (he_W (e.symm z.val)).mpr (by
       rw [AlgEquiv.apply_symm_apply]; exact z.property)⟩,
       Subtype.ext (e.apply_symm_apply z.val)⟩⟩⟩

/-- Extract `n` linearly independent elements of a field extension `f : E →+* F` of rank `n`
without exposing `FractionRing` internals to typeclass synthesis. -/
private theorem exists_fin_linearIndependent_of_rank_eq {E F : Type*} [Field E] [Field F]
    (f : E →+* F) {n : ℕ} (hn : 0 < n) (hrk : Degree.rank f = n) :
    ∃ b : Fin n → F, ∀ c : Fin n → E, (∑ i, f (c i) * b i) = 0 → ∀ i, c i = 0 := by
  let := f.toAlgebra
  have hfin : Module.finrank E F = n := hrk
  have hpos : 0 < Module.finrank E F := by rw [hfin]; exact hn
  let : Module.Finite E F := Module.finite_of_finrank_pos hpos
  let b := (Module.finBasis E F).reindex (finCongr hfin)
  refine ⟨fun i => b i, fun c hsum => ?_⟩
  exact Fintype.linearIndependent_iff.mp b.linearIndependent c hsum

/-- Embed any integral birational `G`-equivariant domain extension `ι : G.Cone →ₐ[K] R`
`G`-equivariantly and injectively into `R_X = (G.coneAction red.smooth).reducedRight (coneEval rc.X _)`. -/
private theorem coneOrNorm_embed_reducedRight (red : G.Reductive) {F : G.Flag} {d : F.Data}
    {rc : d.CascadeParameters} {hn_rc : rc.n ^ 2 = 1} {hX_rsq : G.rsq rc.X = 0}
    (o : d.OrbitOnExt red rc.n hn_rc rc.X hX_rsq)
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (X_R : G.AlgebraAction R) (ι : G.Cone →ₐ[K] R)
    (hι_inj : Function.Injective ι)
    (hι_eq : (G.coneAction red.smooth).Equivariant X_R ι)
    (hbir : ∀ r : R, ∃ a b : G.Cone, b ≠ 0 ∧ r * ι b = ι a)
    (hint : ∀ r : R, letI := ι.toAlgebra; IsIntegral G.Cone r) :
    let y := coneEval rc.X hX_rsq
    let X_C := G.coneAction red.smooth
    let R_X := X_C.reducedRight y
    let X_RX := X_C.coverAction y red.smooth
    ∃ j : R →ₐ[K] R_X,
      j.comp ι = o.lie.upper ∧
      Function.Injective j ∧
      ∀ (g : G.Point K) (r : R), j (X_R.act g r) = X_RX.act g (j r) := by
  classical
  intro y X_C R_X X_RX
  let := red.domain
  let := red.normal
  let : IsDomain G.Cone := o.lie.domain
  let : IsDomain R_X := Subalgebra.isDomain R_X
  let : IsIntegrallyClosed R_X := by
    let := G.rightInvariants_normal (X_C.stabilizer y)
    exact IsIntegrallyClosed.of_equiv (Subalgebra.equivOfEq _ _ o.lie.right_eq.symm).toRingEquiv
  let L := FractionRing R_X
  let φ_C : G.Cone →ₐ[K] L := (IsScalarTower.toAlgHom K R_X L).comp o.lie.upper
  have hφ_C_inj : Function.Injective φ_C :=
    (IsFractionRing.injective R_X L).comp o.lie.upper_injective
  choose num den hden hfrac using hbir
  let toL : R → L := fun r => φ_C (num r) * (φ_C (den r))⁻¹
  have htoL_eq : ∀ r a b, b ≠ 0 → r * ι b = ι a → toL r = φ_C a * (φ_C b)⁻¹ := by
    intro r a b hb hr
    have hbnz : φ_C b ≠ 0 := fun h => hb (hφ_C_inj (h.trans (map_zero φ_C).symm))
    have hdnz : φ_C (den r) ≠ 0 := fun h => hden r (hφ_C_inj (h.trans (map_zero φ_C).symm))
    have hcross : num r * b = a * den r := hι_inj (by
      rw [map_mul, map_mul, ← hfrac r, ← hr]; ring)
    have hcrossL : φ_C (num r) * φ_C b = φ_C a * φ_C (den r) := by
      rw [← map_mul, hcross, map_mul]
    dsimp only [toL]
    rw [mul_inv_eq_iff_eq_mul₀ hdnz, mul_right_comm, eq_mul_inv_iff_mul_eq₀ hbnz]
    exact hcrossL
  have htoL_ι : ∀ c : G.Cone, toL (ι c) = φ_C c := fun c => by
    rw [htoL_eq (ι c) c 1 one_ne_zero (by rw [map_one, mul_one]), map_one, inv_one, mul_one]
  let jL : R →ₐ[K] L :=
    { toFun := toL
      map_one' := by rw [← map_one ι, htoL_ι, map_one]
      map_mul' := fun r₁ r₂ => by
        have hmul : (r₁ * r₂) * ι (den r₁ * den r₂) = ι (num r₁ * num r₂) := by
          rw [map_mul, map_mul]
          calc r₁ * r₂ * (ι (den r₁) * ι (den r₂))
              = (r₁ * ι (den r₁)) * (r₂ * ι (den r₂)) := by ring
            _ = ι (num r₁) * ι (num r₂) := by rw [hfrac r₁, hfrac r₂]
        rw [htoL_eq (r₁ * r₂) _ _ (mul_ne_zero (hden r₁) (hden r₂)) hmul,
          map_mul, map_mul, mul_inv]
        dsimp only [toL]; ring
      map_zero' := by rw [← map_zero ι, htoL_ι, map_zero]
      map_add' := fun r₁ r₂ => by
        have hadd : (r₁ + r₂) * ι (den r₁ * den r₂) = ι (num r₁ * den r₂ + num r₂ * den r₁) := by
          rw [map_mul, map_add, map_mul, map_mul]
          calc (r₁ + r₂) * (ι (den r₁) * ι (den r₂))
              = (r₁ * ι (den r₁)) * ι (den r₂) + (r₂ * ι (den r₂)) * ι (den r₁) := by ring
            _ = ι (num r₁) * ι (den r₂) + ι (num r₂) * ι (den r₁) := by rw [hfrac r₁, hfrac r₂]
        have hd1 : φ_C (den r₁) ≠ 0 := fun h => hden r₁ (hφ_C_inj (h.trans (map_zero φ_C).symm))
        have hd2 : φ_C (den r₂) ≠ 0 := fun h => hden r₂ (hφ_C_inj (h.trans (map_zero φ_C).symm))
        rw [htoL_eq (r₁ + r₂) _ _ (mul_ne_zero (hden r₁) (hden r₂)) hadd]
        dsimp only [toL]
        rw [map_add, map_mul, map_mul, map_mul]
        field_simp [hd1, hd2]
      commutes' := fun k => by rw [← ι.commutes k, htoL_ι, φ_C.commutes k] }
  have hjL_in_RX : ∀ r : R, ∃ x : R_X, algebraMap R_X L x = jL r := by
    intro r
    have hint_r : letI := ι.toAlgebra; IsIntegral G.Cone r := hint r
    let := ι.toAlgebra
    obtain ⟨P, hP_monic, hP_eval⟩ := hint_r
    have hintL : IsIntegral R_X (jL r) := by
      refine ⟨P.map o.lie.upper.toRingHom, hP_monic.map _, ?_⟩
      change Polynomial.eval₂ (algebraMap R_X L) (jL r) (P.map o.lie.upper.toRingHom) = 0
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap R_X L).comp o.lie.upper.toRingHom =
          jL.toRingHom.comp ι.toRingHom := RingHom.ext fun c => (htoL_ι c).symm
      rw [hcomp]
      change Polynomial.eval₂ (jL.toRingHom.comp ι.toRingHom) (jL.toRingHom r) P = 0
      rw [← Polynomial.hom_eval₂ P ι.toRingHom jL.toRingHom r]
      change jL (Polynomial.eval₂ ι.toRingHom r P) = 0
      change Polynomial.eval₂ ι.toRingHom r P = 0 at hP_eval
      rw [hP_eval, map_zero]
    exact IsIntegrallyClosed.isIntegral_iff.mp hintL
  choose jFun hjFun using hjL_in_RX
  let j : R →ₐ[K] R_X :=
    { toFun := jFun
      map_one' := IsFractionRing.injective R_X L (by rw [hjFun 1, map_one, map_one])
      map_mul' := fun x y => IsFractionRing.injective R_X L (by
        rw [hjFun (x * y), map_mul, map_mul, hjFun x, hjFun y])
      map_zero' := IsFractionRing.injective R_X L (by rw [hjFun 0, map_zero, map_zero])
      map_add' := fun x y => IsFractionRing.injective R_X L (by
        rw [hjFun (x + y), map_add, map_add, hjFun x, hjFun y])
      commutes' := fun k => IsFractionRing.injective R_X L (by
        rw [hjFun (algebraMap K R k), jL.commutes, ← IsScalarTower.algebraMap_apply K R_X L]) }
  have hj_comp_ι : j.comp ι = o.lie.upper := by
    apply AlgHom.ext; intro c
    exact IsFractionRing.injective R_X L (by
      rw [AlgHom.comp_apply]
      exact (hjFun (ι c)).trans (htoL_ι c))
  have hj_inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hrab := hfrac r
    have ha0 : o.lie.upper (num r) = 0 := by
      rw [← hj_comp_ι, AlgHom.comp_apply, ← hrab, map_mul, hr, zero_mul]
    have ha : num r = 0 := o.lie.upper_injective (ha0.trans (map_zero _).symm)
    rw [ha, map_zero] at hrab
    have hιb : ι (den r) ≠ 0 := fun h => hden r (hι_inj (h.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hrab).resolve_right hιb
  have hj_act : ∀ (g : G.Point K) (r : R), j (X_R.act g r) = X_RX.act g (j r) := by
    intro g r
    have hrab := hfrac r
    have hact_c : ∀ c : G.Cone, j (X_R.act g (ι c)) = X_RX.act g (j (ι c)) := fun c => by
      have h1 : X_R.act g (ι c) = ι (X_C.act g c) := AlgebraAction.Equivariant.on_act hι_eq g c
      have h2 : X_RX.act g (o.lie.upper c) = o.lie.upper (X_C.act g c) :=
        AlgebraAction.Equivariant.on_act (o.lie.upper_equivariant red.smooth) g c
      rw [h1]
      change (j.comp ι) (X_C.act g c) = X_RX.act g ((j.comp ι) c)
      rw [hj_comp_ι, h2]
    have hmul : j (X_R.act g r) * X_RX.act g (j (ι (den r))) =
        X_RX.act g (j r) * X_RX.act g (j (ι (den r))) := by
      calc j (X_R.act g r) * X_RX.act g (j (ι (den r)))
          = j (X_R.act g r) * j (X_R.act g (ι (den r))) := by rw [hact_c]
        _ = j (X_R.act g (r * ι (den r))) := by rw [← map_mul, ← map_mul]
        _ = j (X_R.act g (ι (num r))) := by rw [hrab]
        _ = X_RX.act g (j (ι (num r))) := hact_c (num r)
        _ = X_RX.act g (j (r * ι (den r))) := by rw [hrab]
        _ = X_RX.act g (j r) * X_RX.act g (j (ι (den r))) := by rw [map_mul, map_mul]
    have hnz : X_RX.act g (j (ι (den r))) ≠ 0 := by
      intro h0
      have h1 := congrArg (X_RX.act g⁻¹) h0
      have hcomp_id : X_RX.act g⁻¹ (X_RX.act g (j (ι (den r)))) = j (ι (den r)) := by
        rw [← AlgHom.comp_apply, ← AlgebraAction.act_mul, inv_mul_cancel,
          AlgebraAction.act_one, AlgHom.id_apply]
      rw [hcomp_id, map_zero] at h1
      have h0' : j (ι (den r)) = j (ι 0) := by rw [map_zero, map_zero]; exact h1
      exact hden r (hι_inj (hj_inj h0'))
    exact mul_right_cancel₀ hnz hmul
  exact ⟨j, hj_comp_ι, hj_inj, hj_act⟩

/-- `o.lie.squareRoot red.smooth` intertwines `G.extUntwist red.smooth` and `coverAction` on `G.Point K`. -/
private theorem coneOrNorm_squareRoot_act (red : G.Reductive) {F : G.Flag} {d : F.Data}
    {rc : d.CascadeParameters} {hn_rc : rc.n ^ 2 = 1} {hX_rsq : G.rsq rc.X = 0}
    (o : d.OrbitOnExt red rc.n hn_rc rc.X hX_rsq)
    (g : G.Point K) (x : Untwist K G.FirstExt) :
    o.lie.squareRoot red.smooth ((G.extUntwist red.smooth).act g x) =
      ((G.coneAction red.smooth).coverAction (coneEval rc.X hX_rsq) red.smooth).act g
        (o.lie.squareRoot red.smooth x) := by
  let y := coneEval rc.X hX_rsq
  let X_C := G.coneAction red.smooth
  let X_RX := X_C.coverAction y red.smooth
  obtain ⟨X₁, hX₁_eq, hX₁_iso⟩ := red.extEvaluation_rational
  have hext_eq : G.extAction.Equivariant X_C
      (X_C.firstInvariants.val.comp red.extEvaluation.toAlgHom) := fun {S} _ _ p g' => by
    rw [← AlgHom.comp_assoc, hX₁_eq p g']
    exact hX₁_iso.forward (p.comp X_C.firstInvariants.val) g'
  apply Subtype.ext
  have hcov : (X_RX.act g (o.lie.squareRoot red.smooth x)).val =
      G.regularL g (o.lie.squareRoot red.smooth x).val := by
    have h1 : (X_RX.act g (o.lie.squareRoot red.smooth x)).val =
        G.leftRegular.act g (o.lie.squareRoot red.smooth x).val :=
      (AlgebraAction.Equivariant.on_act (X_C.cover_inclusion y red.smooth) g _).symm
    rw [h1, ← AlgebraAction.act_rep, G.leftRegular_points]
  rw [hcov]
  exact X_C.orbitRoot_act y red.extEvaluation.toAlgHom red.smooth G.extAction
    ((G.extAction.frobenius_factor_iff red.smooth).mpr (G.extAction_frobenius red.smooth))
    hext_eq g x

/-- Height filtration sizes on `R_X = reducedRight (coneEval rc.X _)` match `hex.size m`
via `o.lie.squareRoot red.smooth` and `(d.weights_and_degrees red).cohomological`. -/
private theorem coneOrNorm_W_RX_size (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (hex : d.Expansion) (fin : d.FiniteSections)
    {rc : d.CascadeParameters} {hn_rc : rc.n ^ 2 = 1} {hX_rsq : G.rsq rc.X = 0}
    (o : d.OrbitOnExt red rc.n hn_rc rc.X hX_rsq) (m : ℤ) :
    Module.Finite K (d.W ((G.coneAction red.smooth).coverAction (coneEval rc.X hX_rsq) red.smooth).rep m) ∧
    Module.finrank K (d.W ((G.coneAction red.smooth).coverAction (coneEval rc.X hX_rsq) red.smooth).rep m) =
      hex.size m := by
  obtain ⟨eH, _, _, _, _, _, _, _⟩ := (d.weights_and_degrees red).cohomological
  obtain ⟨hfin_ext, hrk_ext⟩ := eH.height_size hex fin m
  obtain ⟨isoW⟩ := W_equiv_of_algEquiv d (G.extUntwist red.smooth)
    ((G.coneAction red.smooth).coverAction (coneEval rc.X hX_rsq) red.smooth)
    (o.lie.squareRoot red.smooth) (coneOrNorm_squareRoot_act red o) m
  exact ⟨Module.Finite.of_injective isoW.symm.toLinearMap isoW.symm.injective,
    isoW.finrank_eq.symm.trans hrk_ext⟩

/-- Left height-growth bound from `[Frac R_X : Frac R] = 2 ^ d.f`. -/
private theorem coneOrNorm_left_bound (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (hex : d.Expansion) (fin : d.FiniteSections)
    {rc : d.CascadeParameters} {hn_rc : rc.n ^ 2 = 1} {hX_rsq : G.rsq rc.X = 0}
    (o : d.OrbitOnExt red rc.n hn_rc rc.X hX_rsq)
    (hconc_lie : o.lie.Conclusions red d.f)
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (X_R : G.AlgebraAction R) (ι : G.Cone →ₐ[K] R)
    (hι_inj : Function.Injective ι)
    (hbir : ∀ r : R, ∃ a b : G.Cone, b ≠ 0 ∧ r * ι b = ι a)
    (j : R →ₐ[K] (G.coneAction red.smooth).reducedRight (coneEval rc.X hX_rsq))
    (hj_comp_ι : j.comp ι = o.lie.upper)
    (hj_inj : Function.Injective j)
    (hj_act : ∀ (g : G.Point K) (r : R),
      j (X_R.act g r) = ((G.coneAction red.smooth).coverAction (coneEval rc.X hX_rsq) red.smooth).act g (j r)) :
    ∃ c₁ : ℕ, ∀ m : ℕ, 2 ^ d.f * Module.finrank K (d.W X_R.rep m) ≤ hex.size (m + c₁) := by
  classical
  let := red.domain
  let y := coneEval rc.X hX_rsq
  let X_C := G.coneAction red.smooth
  let R_X := X_C.reducedRight y
  let X_RX := X_C.coverAction y red.smooth
  let : IsDomain G.Cone := o.lie.domain
  let : IsDomain R_X := Subalgebra.isDomain R_X
  let L := FractionRing R_X
  let FC := FractionRing G.Cone
  let fMap : FC →+* L := Degree.fieldMap o.lie.upper.toRingHom o.lie.upper_injective
  obtain ⟨bL, hbL_indep⟩ := exists_fin_linearIndependent_of_rank_eq fMap (by positivity : 0 < 2 ^ d.f)
    hconc_lie.degree.fields.2.2.2.2
  have hclear : ∀ i : Fin (2 ^ d.f),
      ∃ (x : R_X) (c : G.Cone), c ≠ 0 ∧
        algebraMap R_X L x = fMap (algebraMap G.Cone FC c) * bL i := by
    intro i
    obtain ⟨⟨num_i, ⟨den_i, hden_i⟩⟩, hbi⟩ := IsLocalization.surj (nonZeroDivisors R_X) (bL i)
    have hden_ne : den_i ≠ 0 := nonZeroDivisors.ne_zero hden_i
    have hsq_mem : den_i.val ^ 2 ∈ (X_C.orbitAt y).range := by
      apply o.lie.chain.2.2.1
      change den_i.val ^ 2 ∈ (↑(X_C.pullOrbit y red.extEvaluation.toAlgHom).range : Set A)
      rw [o.lie.chain.2.1]
      exact ⟨den_i.val, den_i.property, rfl⟩
    obtain ⟨c, hc⟩ := (AlgHom.mem_range _).mp hsq_mem
    have hc_eq : o.lie.upper.toRingHom c = den_i ^ 2 := Subtype.ext hc
    have hc_ne : c ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hc_eq
      exact hden_ne (eq_zero_of_pow_eq_zero hc_eq.symm)
    refine ⟨den_i * num_i, c, hc_ne, ?_⟩
    rw [Degree.fieldMap_apply, hc_eq, map_mul, pow_two, map_mul, mul_assoc,
      mul_comm (algebraMap R_X L den_i) (bL i)]
    exact congrArg (algebraMap R_X L den_i * ·) hbi.symm
  choose w' cw hcw_ne hcw_eq using hclear
  have hw'_indep : ∀ (r : Fin (2 ^ d.f) → R), (∑ i, j (r i) * w' i) = 0 → ∀ i, r i = 0 := by
    intro r hsum
    choose nr dr hdr_ne hdr_eq using fun i => hbir (r i)
    let D : G.Cone := ∏ i : Fin (2 ^ d.f), dr i
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdr_ne i
    have hrD : ∀ i, ∃ a_i : G.Cone, r i * ι D = ι a_i := fun i => by
      let rest : G.Cone := ∏ k ∈ Finset.univ.erase i, dr k
      refine ⟨nr i * rest, ?_⟩
      have hD_split : D = dr i * rest := (Finset.mul_prod_erase Finset.univ dr (Finset.mem_univ i)).symm
      rw [hD_split, map_mul, map_mul, ← mul_assoc, hdr_eq i]
    choose a ha using hrD
    have hsum_a : (∑ i : Fin (2 ^ d.f), o.lie.upper (a i) * w' i) = 0 := by
      have h1 : o.lie.upper D * (∑ i, j (r i) * w' i) = 0 := by rw [hsum, mul_zero]
      rw [Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hjD : o.lie.upper D = j (ι D) := by rw [← hj_comp_ι]; rfl
      have hja : o.lie.upper (a i) = j (ι (a i)) := by rw [← hj_comp_ι]; rfl
      rw [← mul_assoc, hjD, mul_comm (j (ι D)), ← map_mul, ha i, ← hja]
    have hsum_L : (∑ i : Fin (2 ^ d.f), fMap (algebraMap G.Cone FC (a i * cw i)) * bL i) = 0 := by
      have h2 := congrArg (algebraMap R_X L) hsum_a
      rw [map_sum, map_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, map_mul, mul_assoc, ← hcw_eq i]
      change fMap (algebraMap G.Cone FC (a i)) * algebraMap R_X L (w' i) =
        algebraMap R_X L (o.lie.upper.toRingHom (a i)) * algebraMap R_X L (w' i)
      rw [Degree.fieldMap_apply]
    have hzero_coeff : ∀ i : Fin (2 ^ d.f), algebraMap G.Cone FC (a i * cw i) = 0 :=
      hbL_indep (fun i => algebraMap G.Cone FC (a i * cw i)) hsum_L
    intro i
    have ha0 : a i = 0 := by
      have hmul0 : a i * cw i = 0 :=
        IsFractionRing.injective G.Cone FC ((hzero_coeff i).trans (map_zero _).symm)
      exact (mul_eq_zero.mp hmul0).resolve_right (hcw_ne i)
    have hr0 : r i * ι D = 0 := by rw [ha i, ha0, map_zero]
    exact (mul_eq_zero.mp hr0).resolve_right (fun h => hD_ne (hι_inj (h.trans (map_zero _).symm)))
  have hex_c₁ : ∃ c₁ : ℕ, ∀ i : Fin (2 ^ d.f), w' i ∈ d.W X_RX.rep c₁ := by
    choose m_i hm_i using fun i : Fin (2 ^ d.f) => d.W_exhaustive X_RX.rep (w' i)
    let c₁ : ℕ := Finset.univ.sup fun i => (m_i i).toNat
    refine ⟨c₁, fun i => d.W_mono X_RX.rep ?_ (hm_i i)⟩
    have h1 : (m_i i).toNat ≤ c₁ := Finset.le_sup (f := fun k => (m_i k).toNat) (Finset.mem_univ i)
    omega
  obtain ⟨c₁, hc₁⟩ := hex_c₁
  refine ⟨c₁, fun m => ?_⟩
  have hRX_m := coneOrNorm_W_RX_size red hex fin o m
  have hRX_mc := coneOrNorm_W_RX_size red hex fin o ((m + c₁ : ℕ) : ℤ)
  let := hRX_m.1
  let := hRX_mc.1
  let jWm : d.W X_R.rep m →ₗ[K] d.W X_RX.rep m :=
    { toFun := fun x => ⟨j x.val, algHom_maps_W d X_R X_RX j hj_act m x.property⟩
      map_add' := fun x y => Subtype.ext (map_add j x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul j c x.val) }
  let : Module.Finite K (d.W X_R.rep m) :=
    Module.Finite.of_injective jWm (fun x y hxy => Subtype.ext (hj_inj (congrArg Subtype.val hxy)))
  let Φ_L : (Fin (2 ^ d.f) → d.W X_R.rep m) →ₗ[K] d.W X_RX.rep ((m + c₁ : ℕ) : ℤ) :=
    { toFun := fun f => ⟨∑ i, j (f i).val * w' i,
        Submodule.sum_mem _ fun i _ => by
          have hm1 := d.W_mul X_RX (algHom_maps_W d X_R X_RX j hj_act m (f i).property) (hc₁ i)
          rwa [← Nat.cast_add] at hm1⟩
      map_add' := fun f₁ f₂ => Subtype.ext (by
        simp only [Pi.add_apply, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib])
      map_smul' := fun c f => Subtype.ext (by
        simp only [Pi.smul_apply, SetLike.val_smul, map_smul, smul_mul_assoc, Finset.smul_sum,
          RingHom.id_apply]) }
  have hΦ_L_inj : Function.Injective Φ_L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    funext i
    exact Subtype.ext (hw'_indep (fun k => (f k).val) (congrArg Subtype.val hf) i)
  have hrk := LinearMap.finrank_le_finrank_of_injective hΦ_L_inj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hRX_mc.2] at hrk
  simpa only [Nat.cast_add] using hrk

/-- **UNCONDITIONAL DISCHARGE OF `(5) ⇒ CascadeCorootsMod2Indep`** (`thm:exponential`,
`cohomology.tex` L2540–2549 & `prop:dual` L1945–1953): if `k[N]` or its normalization `k[N]^ν`
(any integral birational `G`-equivariant domain extension `R` of `k[N]`) admits a genuine
`d.GoodFiltration`, then `CascadeCorootsMod2Indep red` holds unconditionally! -/
theorem coneOrNormGoodFilt_implies_cascadeCorootsMod2Indep (red : G.Reductive) :
    ConeOrNormHasGoodFiltration red → CascadeCorootsMod2Indep red := by
  classical
  rintro ⟨R, _, _, _, X_R, ι, hι_inj, hι_eq, hbir, hint, hgood⟩ F d
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, _⟩ := rc.extend red
  have hex : d.Expansion := hs.lattice hrank.central
  have hw : d.InvolutiveLongest := (hs.longestRepresentative hrank.central).involutive
  have ho : d.Opposes := hs.opposition hrank.central
  have fin : d.FiniteSections := (d.both red).2.character.finite_sections
  obtain ⟨hn_rc, hX_rsq, o, _, _, hconc_lie⟩ := (d.degrees red).both rc (rc.negative red)
  obtain ⟨J⟩ := hgood F d
  obtain ⟨j, hj_comp_ι, hj_inj, hj_act⟩ :=
    coneOrNorm_embed_reducedRight red o X_R ι hι_inj hι_eq hbir hint
  -- Finite-dimensionality and upper bound `finrank (W_m R) ≤ hex.size m`.
  have hW_R_fin : ∀ m : ℤ, Module.Finite K (d.W X_R.rep m) ∧
      Module.finrank K (d.W X_R.rep m) ≤ hex.size m := by
    intro m
    have hRX := coneOrNorm_W_RX_size red hex fin o m
    let := hRX.1
    let X_RX := (G.coneAction red.smooth).coverAction (coneEval rc.X hX_rsq) red.smooth
    let jW : d.W X_R.rep m →ₗ[K] d.W X_RX.rep m :=
      { toFun := fun x => ⟨j x.val, algHom_maps_W d X_R X_RX j hj_act m x.property⟩
        map_add' := fun x y => Subtype.ext (map_add j x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul j c x.val) }
    have hjW_inj : Function.Injective jW := fun x y hxy =>
      Subtype.ext (hj_inj (congrArg Subtype.val hxy))
    exact ⟨Module.Finite.of_injective jW hjW_inj,
      (LinearMap.finrank_le_finrank_of_injective hjW_inj).trans hRX.2.le⟩
  -- Left bound (`2 ^ d.f * finrank (W_m R) ≤ hex.size (m + c₁)`).
  obtain ⟨c₁, hc₁⟩ := coneOrNorm_left_bound red hex fin o hconc_lie X_R ι hι_inj hbir j hj_comp_ι hj_inj hj_act
  -- Right bound (`hex.size m ≤ q * finrank (W_{m + c₂} R)`).
  let K_span : Submodule ℤ F.P := Submodule.span ℤ (d.cascade : Set F.P)
  let K_in_Γ : Submodule ℤ d.Γ := K_span.comap d.Γ.subtype
  let a_add : ℕ := Module.finrank (ZMod 2) (LinearMap.ker (d.orbitPsi (ZMod 2)))
  obtain ⟨hidx_mul, hfin_quot, hq_pos, ha_iff⟩ := cascade_lattice_index_decomposition hex hw
  let q := Nat.card (d.Γ ⧸ K_in_Γ)
  let := Fintype.ofFinite (d.Γ ⧸ K_in_Γ)
  have hright_bound : ∃ c₂ : ℕ, ∀ m : ℕ,
      hex.size m ≤ q * Module.finrank K (d.W X_R.rep ((m + c₂ : ℕ) : ℤ)) := by
    let ρ_reg : d.Λ := d.regularWeight hs.support.signed ho
    have hshift_exists : ∀ C : d.Γ ⧸ K_in_Γ, ∃ μ : d.Λ,
        ∀ lam : d.Λ, Submodule.Quotient.mk (⟨lam.val, (d.mem_Γ _).mpr ((d.mem_Λ _).mp lam.property).1⟩ : d.Γ) = C →
          (lam + μ).val ∈ Highest.Λ_K d := by
      intro C
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K_in_Γ C
      let M : ℕ := d.roots.sup fun α => (Lattice.pair x.val (d.coroot α)).toNat
      let μ_val : F.P := -x.val + (2 * (M : ℤ)) • ρ_reg.val
      have hμ_Γ : μ_val ∈ d.Γ :=
        d.Γ.add_mem (d.Γ.neg_mem x.property)
          (d.Γ.smul_mem _ ((d.mem_Γ _).mpr ((d.mem_Λ _).mp ρ_reg.property).1))
      have hμ_dom : d.Dominant μ_val := by
        intro α hα
        dsimp only [μ_val]
        rw [add_pair, neg_pair, smul_pair]
        have hpos_ρ : 1 ≤ Lattice.pair ρ_reg.val (d.coroot α) :=
          d.regularWeight_pos hs.support.signed ho ⟨α, hα⟩
        have hle_M : Lattice.pair x.val (d.coroot α) ≤ (M : ℤ) := by
          have h1 : (Lattice.pair x.val (d.coroot α)).toNat ≤ M :=
            Finset.le_sup (f := fun β => (Lattice.pair x.val (d.coroot β)).toNat) hα
          omega
        nlinarith
      let μ : d.Λ := ⟨μ_val, (d.mem_Λ _).mpr ⟨(d.mem_Γ _).mp hμ_Γ, hμ_dom⟩⟩
      refine ⟨μ, fun lam hlamC => ?_⟩
      refine ⟨((d.mem_Λ _).mp (lam + μ).property).2, ?_⟩
      have hdiff : lam.val - x.val ∈ K_span := (Submodule.Quotient.eq K_in_Γ).mp hlamC
      have h2ρ : (2 : ℤ) • ρ_reg.val ∈ K_span := by
        have hρw : ρ_reg.val = -d.w₀ ρ_reg.val := ((d.mem_Λ _).mp ρ_reg.property).1
        have h1 : (2 : ℤ) • ρ_reg.val = ρ_reg.val - d.w₀ ρ_reg.val := by
          rw [two_smul, sub_eq_add_neg, ← hρw]
        rw [h1, hex ρ_reg.val]
        exact Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (Submodule.subset_span hγ)
      have heq : (lam + μ).val = (lam.val - x.val) + (M : ℤ) • ((2 : ℤ) • ρ_reg.val) := by
        change lam.val + (-x.val + (2 * (M : ℤ)) • ρ_reg.val) = _
        rw [smul_smul, mul_comm (M : ℤ) 2, sub_eq_add_neg, add_assoc]
      rw [heq]
      exact K_span.add_mem hdiff (K_span.smul_mem _ h2ρ)
    choose μ_C hμ_C using hshift_exists
    let c₂ : ℕ := Finset.univ.sup fun C : d.Γ ⧸ K_in_Γ => (d.height (μ_C C).val).toNat
    refine ⟨c₂, fun m => ?_⟩
    have hhi_in_R : ∀ lam : d.Λ, lam.val ∈ Highest.Λ_K d →
        ∃ u : R, u ≠ 0 ∧ d.weights.Highest X_R.rep.onPoints lam.val u := by
      intro lam hlamK
      let q_gen := Highest.qbuGenerator red F d rc ⟨lam.val, hlamK⟩
      let u : R := ι (G.polyD.restrict q_gen.val)
      have hu_ne : u ≠ 0 := by
        intro h0
        have hc0 : G.polyD.restrict q_gen.val = 0 := hι_inj (h0.trans (map_zero _).symm)
        have hat : G.model.atVector rc.X q_gen.val = 0 := by
          rw [← coneEval_poly rc.X hX_rsq q_gen.val, hc0, map_zero]
        exact one_ne_zero ((Highest.qbuGenerator_at_X red F d rc ⟨lam.val, hlamK⟩).symm.trans hat)
      have hwt := (Highest.mem_QBUWeight F d lam.val q_gen.val).mp
        (Highest.qbuGenerator_weight red F d rc ⟨lam.val, hlamK⟩)
      have hu_hi : d.weights.Highest X_R.rep.onPoints lam.val u := by
        have hcomp_act : ∀ g : G.Point K,
            X_R.act g u = ι (G.polyD.restrict (G.adjoint.act g q_gen.val)) := fun g => by
          dsimp only [u]
          rw [AlgebraAction.Equivariant.on_act hι_eq g,
            AlgebraAction.Equivariant.on_act (G.cone_equivariant red.smooth) g]
        refine ⟨?_, fun g hg => ?_⟩
        · rintro _ ⟨t, rfl⟩
          rw [X_R.act_rep, hcomp_act, hwt.2.2 t, map_smul, map_smul]
          change (character lam.val t : K) • u = F.T.χ lam.val (F.T.τ t) • u
          rw [F.T.χ_apply]
        · rw [X_R.act_rep, hcomp_act, hwt.2.1 g hg]
      exact ⟨u, hu_ne, hu_hi⟩
    let cosetOf (lam : d.Λ) : d.Γ ⧸ K_in_Γ :=
      Submodule.Quotient.mk ⟨lam.val, (d.mem_Γ _).mpr ((d.mem_Λ _).mp lam.property).1⟩
    have hsplit_sum : hex.size m =
        ∑ C : d.Γ ⧸ K_in_Γ, ∑ lam ∈ (hex.upto m).filter (fun lam => cosetOf lam = C),
          Module.finrank K (d.nabla lam.val) := by
      unfold Expansion.size
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hsplit_sum]
    have hcard_q : (Finset.univ : Finset (d.Γ ⧸ K_in_Γ)).card = q := by
      dsimp only [q]; rw [Nat.card_eq_fintype_card]; rfl
    calc ∑ C : d.Γ ⧸ K_in_Γ, ∑ lam ∈ (hex.upto m).filter (fun lam => cosetOf lam = C),
            Module.finrank K (d.nabla lam.val)
        ≤ ∑ _C : d.Γ ⧸ K_in_Γ, Module.finrank K (d.W X_R.rep ((m + c₂ : ℕ) : ℤ)) := by
          refine Finset.sum_le_sum fun C _ => ?_
          let S_C := (hex.upto m).filter (fun lam => cosetOf lam = C)
          let T_C := S_C.image (fun lam => lam + μ_C C)
          have hT_ht : ∀ ν ∈ T_C, d.height ν.val ≤ ((m + c₂ : ℕ) : ℤ) := by
            intro ν hν
            obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp hν
            have hlam_m : d.height lam.val ≤ m := hex.mem_upto.mp (Finset.mem_filter.mp hlam).1
            have hμ_nn : 0 ≤ d.height (μ_C C).val := d.height_nonneg (μ_C C)
            have hμ_le : (d.height (μ_C C).val).toNat ≤ c₂ :=
              Finset.le_sup (f := fun D : d.Γ ⧸ K_in_Γ => (d.height (μ_C D).val).toNat) (Finset.mem_univ C)
            change d.height (lam.val + (μ_C C).val) ≤ _
            rw [d.height_add]
            omega
          have hT_hi : ∀ ν ∈ T_C, ∃ u : R, u ≠ 0 ∧ d.weights.Highest X_R.rep.onPoints ν.val u := by
            intro ν hν
            obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp hν
            exact hhi_in_R (lam + μ_C C) (hμ_C C lam (Finset.mem_filter.mp hlam).2)
          calc ∑ lam ∈ S_C, Module.finrank K (d.nabla lam.val)
              ≤ ∑ lam ∈ S_C, Module.finrank K (d.nabla (lam + μ_C C).val) :=
                Finset.sum_le_sum fun lam _ => nabla_finrank_le_add red d fin lam (μ_C C)
            _ = ∑ ν ∈ T_C, Module.finrank K (d.nabla ν.val) :=
                (Finset.sum_image (f := fun ν : d.Λ => Module.finrank K (d.nabla ν.val))
                  (fun _ _ _ _ h => add_right_cancel h)).symm
            _ ≤ Module.finrank K (d.W X_R.rep ((m + c₂ : ℕ) : ℤ)) :=
                goodFiltration_height_lower_bound red d X_R J _ T_C hT_ht hT_hi (hW_R_fin _).1
      _ = q * Module.finrank K (d.W X_R.rep ((m + c₂ : ℕ) : ℤ)) := by
          rw [Finset.sum_const, hcard_q, smul_eq_mul]
  -- Combine left bound, right bound, and `poly_growth_forces_a_zero`!
  obtain ⟨c₂, hc₂⟩ := hright_bound
  obtain ⟨C, k, hpoly⟩ := cartan_height_poly_growth red d hex fin
  let fR : ℕ → ℕ := fun m => Module.finrank K (d.W X_R.rep m)
  have hfR_pos : 0 < fR 0 := by
    let := (hW_R_fin 0).1
    have h1 : (⟨1, d.W_one X_R⟩ : d.W X_R.rep 0) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
    let : Nontrivial (d.W X_R.rep 0) := ⟨_, 0, h1⟩
    exact Module.finrank_pos
  have hfR_poly : ∀ m : ℕ, fR m ≤ C * (m + 1) ^ k := fun m =>
    (hW_R_fin m).2.trans (hpoly m)
  let c := c₁ + c₂ + 1
  have hfR_step : ∀ m : ℕ, 0 ≤ m → 2 ^ a_add * fR m ≤ fR (m + 2 * c) := fun m _ => by
    have h1 : 2 ^ a_add * q * fR m ≤ q * fR (m + c₁ + c₂) := by
      calc 2 ^ a_add * q * fR m
          = 2 ^ d.f * fR m := by rw [hidx_mul]
        _ ≤ hex.size (m + c₁) := hc₁ m
        _ ≤ q * fR (m + c₁ + c₂) := hc₂ (m + c₁)
    have h2 : q * (2 ^ a_add * fR m) ≤ q * fR (m + c₁ + c₂) := by
      have : q * (2 ^ a_add * fR m) = 2 ^ a_add * q * fR m := by ring
      rwa [this]
    have h3 : 2 ^ a_add * fR m ≤ fR (m + c₁ + c₂) := Nat.le_of_mul_le_mul_left h2 hq_pos
    have hmono : fR (m + c₁ + c₂) ≤ fR (m + 2 * c) := by
      let := (hW_R_fin (m + 2 * c : ℕ)).1
      exact Submodule.finrank_mono (d.W_mono X_R.rep (by omega))
    exact h3.trans hmono
  have ha0 : a_add = 0 :=
    poly_growth_forces_a_zero fR a_add c C k 0 hfR_pos hfR_poly hfR_step
  exact ha_iff.mp ha0

end DischargeCondition5

/-! ## Section 4: Unconditional Root-Datum Equivalence & Exclusions for Condition (4) -/

section RootDatumCondition4

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- Dual action of `d.w₀` on the cocharacter lattice `F.Y = Fin F.rank → ℤ`, characterized by
`⟨a, dualW0 d y⟩ = ⟨d.w₀ a, y⟩` for all `a : F.P` and `y : F.Y`. -/
def dualW0 (d : F.Data) : F.Y →ₗ[ℤ] F.Y :=
  (LinearMap.toMatrix' d.w₀.toLinearMap).transpose.mulVecLin

theorem pair_dualW0 (d : F.Data) (a : F.P) (y : F.Y) :
    Lattice.pair a (dualW0 d y) = Lattice.pair (d.w₀ a) y := by
  let M := LinearMap.toMatrix' d.w₀.toLinearMap
  have hwa : d.w₀ a = M.mulVec a := (LinearMap.toMatrix'_mulVec d.w₀.toLinearMap a).symm
  rw [hwa]
  unfold Lattice.pair dualW0
  change ∑ j : Fin F.rank, a j * (M.transpose.mulVec y j) = ∑ i : Fin F.rank, (M.mulVec a i) * y i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Cocharacter span criterion (`Y⁻ = ℤ · K^∨`)**: every `w₀`-anti-fixed cocharacter lies in
the integral span of the cascade coroots. -/
def AntiFixedCocharEqCascadeSpan (d : F.Data) : Prop :=
  ∀ y : F.Y, dualW0 d y = -y → y ∈ Submodule.span ℤ (d.coroot '' (d.cascade : Set F.P))

/-- **Long-root cascade criterion**: every long root negated by `d.w₀` lies in `±d.cascade`. -/
def NoExtraLongNegatedRoot [Infinite K] (d : F.Data) : Prop :=
  ∀ γ ∈ d.signedRoots, d.w₀ γ = -γ →
    (∀ β ∈ d.cascade, Lattice.pair γ (d.coroot β) ≠ 0 → d.metric β β ≤ d.metric γ γ) →
    γ ∈ d.cascade ∨ -γ ∈ d.cascade

/-- Every cascade coroot is anti-fixed by `dualW0 d`. -/
theorem dualW0_cascade_coroot {d : F.Data} (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {β : F.P} (hβ : β ∈ d.cascade) :
    dualW0 d (d.coroot β) = -d.coroot β := by
  have hpair : ∀ a : F.P, Lattice.pair a (dualW0 d (d.coroot β)) =
      Lattice.pair a (-d.coroot β) := by
    intro a
    rw [pair_dualW0, pair_neg]
    have h1 := hex a
    have h2 := hex (d.w₀ a)
    rw [hw a] at h2
    have hsum_neg : ∑ γ ∈ d.cascade, Lattice.pair (d.w₀ a) (d.coroot γ) • γ =
        -(∑ γ ∈ d.cascade, Lattice.pair a (d.coroot γ) • γ) := by
      rw [← h2, ← h1, neg_sub]
    have hp := congrArg (fun x : F.P => Lattice.pair x (d.coroot β)) hsum_neg
    rw [neg_pair, sum_pair, sum_pair,
      Finset.sum_eq_single_of_mem β hβ, Finset.sum_eq_single_of_mem β hβ] at hp
    · rw [smul_pair, smul_pair, (d.reflection β (d.recursion.subset hβ)).1] at hp
      omega
    · intro γ hγ hne
      rw [smul_pair, hex.orthogonal hw hγ hβ hne, mul_zero]
    · intro γ hγ hne
      rw [smul_pair, hex.orthogonal hw hγ hβ hne, mul_zero]
  funext i
  have hi := hpair (Pi.single i 1)
  unfold Lattice.pair at hi
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hi
  · simpa [Pi.single_eq_same] using hi
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

/-- **UNCONDITIONAL lattice equivalence (`thm:exponential` Condition (4))**:
`𝔽₂`-linear independence of the cascade coroots in `F.Y / 2 F.Y` is equivalent to `Y⁻ = ℤ · K^∨`
(`AntiFixedCocharEqCascadeSpan d`). -/
theorem cascadeCorootsMod2Indep_iff_antiFixedCocharEqCascadeSpan {d : F.Data}
    (hex : d.Expansion) (hw : d.InvolutiveLongest) :
    LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)) ↔
      AntiFixedCocharEqCascadeSpan d := by
  constructor
  · intro hindep y hy
    have hanti : ∀ a : F.P, Lattice.pair (d.w₀ a) y = -Lattice.pair a y := fun a => by
      rw [← pair_dualW0, hy, pair_neg]
    have h2y : (2 : ℤ) • y = ∑ β ∈ d.cascade, Lattice.pair β y • d.coroot β := by
      have hpair : ∀ a : F.P, Lattice.pair a ((2 : ℤ) • y) =
          Lattice.pair a (∑ β ∈ d.cascade, Lattice.pair β y • d.coroot β) := by
        intro a
        rw [pair_smul, pair_sum]
        have he := congrArg (fun x : F.P => Lattice.pair x y) (hex a)
        rw [sub_pair, hanti a, sub_neg_eq_add, sum_pair] at he
        have hsum : ∑ β ∈ d.cascade, Lattice.pair (Lattice.pair a (d.coroot β) • β) y =
            ∑ β ∈ d.cascade, Lattice.pair a (Lattice.pair β y • d.coroot β) :=
          Finset.sum_congr rfl fun β _ => by rw [smul_pair, pair_smul, mul_comm]
        linarith
      funext i
      have hi := hpair (Pi.single i 1)
      have h1 : Lattice.pair (Pi.single i 1) ((2 : ℤ) • y) = 2 * y i := by
        unfold Lattice.pair
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_eq_same]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      have h2 : Lattice.pair (Pi.single i 1) (∑ β ∈ d.cascade, Lattice.pair β y • d.coroot β) =
          ∑ β ∈ d.cascade, Lattice.pair β y * d.coroot β i := by
        unfold Lattice.pair
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_eq_same, Finset.sum_apply]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [h1, h2] at hi
      simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hi
    have hlin : ∑ β : d.cascade, ((Lattice.pair β.val y : ℤ) : ZMod 2) •
        OrbitLattice.reduce (d.coroot β.val) = 0 := by
      funext i
      rw [Finset.sum_apply]
      change ∑ β : d.cascade,
        ((Lattice.pair β.val y : ℤ) : ZMod 2) * ((d.coroot β.val i : ℤ) : ZMod 2) = 0
      have hcast : ∑ β : d.cascade,
          ((Lattice.pair β.val y : ℤ) : ZMod 2) * ((d.coroot β.val i : ℤ) : ZMod 2) =
          ((∑ β ∈ d.cascade, Lattice.pair β y * d.coroot β i : ℤ) : ZMod 2) := by
        rw [Int.cast_sum, ← Finset.sum_attach d.cascade]
        refine Finset.sum_congr rfl fun β _ => (Int.cast_mul _ _).symm
      rw [hcast]
      have hi := congrFun h2y i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hi
      rw [← hi, Int.cast_mul, Int.cast_ofNat]
      change (2 : ZMod 2) * _ = 0
      simp
    have heven : ∀ β ∈ d.cascade, Even (Lattice.pair β y) := by
      intro β hβ
      have hz := Fintype.linearIndependent_iff.mp hindep _ hlin ⟨β, hβ⟩
      have hdvd : (2 : ℤ) ∣ Lattice.pair β y := by
        simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, by omega⟩
    obtain ⟨c, hc⟩ := cor_translations_lie_cascade_span hex y hanti heven
    rw [hc]
    exact Submodule.sum_mem _ fun β hβ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hβ, rfl⟩)
  · intro hspan
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let cZ : d.cascade → ℤ := fun β => (c β).val
    have heven_coord : ∀ i : Fin F.rank,
        (2 : ℤ) ∣ (∑ β : d.cascade, cZ β • d.coroot β.val) i := by
      intro i
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have hcast : ((∑ β : d.cascade, cZ β * d.coroot β.val i : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_sum]
        have hterm : ∀ β : d.cascade,
            ((cZ β * d.coroot β.val i : ℤ) : ZMod 2) =
              c β * OrbitLattice.reduce (d.coroot β.val) i := fun β => by
          rw [Int.cast_mul]
          congr 1
          dsimp only [cZ]
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        simp_rw [hterm]
        exact hi
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] using hdvd
    choose y hy using heven_coord
    have h2y : ∑ β : d.cascade, cZ β • d.coroot β.val = (2 : ℤ) • y := by
      funext i
      simpa only [Pi.smul_apply, smul_eq_mul] using hy i
    have hy_anti : dualW0 d y = -y := by
      have h2anti : dualW0 d ((2 : ℤ) • y) = -((2 : ℤ) • y) := by
        rw [← h2y, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_zsmul, dualW0_cascade_coroot hex hw β.property, smul_neg]
      rw [map_zsmul] at h2anti
      funext i
      have hi := congrFun h2anti i
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
      omega
    have hy_mem : y ∈ Submodule.span ℤ (d.coroot '' (d.cascade : Set F.P)) := hspan y hy_anti
    have hy_combo : ∃ k : d.cascade → ℤ, y = ∑ β : d.cascade, k β • d.coroot β.val := by
      rw [show (d.coroot '' (d.cascade : Set F.P)) = Set.range (fun β : d.cascade => d.coroot β.val) by
        ext z; simp] at hy_mem
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
      obtain ⟨k, hk⟩ := hy_mem
      refine ⟨fun β => k β, hk.symm.trans ?_⟩
      exact Finsupp.sum_fintype k (fun (β : d.cascade) (a : ℤ) => a • d.coroot β.val)
        (fun _ => zero_smul _ _)
    obtain ⟨k, hk⟩ := hy_combo
    intro β₀
    have heq := congrArg (fun z : F.Y => Lattice.pair β₀.val z) (h2y.trans (congrArg ((2 : ℤ) • ·) hk))
    rw [pair_sum, pair_smul, pair_sum,
      Finset.sum_eq_single_of_mem β₀ (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem β₀ (Finset.mem_univ _)] at heq
    · rw [pair_smul, pair_smul, (d.reflection β₀.val (d.recursion.subset β₀.property)).1] at heq
      have hcz : cZ β₀ = 2 * k β₀ := by omega
      have hcval : (c β₀).val = 0 := by
        have hlt := ZMod.val_lt (c β₀)
        dsimp only [cZ] at hcz
        omega
      rw [← ZMod.natCast_zmod_val (c β₀), hcval, Nat.cast_zero]
    · intro β _ hne
      rw [pair_smul, hex.orthogonal hw β₀.property β.property (fun h => hne (Subtype.ext h.symm)),
        mul_zero]
    · intro β _ hne
      rw [pair_smul, hex.orthogonal hw β₀.property β.property (fun h => hne (Subtype.ext h.symm)),
        mul_zero]

/-- **UNCONDITIONAL long-root consequence**: mod-2 independence of cascade coroots forces every
long root negated by `d.w₀` into `±d.cascade`. -/
theorem cascadeCorootsMod2Indep_implies_noExtraLongNegatedRoot [Infinite K] {d : F.Data}
    (hs : d.Signed) (hex : d.Expansion)
    (hindep : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val))) :
    NoExtraLongNegatedRoot d :=
  fun _ hγ hneg hlong => coroot_indep_forces_long_in_cascade hs hex hindep hγ hneg hlong

/-- **UNCONDITIONAL exclusion of `B_{≥3}, D_{≥4}, E_6, E_7, E_8, F_4`**:
mod-2 independence of cascade coroots rules out any pair of distinct non-orthogonal long simple
roots both fixed by opposition (`d.w₀ α = -α`, `d.w₀ β = -β`). -/
theorem cascadeCorootsMod2Indep_excludes_adjacent_long_fixed [Infinite K] {d : F.Data}
    (hs : d.Signed) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (hindep : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)))
    {α β : F.P} (hα : α ∈ simpleRoots d.roots) (hβ : β ∈ simpleRoots d.roots)
    (hne : α ≠ β) (hαw : d.w₀ α = -α) (hβw : d.w₀ β = -β)
    (hα_long : ∀ γ ∈ d.cascade, Lattice.pair α (d.coroot γ) ≠ 0 → d.metric γ γ ≤ d.metric α α)
    (hβ_long : ∀ γ ∈ d.cascade, Lattice.pair β (d.coroot γ) ≠ 0 → d.metric γ γ ≤ d.metric β β) :
    Lattice.pair α (d.coroot β) = 0 := by
  have hαr := (mem_simpleRoots.mp hα).1
  have hβr := (mem_simpleRoots.mp hβ).1
  have hαc : α ∈ d.cascade := by
    rcases coroot_indep_forces_long_in_cascade hs hex hindep
        ((d.mem_signedRoots _).mpr (Or.inl hαr)) hαw hα_long with h | h
    · exact h
    · exact (hs.asymmetric hαr (d.recursion.subset h)).elim
  have hβc : β ∈ d.cascade := by
    rcases coroot_indep_forces_long_in_cascade hs hex hindep
        ((d.mem_signedRoots _).mpr (Or.inl hβr)) hβw hβ_long with h | h
    · exact h
    · exact (hs.asymmetric hβr (d.recursion.subset h)).elim
  exact hex.orthogonal hw hαc hβc hne

/-- **UNCONDITIONAL exclusion of `G₂`**:
mod-2 independence of cascade coroots rules out any pair of long roots `α, β` both negated by
`d.w₀` whose sum `α + β` is a root (as in the long `A₂` subsystem of `G₂`). -/
theorem cascadeCorootsMod2Indep_excludes_G2_long_A2 [Infinite K] {d : F.Data}
    (hs : d.Signed) (hnod : d.NoDouble) (hex : d.Expansion)
    (hindep : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)))
    {α β : F.P} (hα : α ∈ d.signedRoots) (hβ : β ∈ d.signedRoots)
    (hsum : α + β ∈ d.signedRoots) (hαw : d.w₀ α = -α) (hβw : d.w₀ β = -β)
    (hα_long : ∀ γ ∈ d.cascade, Lattice.pair α (d.coroot γ) ≠ 0 → d.metric γ γ ≤ d.metric α α)
    (hβ_long : ∀ γ ∈ d.cascade, Lattice.pair β (d.coroot γ) ≠ 0 → d.metric γ γ ≤ d.metric β β) :
    False := by
  have hαc := coroot_indep_forces_long_in_cascade hs hex hindep hα hαw hα_long
  have hβc := coroot_indep_forces_long_in_cascade hs hex hindep hβ hβw hβ_long
  have hcomb : ∀ {x y : F.P} {s₁ s₂ : ℤ}, x ∈ d.cascade → y ∈ d.cascade →
      (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) → s₁ • x + s₂ • y ∉ d.signedRoots := by
    intro x y s₁ s₂ hx hy hs1 hs2 hmem
    by_cases hxy : x = y
    · subst hxy
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · have h2 : (1 : ℤ) • x + (1 : ℤ) • x = (2 : ℤ) • x := by rw [one_smul, two_zsmul]
        rw [h2] at hmem
        exact noDouble_signed hs hnod ((d.mem_signedRoots _).mpr (Or.inl (d.recursion.subset hx))) hmem
      · have h0 : (1 : ℤ) • x + (-1 : ℤ) • x = 0 := by rw [one_smul, neg_one_smul, add_neg_cancel]
        rw [h0] at hmem
        exact d.signedRoot_ne ⟨0, hmem⟩ rfl
      · have h0 : (-1 : ℤ) • x + (1 : ℤ) • x = 0 := by rw [one_smul, neg_one_smul, neg_add_cancel]
        rw [h0] at hmem
        exact d.signedRoot_ne ⟨0, hmem⟩ rfl
      · have h2 : (-1 : ℤ) • x + (-1 : ℤ) • x = (2 : ℤ) • (-x) := by
          rw [neg_one_smul, two_zsmul]
        rw [h2] at hmem
        exact noDouble_signed hs hnod
          (signed_neg ((d.mem_signedRoots _).mpr (Or.inl (d.recursion.subset hx)))) hmem
    · have hs1_ne : s₁ ≠ 0 := by rcases hs1 with rfl | rfl <;> decide
      have hs2_ne : s₂ ≠ 0 := by rcases hs2 with rfl | rfl <;> decide
      rcases (d.mem_signedRoots _).mp hmem with hp | hn
      · exact hs.no_mix (Finset.Subset.refl _) d.recursion hx hy hxy hs1_ne hs2_ne hp
      · have hneg : -(s₁ • x + s₂ • y) = (-s₁) • x + (-s₂) • y := by
          rw [neg_add, neg_smul, neg_smul]
        rw [hneg] at hn
        exact hs.no_mix (Finset.Subset.refl _) d.recursion hx hy hxy
          (neg_ne_zero.mpr hs1_ne) (neg_ne_zero.mpr hs2_ne) hn
  rcases hαc with hαp | hαn <;> rcases hβc with hβp | hβn
  · exact hcomb hαp hβp (Or.inl rfl) (Or.inl rfl) (by simpa [one_smul] using hsum)
  · exact hcomb hαp hβn (Or.inl rfl) (Or.inr rfl) (by simpa [one_smul, neg_one_smul] using hsum)
  · exact hcomb hαn hβp (Or.inr rfl) (Or.inl rfl) (by simpa [one_smul, neg_one_smul] using hsum)
  · exact hcomb hαn hβn (Or.inr rfl) (Or.inr rfl) (by simpa [neg_one_smul] using hsum)

end RootDatumCondition4

/-! ## Section 5: Explicit 6th Criterion, Non-Opaque 7-Way Theorem D, and Concrete `SL₂`/`PGL₂` Verifications -/

section SixWayTheoremD

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- **UNCONDITIONAL `(2) ⇒ (6)`**: an equivariant variety isomorphism `E : N ≃ I` is in
particular an abstract `K`-variety isomorphism `G.Involutions ≃ₐ[K] G.Cone`. -/
theorem expIsVarietyIso_implies_abstractVarietyIso (red : G.Reductive) :
    ExpIsVarietyIso red → AbstractVarietyIso K G := by
  rintro ⟨e, _, _⟩
  exact ⟨e⟩

/-- **Category A — Unconditional Core of `thm:exponential`** (`cohomology.tex` L321–344,
L2512–2609): every implication below is proved completely unconditionally with ZERO extra
hypotheses and ZERO opaque `Prop` parameters:
- `(2) ⇒ (1_symm)`, `(2) ⇒ (3)`, `(2) ⇒ (6)`, `(6) ⇒ (6_stable)`,
- `(6_stable) ⇒ A1Contractible K G.Involutions`,
- `(1_symm) ⇒ (4)`, `(3) ⇒ (4)`, `(5) ⇒ (4)`,
- `(4) ⇒` `AntiFixedCocharEqCascadeSpan ∧ NoExtraLongNegatedRoot` on every flag `(F, d)`. -/
theorem thm_exponential_unconditional_core (red : G.Reductive) :
    (ExpIsVarietyIso red → HasDominantEquivariantRationalMapSymm red) ∧
    (ExpIsVarietyIso red → ExpActsTriviallyOnKerAd red) ∧
    (ExpIsVarietyIso red → AbstractVarietyIso K G) ∧
    (AbstractVarietyIso K G → StableAbstractVarietyIso K G) ∧
    (StableAbstractVarietyIso K G → A1Contractible K G.Involutions) ∧
    (HasDominantEquivariantRationalMapSymm red → CascadeCorootsMod2Indep red) ∧
    (ExpActsTriviallyOnKerAd red → CascadeCorootsMod2Indep red) ∧
    (ConeOrNormHasGoodFiltration red → CascadeCorootsMod2Indep red) ∧
    (CascadeCorootsMod2Indep red →
      ∀ (F : G.Flag) (d : F.Data), AntiFixedCocharEqCascadeSpan d ∧ NoExtraLongNegatedRoot d) := by
  refine ⟨expIsVarietyIso_implies_dominantRationalSymm red,
    expIsVarietyIso_implies_actsTrivially red,
    expIsVarietyIso_implies_abstractVarietyIso red,
    abstractVarietyIso_implies_stable G,
    stableAbstractVarietyIso_implies_a1Contractible G,
    dominantRationalSymm_implies_cascadeCorootsMod2Indep red,
    expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep red,
    coneOrNormGoodFilt_implies_cascadeCorootsMod2Indep red,
    fun hind F d => ?_⟩
  let := red.domain
  obtain ⟨hrank, _⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨_, hs, _⟩ := rc.extend red
  have hex : d.Expansion := hs.lattice hrank.central
  have hw : d.InvolutiveLongest := (hs.longestRepresentative hrank.central).involutive
  exact ⟨(cascadeCorootsMod2Indep_iff_antiFixedCocharEqCascadeSpan hex hw).mp (hind F d),
    cascadeCorootsMod2Indep_implies_noExtraLongNegatedRoot hs.support.signed hex (hind F d)⟩

/-- **Category B — Full Non-Opaque 7-Way Theorem D (`thm:exponential`)**:
equivalences among the 7 CONCRETE predicates (zero opaque `Prop` parameters!) —
1. `HasDominantEquivariantRationalMapSymm red` (dominant equivariant rational map `N ⇢ I` or `I ⇢ N`),
2. `ExpIsVarietyIso red` (`E : N ≃ I` is an equivariant variety isomorphism),
3. `ExpActsTriviallyOnKerAd red` (`E_x(t)` acts trivially on `ker(ad x)`),
4. `CascadeCorootsMod2Indep red` (cascade coroots linearly independent in `Y / 2Y`, equivalently
   `Y^- = ℤ · K^∨` and no extra long negated root),
5. `ConeOrNormHasGoodFiltration red` (`k[N]` or its normalization admits a genuine `d.GoodFiltration`),
6. `AbstractVarietyIso K G` (abstract `K`-variety isomorphism `I ≃ N`),
7. `StableAbstractVarietyIso K G` (stable abstract `K`-variety isomorphism `I × 𝔸ʲ ≃ N × 𝔸ʲ`),
conditioned ONLY on the two concrete global geometric inputs `hAC_lift` and `hContraction`. -/
theorem thm_exponential_six_way (red : G.Reductive)
    (hAC_lift : CascadeCorootsMod2Indep red →
      ExpIsVarietyIso red ∧ ConeOrNormHasGoodFiltration red)
    (hContraction : A1Contractible K G.Involutions → CascadeCorootsMod2Indep red) :
    List.TFAE
      [ HasDominantEquivariantRationalMapSymm red,
        ExpIsVarietyIso red,
        ExpActsTriviallyOnKerAd red,
        CascadeCorootsMod2Indep red,
        ConeOrNormHasGoodFiltration red,
        AbstractVarietyIso K G,
        StableAbstractVarietyIso K G ] := by
  tfae_have 1 → 4 := dominantRationalSymm_implies_cascadeCorootsMod2Indep red
  tfae_have 2 → 1 := expIsVarietyIso_implies_dominantRationalSymm red
  tfae_have 2 → 3 := expIsVarietyIso_implies_actsTrivially red
  tfae_have 2 → 6 := expIsVarietyIso_implies_abstractVarietyIso red
  tfae_have 3 → 4 := expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep red
  tfae_have 4 → 2 := fun h => (hAC_lift h).1
  tfae_have 4 → 5 := fun h => (hAC_lift h).2
  tfae_have 5 → 4 := coneOrNormGoodFilt_implies_cascadeCorootsMod2Indep red
  tfae_have 6 → 7 := abstractVarietyIso_implies_stable G
  tfae_have 7 → 4 := fun h => hContraction (stableAbstractVarietyIso_implies_a1Contractible G h)
  tfae_finish

end SixWayTheoremD

/-! ### Section 5B: Concrete Full-Group Verifications for `PGL₂` and `SL₂` -/

section RankOneExamples

open scoped TensorProduct

attribute [local instance] PGL2.finite_type
attribute [local instance] SL2.finite_type

/-- **UNCONDITIONAL failure of Condition (4) for `PGL₂`**:
in `PGL₂`, every character has even pairing with the unique cascade coroot `α^∨`, so `α^∨ ≡ 0 (mod 2)`. -/
theorem pgl2_not_cascadeCorootsMod2Indep (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    ¬ CascadeCorootsMod2Indep (PGL2.reductive K) := by
  intro hind
  obtain ⟨⟨F⟩, hdata⟩ := root_data_existence K (PGL2.group K) (PGL2.reductive K)
  obtain ⟨d⟩ := hdata F
  have hαc : PGL2.α d ∈ d.cascade := by
    rw [PGL2.cascade_all, PGL2.roots]
    exact Finset.mem_singleton_self _
  have hzero : OrbitLattice.reduce (d.coroot (PGL2.α d)) = 0 := by
    funext j
    change ((d.coroot (PGL2.α d) j : ℤ) : ZMod 2) = 0
    have hdvd : (2 : ℤ) ∣ d.coroot (PGL2.α d) j := by
      let x : F.P := Pi.single j (1 : ℤ)
      have hdeg_x : d.degree x = d.coroot (PGL2.α d) j := by
        rw [Flag.Data.degree, PGL2.η d, Lattice.pair]
        rw [Finset.sum_eq_single j]
        · simp [x]
        · intro k _ hkj
          simp [x, Pi.single_eq_of_ne hkj]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [← hdeg_x]
      by_cases h0 : 0 ≤ d.degree x
      · have hxΛ : x ∈ d.Λ := (PGL2.dominant d x).mpr h0
        obtain ⟨m, hm⟩ := PGL2.even_degree K d ⟨x, hxΛ⟩
        have hm' : (d.degree x).toNat = m + m := hm
        refine ⟨(m : ℤ), ?_⟩
        rw [← Int.toNat_of_nonneg h0, hm']
        push_cast; ring
      · have hneg0 : 0 ≤ d.degree (-x) := by
          rw [Flag.Data.degree, neg_pair]
          change 0 ≤ -d.degree x
          omega
        have hnxΛ : -x ∈ d.Λ := (PGL2.dominant d (-x)).mpr hneg0
        obtain ⟨m, hm⟩ := PGL2.even_degree K d ⟨-x, hnxΛ⟩
        have hm' : (d.degree (-x)).toNat = m + m := hm
        have hneg_eq : d.degree (-x) = -d.degree x := neg_pair _ _
        have hpos_eq : d.degree (-x) = 2 * (m : ℤ) := by
          rw [← Int.toNat_of_nonneg hneg0, hm']; push_cast; ring
        refine ⟨-(m : ℤ), ?_⟩
        omega
    simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
  exact (hind F d).ne_zero ⟨PGL2.α d, hαc⟩ hzero

/-- **UNCONDITIONAL failure of ALL 7 conditions of `thm:exponential` for `PGL₂`** over every
algebraically closed characteristic-2 field `K`. -/
theorem pgl2_all_conditions_fail (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    ¬ HasDominantEquivariantRationalMapSymm (PGL2.reductive K) ∧
    ¬ ExpIsVarietyIso (PGL2.reductive K) ∧
    ¬ ExpActsTriviallyOnKerAd (PGL2.reductive K) ∧
    ¬ CascadeCorootsMod2Indep (PGL2.reductive K) ∧
    ¬ ConeOrNormHasGoodFiltration (PGL2.reductive K) ∧
    ¬ AbstractVarietyIso K (PGL2.group K) ∧
    ¬ StableAbstractVarietyIso K (PGL2.group K) := by
  have h4 : ¬ CascadeCorootsMod2Indep (PGL2.reductive K) := pgl2_not_cascadeCorootsMod2Indep K
  have h1 : ¬ HasDominantEquivariantRationalMapSymm (PGL2.reductive K) :=
    fun h => h4 (dominantRationalSymm_implies_cascadeCorootsMod2Indep (PGL2.reductive K) h)
  have h2 : ¬ ExpIsVarietyIso (PGL2.reductive K) :=
    fun h => h1 (expIsVarietyIso_implies_dominantRationalSymm (PGL2.reductive K) h)
  have h3 : ¬ ExpActsTriviallyOnKerAd (PGL2.reductive K) :=
    fun h => h4 (expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep (PGL2.reductive K) h)
  have h5 : ¬ ConeOrNormHasGoodFiltration (PGL2.reductive K) :=
    fun h => h4 (coneOrNormGoodFilt_implies_cascadeCorootsMod2Indep (PGL2.reductive K) h)
  have h7 : ¬ StableAbstractVarietyIso K (PGL2.group K) := pgl2_not_stableAbstractVarietyIso K
  have h6 : ¬ AbstractVarietyIso K (PGL2.group K) :=
    fun h => h7 (abstractVarietyIso_implies_stable (PGL2.group K) h)
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! #### Concrete `SL₂` Verification: `(2)` (`sl2_expIsVarietyIso`) -/

private theorem sl2_adj_entry {K R : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    (g : (SL2.group K).Point R) (p : (SL2.group K).Q →ₐ[K] R) (i j : Fin 2) :
    (SL2.group K).adj g ((SL2.group K).vector p) (SL2.entry K i j) =
      ((SL2.points K R g⁻¹).val * SL2.tangentMatrix (SL2.tangent K R p) *
        (SL2.points K R g).val) i j := by
  have hconv (u w : SL2.Coord K →ₗ[K] R) (a b : Fin 2) :
      (SL2.group K).conv u w (SL2.entry K a b) =
        ∑ k : Fin 2, u (SL2.entry K a k) * w (SL2.entry K k b) := by
    have hΔ : (SL2.group K).Δ (SL2.entry K a b) =
        ∑ k : Fin 2, SL2.entry K a k ⊗ₜ[K] SL2.entry K k b := by
      let q₁ : (SL2.group K).Point (SL2.Coord K ⊗[K] SL2.Coord K) :=
        ⟨Algebra.TensorProduct.includeLeft⟩
      let q₂ : (SL2.group K).Point (SL2.Coord K ⊗[K] SL2.Coord K) :=
        ⟨Algebra.TensorProduct.includeRight⟩
      have hm : (q₁ * q₂).eval (SL2.entry K a b) = (SL2.group K).Δ (SL2.entry K a b) := by
        rw [Point.mul_eval]
        generalize (SL2.group K).Δ (SL2.entry K a b) = t
        induction t using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, hx, hy]
        | tmul x y =>
          rw [Algebra.TensorProduct.productMap_apply_tmul]
          change (x ⊗ₜ[K] (1 : SL2.Coord K)) * ((1 : SL2.Coord K) ⊗ₜ[K] y) = x ⊗ₜ[K] y
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [← hm, ← SL2.points_entry, map_mul]
      change ((SL2.points K _ q₁).val * (SL2.points K _ q₂).val) a b = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (SL2.entry K a k ⊗ₜ[K] (1 : SL2.Coord K)) *
        ((1 : SL2.Coord K) ⊗ₜ[K] SL2.entry K k b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [AffineGroup.conv_apply, hΔ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pair_tmul]
  rw [AffineGroup.adj, hconv]
  simp only [hconv, AlgHom.toLinearMap_apply, ← SL2.points_entry, SL2.tangent_entries]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_apply]

private theorem sl2_equiv_entry (K : Type) [Field K] [CharP K 2] (i j : Fin 2) :
    (sl2_involutions_equiv_cone K)
      (Inversion.restrict (SL2.group K).σ (SL2.entry K i j)) =
      (if i = j then (1 : (SL2.group K).Cone) else 0) +
        (SL2.group K).polyD.restrict ((SL2.group K).linearJet (SL2.entry K i j)) := by
  dsimp only [sl2_involutions_equiv_cone, AlgEquiv.ofAlgHom_apply]
  change SL2.evaluate K _ (SL2.entry K i j) = _
  rw [SL2.eval_entry]
  fin_cases i <;> fin_cases j
  · simp [SL2.matrix]
  · simp [SL2.matrix]
  · simp [SL2.matrix]
  · change 1 + (SL2.group K).polyD.restrict (SL2.h K) =
      (if (1 : Fin 2) = 1 then 1 else 0) + (SL2.group K).polyD.restrict ((SL2.group K).linearJet (SL2.e K))
    rw [SL2.jet_e K]; simp

private theorem sl2_involutions_equiv_cone_rationalIso (K : Type) [Field K] [CharP K 2] :
    RationalIso ((SL2.group K).involutionAction (SL2.reductive K).smooth)
      ((SL2.group K).coneAction (SL2.reductive K).smooth)
      (sl2_involutions_equiv_cone K) := by
  have s : (SL2.group K).Smooth := (SL2.reductive K).smooth
  let e := sl2_involutions_equiv_cone K
  have heq : ((SL2.group K).involutionAction s).Equivariant
      ((SL2.group K).coneAction s) e.toAlgHom := by
    intro R _ _ p g
    apply Ideal.Quotient.algHom_ext K
    apply SL2.hom_ext K
    intro i j
    change (((SL2.group K).coneAction s).point p g)
        (e (Inversion.restrict (SL2.group K).σ (SL2.entry K i j))) =
      (((SL2.group K).involutionAction s).point (p.comp e.toAlgHom) g)
        (Inversion.restrict (SL2.group K).σ (SL2.entry K i j))
    rw [sl2_equiv_entry K i j, map_add]
    have h1 : (((SL2.group K).coneAction s).point p g)
        (if i = j then (1 : (SL2.group K).Cone) else 0) = (1 : Matrix (Fin 2) (Fin 2) R) i j := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have h2 : (((SL2.group K).coneAction s).point p g)
        ((SL2.group K).polyD.restrict ((SL2.group K).linearJet (SL2.entry K i j))) =
        ((SL2.points K R g⁻¹).val *
          SL2.tangentMatrix (SL2.tangent K R (p.comp (SL2.group K).polyD.restrict)) *
          (SL2.points K R g).val) i j := by
      have hcp := LinearMap.congr_fun ((SL2.group K).cone_point s p g) (SL2.entry K i j)
      simpa only [AffineGroup.vector_apply, AlgHom.comp_apply, sl2_adj_entry] using hcp
    rw [h1, h2]
    have hip := AlgHom.congr_fun ((SL2.group K).involution_point s (p.comp e.toAlgHom) g)
      (SL2.entry K i j)
    rw [AlgHom.comp_apply] at hip
    rw [hip, ← SL2.points_entry, map_mul, map_mul]
    set M := SL2.tangentMatrix (SL2.tangent K R (p.comp (SL2.group K).polyD.restrict))
    have hpt : (SL2.points K R (Point.extend (p.comp e.toAlgHom) (SL2.group K).universalI)).val =
        1 + M := by
      ext a b
      rw [SL2.points_entry, Point.extend_eval]
      change p (e (Inversion.restrict (SL2.group K).σ (SL2.entry K a b))) =
        (1 : Matrix (Fin 2) (Fin 2) R) a b + M a b
      rw [sl2_equiv_entry K a b, map_add]
      congr 1
      · rw [Matrix.one_apply]
        split_ifs <;> simp
      · have hte := SL2.tangent_entries K (p.comp (SL2.group K).polyD.restrict) a b
        simpa only [AffineGroup.vector_apply, AlgHom.comp_apply] using hte
    change ((1 : Matrix (Fin 2) (Fin 2) R) +
        (SL2.points K R g⁻¹).val * M * (SL2.points K R g).val) i j =
      ((SL2.points K R g⁻¹).val *
        (SL2.points K R (Point.extend (p.comp e.toAlgHom) (SL2.group K).universalI)).val *
        (SL2.points K R g).val) i j
    rw [hpt, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    have hinv : (SL2.points K R g⁻¹).val * (SL2.points K R g).val = 1 := by
      have hm : SL2.points K R g⁻¹ * SL2.points K R g = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      exact congrArg Subtype.val hm
    rw [hinv]
  refine ⟨heq, fun {R} _ _ p g => ?_⟩
  have h1 := congrArg (fun f => f.comp e.symm.toAlgHom) (heq (p.comp e.symm.toAlgHom) g)
  have hcomp_id : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K (SL2.group K).Cone :=
    AlgHom.ext fun x => e.apply_symm_apply x
  have hcomp_id' : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K (SL2.group K).Involutions :=
    AlgHom.ext fun x => e.symm_apply_apply x
  rw [AlgHom.comp_assoc, hcomp_id, AlgHom.comp_id, AlgHom.comp_assoc, hcomp_id', AlgHom.comp_id] at h1
  exact h1.symm

private theorem sl2_localAd_matrix {K : Type} [Field K] [CharP K 2]
    (g : (SL2.group K).Point K) (x : (SL2.group K).lie) :
    SL2.tangentMatrix (SL2.lie K (localAd g x)) =
      (SL2.points K K g).val * SL2.tangentMatrix (SL2.lie K x) * (SL2.points K K g⁻¹).val := by
  ext i j
  have h1 : SL2.tangentMatrix (SL2.lie K (localAd g x)) i j =
      (localAd g x).val.lin (SL2.entry K i j) := by
    change SL2.tangentMatrix (SL2.lieMap K (localAd g x)) i j = _
    rw [SL2.lieMap_tangent]
    exact (SL2.tangent_entries K ((SL2.group K).model.atVector (localAd g x)) i j).symm.trans
      (SL2.at_jet K (localAd g x) (SL2.entry K i j))
  have h2 : (localAd g x).val.lin (SL2.entry K i j) =
      (SL2.group K).adj g⁻¹ ((SL2.group K).vector ((SL2.group K).model.atVector x))
        (SL2.entry K i j) := by
    have h_at : (SL2.group K).model.atVector (localAd g x) ((SL2.group K).linearJet (SL2.entry K i j)) =
        (SL2.group K).model.atVector x ((SL2.group K).adjoint.act g⁻¹ ((SL2.group K).linearJet (SL2.entry K i j))) := by
      rw [(SL2.group K).adjoint_act g⁻¹, Hom.pullQ_eval_atVector, localAd]
    have h_pt : (SL2.group K).adjoint.point ((SL2.group K).model.atVector x) g⁻¹ =
        ((SL2.group K).model.atVector x).comp ((SL2.group K).adjoint.act g⁻¹) := by
      have hpe := (SL2.group K).adjoint.point_extend (AlgHom.id K (SL2.group K).Q)
        (Point.extend (Algebra.ofId K (SL2.group K).Q) g⁻¹) ((SL2.group K).model.atVector x)
      have hext : Point.extend ((SL2.group K).model.atVector x)
          (Point.extend (Algebra.ofId K (SL2.group K).Q) g⁻¹) = g⁻¹ := by
        apply Point.ext
        apply AlgHom.ext
        intro a
        simp [Point.extend_eval]
      rw [AlgHom.comp_id, hext] at hpe
      exact hpe.symm
    rw [← SL2.at_jet K (localAd g x), h_at]
    change (((SL2.group K).model.atVector x).comp ((SL2.group K).adjoint.act g⁻¹))
      ((SL2.group K).linearJet (SL2.entry K i j)) = _
    rw [← h_pt]
    exact LinearMap.congr_fun ((SL2.group K).adjoint_point ((SL2.group K).model.atVector x) g⁻¹)
      (SL2.entry K i j)
  rw [h1, h2, sl2_adj_entry, inv_inv, ← SL2.lieMap_tangent]
  rfl

private theorem sl2_nonzero_nilpotent_conjugate {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (x₁ x₂ : {v : (SL2.group K).lie // (SL2.group K).rsq v = 0})
    (h1 : x₁.1 ≠ 0) (h2 : x₂.1 ≠ 0) :
    ∃ g : (SL2.group K).Point K, localAd g x₁.1 = x₂.1 := by
  let E21 : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]
  have hconj_E21 : ∀ x : {v : (SL2.group K).lie // (SL2.group K).rsq v = 0}, x.1 ≠ 0 →
      ∃ g : (SL2.group K).Point K, SL2.tangentMatrix (SL2.lie K (localAd g x.1)) = E21 := by
    intro x hx
    set h0 : K := SL2.lie K x.1 0
    set u0 : K := SL2.lie K x.1 1
    set v0 : K := SL2.lie K x.1 2
    have hsq : h0 ^ 2 + u0 * v0 = 0 := by
      have hr := congrFun (SL2.lie_square K x.1) 0
      rw [x.2, map_zero] at hr
      exact hr.symm
    have hnz : h0 ≠ 0 ∨ u0 ≠ 0 ∨ v0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      apply (SL2.lie K).injective
      rw [map_zero]
      funext i
      fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    have hcase_v : ∀ (M : Matrix (Fin 2) (Fin 2) K) (h' u' v' : K),
        M = !![h', u'; v', h'] → h' ^ 2 + u' * v' = 0 → v' ≠ 0 →
        ∃ P : SL2.Mat K, P.val * M * (P⁻¹).val = E21 := by
      intro M h' u' v' hM hsq' hv'
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq v' (by decide : 0 < 2)
      have hs0 : s ≠ 0 := fun h => hv' (by rw [← hs, h, zero_pow (by decide)])
      let P : SL2.Mat K := SL2.matrix s (h' * s⁻¹) 0 s⁻¹ (by simp [mul_inv_cancel₀ hs0])
      refine ⟨P, ?_⟩
      have hPval : P.val = !![s, h' * s⁻¹; 0, s⁻¹] := rfl
      have hPinv : (P⁻¹).val = !![s⁻¹, h' * s⁻¹; 0, s] := by
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [P, SL2.matrix, CharTwo.neg_eq]
      have hu' : u' = h' ^ 2 * (s ^ 2)⁻¹ := by
        have h2 : u' * v' = h' ^ 2 := by
          have := congrArg (· + h' ^ 2) hsq'
          rw [zero_add, add_comm (h' ^ 2), add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
          exact this
        rw [← hs] at h2
        rw [← h2, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs0), mul_one]
      rw [hPval, hPinv, hM]
      ext a b
      fin_cases a <;> fin_cases b
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        change (s * h' + h' * s⁻¹ * v') * s⁻¹ + (s * u' + h' * s⁻¹ * h') * 0 = 0
        have hmul : s * h' * s⁻¹ + h' * s⁻¹ * v' * s⁻¹ = h' + h' := by
          rw [← hs]
          field_simp [hs0]
        calc (s * h' + h' * s⁻¹ * v') * s⁻¹ + (s * u' + h' * s⁻¹ * h') * 0
            = s * h' * s⁻¹ + h' * s⁻¹ * v' * s⁻¹ := by ring
          _ = h' + h' := hmul
          _ = 0 := CharTwo.add_self_eq_zero h'
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        change (s * h' + h' * s⁻¹ * v') * (h' * s⁻¹) + (s * u' + h' * s⁻¹ * h') * s = 0
        rw [hu', ← hs]
        have heq : (s * h' + h' * s⁻¹ * s ^ 2) * (h' * s⁻¹) +
            (s * (h' ^ 2 * (s ^ 2)⁻¹) + h' * s⁻¹ * h') * s =
            (h' ^ 2 + h' ^ 2) + (h' ^ 2 + h' ^ 2) := by
          field_simp [hs0]
        rw [heq, CharTwo.add_self_eq_zero]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        change (0 * h' + s⁻¹ * v') * s⁻¹ + (0 * u' + s⁻¹ * h') * 0 = 1
        rw [← hs]
        field_simp [hs0]
        ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        change (0 * h' + s⁻¹ * v') * (h' * s⁻¹) + (0 * u' + s⁻¹ * h') * s = 0
        rw [← hs]
        have heq : (0 * h' + s⁻¹ * s ^ 2) * (h' * s⁻¹) + (0 * u' + s⁻¹ * h') * s = h' + h' := by
          field_simp [hs0]
          ring
        rw [heq, CharTwo.add_self_eq_zero]
    by_cases hv0 : v0 ≠ 0
    · obtain ⟨P, hP⟩ := hcase_v (SL2.tangentMatrix (SL2.lie K x.1)) h0 u0 v0 rfl hsq hv0
      refine ⟨(SL2.points K K).symm P, ?_⟩
      rw [sl2_localAd_matrix, map_inv, MulEquiv.apply_symm_apply]
      exact hP
    · push Not at hv0
      have hh0 : h0 = 0 := by
        rw [hv0, mul_zero, add_zero] at hsq
        exact eq_zero_of_pow_eq_zero hsq
      have hu0 : u0 ≠ 0 := by
        rcases hnz with h | h | h
        · exact absurd hh0 h
        · exact h
        · exact absurd hv0 h
      let W : SL2.Mat K := SL2.matrix 0 1 1 0 (by simp)
      have hWinv : (W⁻¹).val = !![0, 1; 1, 0] := by
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [W, SL2.matrix, CharTwo.neg_eq]
      have hWM : W.val * SL2.tangentMatrix (SL2.lie K x.1) * (W⁻¹).val = !![0, 0; u0, 0] := by
        rw [hWinv]
        change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![h0, u0; v0, h0] * !![0, 1; 1, 0] = _
        rw [hh0, hv0]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      obtain ⟨P, hP⟩ := hcase_v (W.val * SL2.tangentMatrix (SL2.lie K x.1) * (W⁻¹).val)
        0 0 u0 hWM (by simp) hu0
      refine ⟨(SL2.points K K).symm (P * W), ?_⟩
      rw [sl2_localAd_matrix, map_inv, MulEquiv.apply_symm_apply, mul_inv_rev]
      set M0 := SL2.tangentMatrix (SL2.lie K x.1)
      calc (P * W).val * M0 * (W⁻¹ * P⁻¹).val
          = (P.val * W.val) * M0 * ((W⁻¹).val * (P⁻¹).val) := rfl
        _ = P.val * (W.val * M0 * (W⁻¹).val) * (P⁻¹).val := by simp only [Matrix.mul_assoc]
        _ = E21 := hP
  obtain ⟨g₁, hg₁⟩ := hconj_E21 x₁ h1
  obtain ⟨g₂, hg₂⟩ := hconj_E21 x₂ h2
  refine ⟨g₂⁻¹ * g₁, ?_⟩
  apply (SL2.lie K).injective
  have heq : SL2.tangentMatrix (SL2.lie K (localAd (g₂⁻¹ * g₁) x₁.1)) =
      SL2.tangentMatrix (SL2.lie K x₂.1) := by
    rw [localAd_mul, sl2_localAd_matrix, hg₁, ← hg₂, sl2_localAd_matrix, inv_inv]
    have hL : (SL2.points K K g₂⁻¹).val * (SL2.points K K g₂).val = 1 :=
      congrArg Subtype.val (show SL2.points K K g₂⁻¹ * SL2.points K K g₂ = 1 by
        rw [← map_mul, inv_mul_cancel, map_one])
    have hR : (SL2.points K K g₂⁻¹).val * (SL2.points K K g₂).val = 1 := hL
    calc (SL2.points K K g₂⁻¹).val *
          ((SL2.points K K g₂).val * SL2.tangentMatrix (SL2.lie K x₂.1) *
            (SL2.points K K g₂⁻¹).val) * (SL2.points K K g₂).val
        = ((SL2.points K K g₂⁻¹).val * (SL2.points K K g₂).val) *
            SL2.tangentMatrix (SL2.lie K x₂.1) *
            ((SL2.points K K g₂⁻¹).val * (SL2.points K K g₂).val) := by
          simp only [Matrix.mul_assoc]
      _ = SL2.tangentMatrix (SL2.lie K x₂.1) := by rw [hL, Matrix.one_mul, Matrix.mul_one]
  funext i
  fin_cases i
  · exact congrFun (congrFun heq 0) 0
  · exact congrFun (congrFun heq 0) 1
  · exact congrFun (congrFun heq 1) 0

private theorem sl2_conj_eigenvalue_quad {K : Type} [Field K] [CharP K 2]
    (G0 : SL2.Mat K) (B : Matrix (Fin 2) (Fin 2) K) (μ : K)
    (hB : B ≠ 0) (hμ1 : μ ≠ 1) (heig : G0.val * B * (G0⁻¹).val = μ • B) :
    μ ^ 2 + (G0.val.trace) ^ 2 * μ + 1 = 0 := by
  set tr : K := G0.val.trace
  have hCH : G0.val * G0.val = tr • G0.val + 1 := by
    have hdet : G0 0 0 * G0 1 1 + G0 0 1 * G0 1 0 = 1 := by
      have hd := SL2.determinant G0
      rwa [CharTwo.sub_eq_add] at hd
    have htr : tr = G0 0 0 + G0 1 1 := by
      simp [tr, Matrix.trace, Fin.sum_univ_two]
    have hbc : G0 0 1 * G0 1 0 = G0 0 0 * G0 1 1 + 1 := by
      have := congrArg (· + G0 0 0 * G0 1 1) hdet
      rw [add_comm (G0 0 0 * G0 1 1), add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
      rw [this, add_comm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two, smul_eq_mul, htr, ite_true]
    · change G0 0 0 * G0 0 0 + G0 0 1 * G0 1 0 = (G0 0 0 + G0 1 1) * G0 0 0 + 1
      rw [hbc]; ring
    · change G0 0 0 * G0 0 1 + G0 0 1 * G0 1 1 = (G0 0 0 + G0 1 1) * G0 0 1 + 0
      ring
    · change G0 1 0 * G0 0 0 + G0 1 1 * G0 1 0 = (G0 0 0 + G0 1 1) * G0 1 0 + 0
      ring
    · change G0 1 0 * G0 0 1 + G0 1 1 * G0 1 1 = (G0 0 0 + G0 1 1) * G0 1 1 + 1
      rw [mul_comm (G0 1 0), hbc]; ring
  have hGB : G0.val * B = μ • (B * G0.val) := by
    have hmul := congrArg (· * G0.val) heig
    have hinv : (G0⁻¹).val * G0.val = 1 := congrArg Subtype.val (inv_mul_cancel G0)
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv, Matrix.mul_one, smul_mul_assoc] at hmul
    exact hmul
  have hway1 : (G0.val * G0.val) * B = (tr * μ) • (B * G0.val) + B := by
    rw [hCH, Matrix.add_mul, Matrix.one_mul, smul_mul_assoc, hGB, smul_smul]
  have hway2 : (G0.val * G0.val) * B = (μ ^ 2 * tr) • (B * G0.val) + μ ^ 2 • B := by
    rw [Matrix.mul_assoc, hGB, Matrix.mul_smul, ← Matrix.mul_assoc, hGB, smul_mul_assoc,
      smul_smul, Matrix.mul_assoc, hCH, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      smul_add, smul_smul, pow_two]
  have hlin : ((μ + 1) * μ * tr) • (B * G0.val) = (μ + 1) ^ 2 • B := by
    have heq := hway1.symm.trans hway2
    have hstep := congrArg (fun M => M + (tr * μ) • (B * G0.val) + μ ^ 2 • B) heq
    have h0_M : ∀ M : Matrix (Fin 2) (Fin 2) K, M + M = 0 := fun M => by
      ext i j; exact CharTwo.add_self_eq_zero _
    have hL : (tr * μ) • (B * G0.val) + B + (tr * μ) • (B * G0.val) + μ ^ 2 • B =
        (μ + 1) ^ 2 • B := by
      have h1 : (tr * μ) • (B * G0.val) + B + (tr * μ) • (B * G0.val) + μ ^ 2 • B =
          ((tr * μ) • (B * G0.val) + (tr * μ) • (B * G0.val)) + (μ ^ 2 • B + (1 : K) • B) := by
        rw [one_smul]; abel
      rw [h1, h0_M, zero_add, ← add_smul, AffineGroup.add_sq K, one_pow]
    have hR : (μ ^ 2 * tr) • (B * G0.val) + μ ^ 2 • B + (tr * μ) • (B * G0.val) + μ ^ 2 • B =
        ((μ + 1) * μ * tr) • (B * G0.val) := by
      have h1 : (μ ^ 2 * tr) • (B * G0.val) + μ ^ 2 • B + (tr * μ) • (B * G0.val) + μ ^ 2 • B =
          ((μ ^ 2 * tr) • (B * G0.val) + (tr * μ) • (B * G0.val)) +
            (μ ^ 2 • B + μ ^ 2 • B) := by abel
      rw [h1, h0_M, add_zero, ← add_smul]
      congr 1; ring
    rw [hL, hR] at hstep
    exact hstep.symm
  have hμ1' : μ + 1 ≠ 0 := fun h => hμ1 (by
    have := congrArg (· + 1) h
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this)
  have hBG : (μ * tr) • (B * G0.val) = (μ + 1) • B := by
    have h1 := congrArg ((μ + 1)⁻¹ • ·) hlin
    rw [smul_smul, smul_smul] at h1
    have hc1 : (μ + 1)⁻¹ * ((μ + 1) * μ * tr) = μ * tr := by
      rw [mul_assoc (μ + 1) μ tr, ← mul_assoc (μ + 1)⁻¹, inv_mul_cancel₀ hμ1', one_mul]
    have hc2 : (μ + 1)⁻¹ * (μ + 1) ^ 2 = μ + 1 := by
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hμ1', one_mul]
    rwa [hc1, hc2] at h1
  have hmulR := congrArg (· * G0.val) hBG
  rw [smul_mul_assoc, Matrix.mul_assoc, hCH, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    smul_add, smul_mul_assoc] at hmulR
  have hmulS := congrArg ((μ * tr) • ·) hmulR
  rw [smul_add, smul_comm (μ * tr) (μ * tr), smul_comm (μ * tr) tr, hBG,
    smul_comm (μ * tr) (μ + 1), hBG] at hmulS
  simp only [smul_smul] at hmulS
  rw [← add_smul] at hmulS
  have hscal_eq : μ * tr * (tr * (μ + 1)) + μ * tr * (μ * tr) = (μ + 1) * (μ + 1) := by
    by_contra hne
    have hdiff := congrArg (fun M => M + ((μ + 1) * (μ + 1)) • B) hmulS
    have h0_M : ((μ + 1) * (μ + 1)) • B + ((μ + 1) * (μ + 1)) • B = 0 := by
      ext i j; exact CharTwo.add_self_eq_zero _
    rw [h0_M, ← add_smul] at hdiff
    have hne' : μ * tr * (tr * (μ + 1)) + μ * tr * (μ * tr) + (μ + 1) * (μ + 1) ≠ 0 := fun h0 => by
      apply hne
      have := congrArg (· + (μ + 1) * (μ + 1)) h0
      rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
    exact hB ((smul_eq_zero.mp hdiff).resolve_left hne')
  have hcomb : μ ^ 2 + tr ^ 2 * μ + 1 =
      (μ * tr * (tr * (μ + 1)) + μ * tr * (μ * tr)) + (μ + 1) * (μ + 1) := by
    have htwo : ∀ a : K, a + a = 0 := CharTwo.add_self_eq_zero
    calc μ ^ 2 + tr ^ 2 * μ + 1
        = μ ^ 2 + tr ^ 2 * μ + 1 + ((μ * tr) ^ 2 + (μ * tr) ^ 2) + (μ + μ) := by
          rw [htwo, htwo, add_zero, add_zero]
      _ = (μ * tr * (tr * (μ + 1)) + μ * tr * (μ * tr)) + (μ + 1) * (μ + 1) := by ring
  rw [hcomb, hscal_eq, CharTwo.add_self_eq_zero]

private theorem sl2_parameter_eq_one_add {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {F : (SL2.group K).Flag} (d : F.Data)
    (q : F.Parameter (-(SL2.ω d + SL2.ω d))) (hq : q.vector ≠ 0) :
    (SL2.points K K (q.u 1)).val = 1 + SL2.tangentMatrix (SL2.lie K q.vector) := by
  classical
  let α : F.P := SL2.ω d + SL2.ω d
  let P : Fin 2 → Fin 2 → K[X] := fun i j => q.path.eval (SL2.entry K i j)
  let A : ℕ → Matrix (Fin 2) (Fin 2) K := fun k => Matrix.of fun i j => (P i j).coeff k
  have hP_eval : ∀ (i j : Fin 2) (t : K), (P i j).eval t = (SL2.points K K (q.u t)).val i j := by
    intro i j t
    rw [SL2.points_entry, ← q.path_at t]
    rfl
  have hA0 : A 0 = 1 := by
    ext i j
    change (P i j).coeff 0 = (1 : Matrix (Fin 2) (Fin 2) K) i j
    rw [Polynomial.coeff_zero_eq_eval_zero, hP_eval i j 0, q.zero, map_one]
    rfl
  have hA1 : A 1 = SL2.tangentMatrix (SL2.lie K q.vector) := by
    ext i j
    change (P i j).coeff 1 = SL2.tangentMatrix (SL2.lieMap K q.vector) i j
    rw [← Flag.Parameter.vector_apply q (SL2.entry K i j), SL2.lieMap_tangent]
    exact ((SL2.tangent_entries K ((SL2.group K).model.atVector q.vector) i j).symm.trans
      (SL2.at_jet K q.vector (SL2.entry K i j))).symm
  have hA1_ne : A 1 ≠ 0 := by
    intro h0
    apply hq
    apply (SL2.lie K).injective
    rw [map_zero]
    rw [hA1] at h0
    funext i
    fin_cases i
    · exact congrFun (congrFun h0 0) 0
    · exact congrFun (congrFun h0 0) 1
    · exact congrFun (congrFun h0 1) 0
  have hA_eig : ∀ (z : TorusPoints K F.rank) (k : ℕ),
      (SL2.points K K (F.T.τ z)).val * A k * (SL2.points K K (F.T.τ z)⁻¹).val =
        ((character (-α) z : K) ^ k) • A k := by
    intro z k
    set Gz : Matrix (Fin 2) (Fin 2) K := (SL2.points K K (F.T.τ z)).val
    set Gzi : Matrix (Fin 2) (Fin 2) K := (SL2.points K K (F.T.τ z)⁻¹).val
    set c : K := (character (-α) z : K)
    ext i j
    have hpoly : (∑ r : Fin 2, ∑ s : Fin 2, Polynomial.C (Gz i r) * P r s * Polynomial.C (Gzi s j)) =
        (P i j).comp (Polynomial.C c * Polynomial.X) := by
      apply Polynomial.funext
      intro t
      have hevL : Polynomial.eval t (∑ r : Fin 2, ∑ s : Fin 2, Polynomial.C (Gz i r) * P r s * Polynomial.C (Gzi s j)) =
          ∑ r : Fin 2, ∑ s : Fin 2, Gz i r * (SL2.points K K (q.u t)).val r s * Gzi s j := by
        change (Polynomial.evalRingHom t) _ = _
        simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, hP_eval]
      rw [hevL, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hP_eval]
      have hsc := congrArg (fun pt : (SL2.group K).Point K => (SL2.points K K pt).val i j)
        (q.scales z t)
      rw [map_mul, map_mul] at hsc
      rw [← hsc]
      change ∑ r : Fin 2, ∑ s : Fin 2, Gz i r * (SL2.points K K (q.u t)).val r s * Gzi s j =
        (Gz * (SL2.points K K (q.u t)).val * Gzi) i j
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hcoeff := congrArg (fun f : K[X] => (Polynomial.lcoeff K k) f) hpoly
    simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul] at hcoeff
    have hcomp : ((P i j).comp (Polynomial.C c * Polynomial.X)).coeff k =
        c ^ k * (P i j).coeff k := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
      change (Polynomial.lcoeff K k) _ = _
      rw [map_sum]
      rw [Finset.sum_eq_single k]
      · rw [Polynomial.lcoeff_apply, mul_pow, ← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.C_mul_monomial, Polynomial.coeff_monomial_same, mul_comm]
      · intro m _ hmk
        rw [Polynomial.lcoeff_apply, mul_pow, ← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.C_mul_monomial, Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne hmk.symm
      · intro hk
        rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul, map_zero]
    rw [hcomp] at hcoeff
    change (Gz * A k * Gzi) i j = c ^ k * (P i j).coeff k
    rw [← hcoeff, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  have hAk_zero : ∀ k : ℕ, 2 ≤ k → A k = 0 := by
    intro k hk
    by_contra hAk_ne
    have hpoly_ne : ∀ m : ℕ, 0 < m → ((Polynomial.X : K[X]) ^ m - 1) ≠ 0 := fun m hm h0 => by
      have hc := congrArg (fun f : K[X] => f.coeff m) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_left rfl, Polynomial.coeff_one,
        ite_eq_right (Nat.ne_of_gt hm), sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    let bad : K[X] := Polynomial.X * (Polynomial.X ^ 2 - 1) *
      (Polynomial.X ^ (2 * k) - 1) * (Polynomial.X ^ (2 * (k - 1)) - 1) *
      (Polynomial.X ^ (2 * (k + 1)) - 1)
    have hbad_ne : bad ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero Polynomial.X_ne_zero (hpoly_ne 2 (by omega)))
            (hpoly_ne (2 * k) (by omega)))
          (hpoly_ne (2 * (k - 1)) (by omega)))
        (hpoly_ne (2 * (k + 1)) (by omega))
    obtain ⟨u0, hu0⟩ := Infinite.exists_notMem_finset bad.roots.toFinset
    have hbad_u0 : bad.eval u0 ≠ 0 := fun hev =>
      hu0 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbad_ne).mpr hev))
    simp only [bad, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hbad_u0
    have hu0_ne : u0 ≠ 0 := fun h => hbad_u0 (by simp [h])
    have hu2 : u0 ^ 2 ≠ 1 := fun h => hbad_u0 (by simp [h])
    have hu2k : u0 ^ (2 * k) ≠ 1 := fun h => hbad_u0 (by simp [h])
    have hu2km1 : u0 ^ (2 * (k - 1)) ≠ 1 := fun h => hbad_u0 (by simp [h])
    have hu2kp1 : u0 ^ (2 * (k + 1)) ≠ 1 := fun h => hbad_u0 (by simp [h])
    let u : Kˣ := Units.mk0 u0 hu0_ne
    let z : TorusPoints K F.rank := cocharacter d.η u
    set c : K := (character (-α) z : K)
    have hc_val : c = (u0 ^ 2)⁻¹ := by
      change (character (-α) (cocharacter d.η u) : K) = (u0 ^ 2)⁻¹
      rw [character_pair]
      have hpair : Lattice.pair (-α) d.η = -2 := by
        rw [neg_pair]
        change -d.degree (SL2.ω d + SL2.ω d) = -2
        rw [d.degree_add, SL2.degree_ω]
        omega
      rw [hpair, zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      rfl
    have hc0 : c ≠ 0 := by rw [hc_val]; exact inv_ne_zero (pow_ne_zero 2 hu0_ne)
    have hc1 : c ≠ 1 := fun h => hu2 (by
      rw [hc_val] at h
      exact inv_eq_one.mp h)
    have hck1 : c ^ k ≠ 1 := fun h => hu2k (by
      rw [hc_val, inv_pow, ← pow_mul] at h
      exact inv_eq_one.mp h)
    let G0 : SL2.Mat K := SL2.points K K (F.T.τ z)
    have hq1 : c ^ 2 + (G0.val.trace) ^ 2 * c + 1 = 0 :=
      sl2_conj_eigenvalue_quad G0 (A 1) c hA1_ne hc1 (by
        have h := hA_eig z 1
        rw [pow_one, map_inv] at h
        exact h)
    have hqk : (c ^ k) ^ 2 + (G0.val.trace) ^ 2 * c ^ k + 1 = 0 :=
      sl2_conj_eigenvalue_quad G0 (A k) (c ^ k) hAk_ne hck1 (by
        have h := hA_eig z k
        rw [map_inv] at h
        exact h)
    have htr_sq : (G0.val.trace) ^ 2 = c + c⁻¹ := by
      have h1 := congrArg (· * c⁻¹) hq1
      rw [zero_mul, add_mul, add_mul, one_mul, pow_two, mul_assoc, mul_inv_cancel₀ hc0, mul_one,
        mul_assoc, mul_inv_cancel₀ hc0, mul_one] at h1
      have h2 := congrArg (· + (G0.val.trace) ^ 2) h1
      rw [zero_add] at h2
      have hre : c + G0.val.trace ^ 2 + c⁻¹ + G0.val.trace ^ 2 =
          (c + c⁻¹) + (G0.val.trace ^ 2 + G0.val.trace ^ 2) := by abel
      rw [hre, CharTwo.add_self_eq_zero, add_zero] at h2
      exact h2.symm
    rw [htr_sq] at hqk
    have hfac : (c ^ k + c) * (c ^ k + c⁻¹) = 0 := by
      calc (c ^ k + c) * (c ^ k + c⁻¹)
          = (c ^ k) ^ 2 + (c + c⁻¹) * c ^ k + c * c⁻¹ := by ring
        _ = (c ^ k) ^ 2 + (c + c⁻¹) * c ^ k + 1 := by rw [mul_inv_cancel₀ hc0]
        _ = 0 := hqk
    rcases mul_eq_zero.mp hfac with h_eq | h_eq
    · have hck_eq : c ^ k = c := by
        have := congrArg (· + c) h_eq
        rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
      have hkm1 : c ^ (k - 1) = 1 := by
        have hmul : c ^ (k - 1) * c = 1 * c := by
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega), hck_eq]
        exact mul_right_cancel₀ hc0 hmul
      rw [hc_val, inv_pow, ← pow_mul] at hkm1
      exact hu2km1 (inv_eq_one.mp hkm1)
    · have hck_eq : c ^ k = c⁻¹ := by
        have := congrArg (· + c⁻¹) h_eq
        rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
      have hkp1 : c ^ (k + 1) = 1 := by
        rw [pow_succ, hck_eq, inv_mul_cancel₀ hc0]
      rw [hc_val, inv_pow, ← pow_mul] at hkp1
      exact hu2kp1 (inv_eq_one.mp hkp1)
  ext i j
  rw [← hP_eval i j 1]
  have hdeg_le : (P i j).natDegree ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hne : (P i j).coeff (P i j).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega)
    exact hne (congrFun (congrFun (hAk_zero (P i j).natDegree (by omega)) i) j)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, mul_one]
  exact congrArg₂ (· + ·) (congrFun (congrFun hA0 i) j) (congrFun (congrFun hA1 i) j)

/-- **UNCONDITIONAL Condition (2) for `SL₂`** over every algebraically closed field `K` of
characteristic `2`: the explicit `K`-algebra isomorphism `sl2_involutions_equiv_cone K` is a
`G`-equivariant variety isomorphism realizing `expPoint (SL2.reductive K)`. -/
theorem sl2_expIsVarietyIso (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    ExpIsVarietyIso (SL2.reductive K) := by
  have red : (SL2.group K).Reductive := SL2.reductive K
  let e := sl2_involutions_equiv_cone K
  refine ⟨e, sl2_involutions_equiv_cone_rationalIso K, ?_⟩
  have hpoint_eq : ∀ x : {v : (SL2.group K).lie // (SL2.group K).rsq v = 0},
      (SL2.points K K (expPoint red x).1).val = 1 + SL2.tangentMatrix (SL2.lie K x.1) →
      involutionEval (expPoint red x).1 (expPoint red x).2 =
        (coneEval x.1 x.2).comp e.toAlgHom := by
    intro x hM
    apply Ideal.Quotient.algHom_ext K
    apply SL2.hom_ext K
    intro i j
    change (expPoint red x).1.eval (SL2.entry K i j) =
      coneEval x.1 x.2 (e (Inversion.restrict (SL2.group K).σ (SL2.entry K i j)))
    rw [sl2_equiv_entry K i j, map_add, coneEval_poly, SL2.at_jet]
    have hpt_ij : (expPoint red x).1.eval (SL2.entry K i j) =
        (1 + SL2.tangentMatrix (SL2.lie K x.1)) i j := by
      rw [← SL2.points_entry]
      exact congrFun (congrFun hM i) j
    rw [hpt_ij, Matrix.add_apply, Matrix.one_apply]
    congr 1
    · split_ifs <;> simp
    · change SL2.tangentMatrix (SL2.lieMap K x.1) i j = _
      rw [SL2.lieMap_tangent]
      exact (SL2.tangent_entries K ((SL2.group K).model.atVector x.1) i j).symm.trans
        (SL2.at_jet K x.1 (SL2.entry K i j))
  -- First establish the identity at a cascade element `X ≠ 0`.
  let := red.domain
  obtain ⟨⟨F⟩, hdata⟩ := root_data_existence K (SL2.group K) red
  obtain ⟨d⟩ := hdata F
  obtain ⟨hrank, hnod⟩ := root_structure K (SL2.group K) red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, he⟩ := rc.extend red
  have hex : d.Expansion := hs.lattice hrank.central
  have hp : d.PositiveHeights := hs.support.signed.positive
  have hw : d.InvolutiveLongest := (hs.longestRepresentative hrank.central).involutive
  have himp : F.Implements p.n d.w₀.toLinearMap := hs.longest hrank.central
  have hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus := hs.conjugates hrank.central
  let fr := buildNCompatFrame p hs hnod hrank himp
  let pStar := fr.toRootGroups hs hnod hrank
  let hstr := hs.support.strong p
  let X := (p.curve hstr).tangent
  have hX_rsq : (SL2.group K).rsq X = 0 := (p.curve hstr).tangent_rsq
  let α : F.P := SL2.ω d + SL2.ω d
  have hα_root : α ∈ d.roots := by rw [SL2.roots d]; exact Finset.mem_singleton_self _
  have hα_casc : α ∈ d.cascade := by rw [SL2.cascade_all d]; exact hα_root
  have hX_eq : X = (p.member ⟨α, hα_casc⟩).minus.vector := by
    have hX_sum : X = ∑ γ : d.cascade, (p.member γ).minus.vector := by
      dsimp only [X]
      rw [← p.tangent_sum hstr, ← Finset.sum_attach d.cascade p.vectors, Finset.attach_eq_univ]
      exact Finset.sum_congr rfl fun γ _ => p.vectors_eq (d.recursion.subset γ.property)
    rw [hX_sum]
    have hcasc_eq : d.cascade = {α} := by rw [SL2.cascade_all d, SL2.roots d]
    rw [Finset.sum_eq_single_of_mem ⟨α, hα_casc⟩ (Finset.mem_univ _)]
    intro γ _ hne
    exfalso
    apply hne
    apply Subtype.ext
    exact Finset.mem_singleton.mp (hcasc_eq ▸ γ.property)
  have hminus_ne : (p.member ⟨α, hα_casc⟩).minus.vector ≠ 0 := by
    intro h0
    have hcor_ne : (p.member ⟨α, hα_casc⟩).corootTangent ≠ 0 := by
      apply (p.member ⟨α, hα_casc⟩).coroot_ne (b := SL2.ω d)
      have hp1 : Lattice.pair (SL2.ω d) (d.coroot α) = 1 := by
        rw [← SL2.η d]; exact SL2.degree_ω d
      rw [hp1, Int.cast_one]
      exact one_ne_zero
    have hbr := (p.member ⟨α, hα_casc⟩).coroot_bracket hα_root
    rw [model_ad_symm, h0, map_zero] at hbr
    exact hcor_ne hbr.symm
  have hX_ne : X ≠ 0 := by
    rw [hX_eq]
    exact hminus_ne
  have hyStar_eq : yStar hex hp pStar = (p.member ⟨α, hα_casc⟩).minus.u 1 := by
    unfold yStar correctedPoint
    have hw4_empty : weightNeg4 d = ∅ := by
      ext β
      simp only [weightNeg4, Extension.RootWeights.negatedRoots, Finset.mem_filter,
        Finset.notMem_empty, iff_false, not_and]
      intro hβ hdeg4
      rcases (d.mem_signedRoots _).mp hβ.1 with hp' | hn'
      · rw [SL2.roots d, Finset.mem_singleton] at hp'
        rw [hp', d.degree_add, SL2.degree_ω] at hdeg4
        omega
      · rw [SL2.roots d, Finset.mem_singleton] at hn'
        have hβ_eq : β = -α := neg_eq_iff_eq_neg.mp hn'
        rw [hβ_eq] at hdeg4
        have hneg : d.degree (-α) = -d.degree α := neg_pair _ _
        rw [hneg, d.degree_add, SL2.degree_ω] at hdeg4
        omega
    have hneg4_nil : neg4List d = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro β _
      exact Finset.notMem_empty β.val (hw4_empty ▸ β.property)
    have hcorr1 : correctionProduct hex hp pStar 1 = 1 := by
      unfold correctionProduct
      rw [hneg4_nil]
      rfl
    rw [hcorr1, mul_one, fr.toRootGroups_lowerProduct hs hnod hrank hex hw 1]
    have horder_eq : d.order = [⟨α, hα_casc⟩] := by
      have hcasc_eq : d.cascade = {α} := by rw [SL2.cascade_all d, SL2.roots d]
      have hall_eq : ∀ a : d.cascade, a = ⟨α, hα_casc⟩ := fun a =>
        Subtype.ext (Finset.mem_singleton.mp (hcasc_eq ▸ a.property))
      cases ho : d.order with
      | nil =>
        have hm := d.order_mem ⟨α, hα_casc⟩
        rw [ho] at hm
        exact absurd hm (List.not_mem_nil)
      | cons a tl =>
        cases tl with
        | nil => rw [hall_eq a]
        | cons b tl' =>
          have hord := d.ordered
          unfold Flag.Data.Ordered at hord
          rw [ho, List.pairwise_cons] at hord
          have hp0 := hord.1 b (List.mem_cons_self ..)
          rw [hall_eq a, hall_eq b, (d.reflection α hα_root).1] at hp0
          omega
    change (d.order.map fun i => (p.member i).minus.u 1).prod = _
    rw [horder_eq]
    simp
  have hM_X : (SL2.points K K (expPoint red ⟨X, hX_rsq⟩).1).val =
      1 + SL2.tangentMatrix (SL2.lie K X) := by
    rw [expPoint_X_eq_yStar fr red rc hs he hnod hrank hex hp hw himp hopp, hyStar_eq, hX_eq]
    exact sl2_parameter_eq_one_add d (p.member ⟨α, hα_casc⟩).minus hminus_ne
  -- Transport to every `x ∈ N_{SL₂}(K)`.
  intro x
  apply hpoint_eq x
  by_cases hx0 : x.1 = 0
  · have hxeq : x = ⟨0, (SL2.group K).local_rsq_zero⟩ := Subtype.ext hx0
    rw [hxeq, expPoint_zero, map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SL2.tangentMatrix]
  · obtain ⟨g, hg⟩ := sl2_nonzero_nilpotent_conjugate ⟨X, hX_rsq⟩ x hX_ne hx0
    have heqv := expPoint_equivariant red g ⟨X, hX_rsq⟩
    have hx_eq : (⟨localAd g X, by rw [localAd_sq, hX_rsq, map_zero]⟩ :
        {v : (SL2.group K).lie // (SL2.group K).rsq v = 0}) = x := Subtype.ext hg
    rw [← hx_eq, heqv, map_mul, map_mul]
    change (SL2.points K K g).val * (SL2.points K K (expPoint red ⟨X, hX_rsq⟩).1).val *
      (SL2.points K K g⁻¹).val = _
    have hginv : (SL2.points K K g).val * (SL2.points K K g⁻¹).val = 1 :=
      congrArg Subtype.val (show SL2.points K K g * SL2.points K K g⁻¹ = 1 by
        rw [← map_mul, mul_inv_cancel, map_one])
    rw [hM_X, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hginv, ← sl2_localAd_matrix g X]

/-! #### Concrete `SL₂` Verification: `(5)` (`sl2_coneOrNormHasGoodFiltration`) -/

private theorem sl2_nabla_finrank {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {F : (SL2.group K).Flag} (d : F.Data) (q : ℕ) :
    Module.finrank K (d.nabla (q • SL2.ω d)) = q + 1 := by
  have red : (SL2.group K).Reductive := SL2.reductive K
  obtain ⟨E⟩ := (CharTwo.theoremB K (SL2.group K) red F d).cohomological.associated
  let B := E.split d.cartanDegreeGrading (SL2.group K).untwistGrading
  -- Step 1: `d.nabla (q • ω) ≃ₗ[K] d.cartanPiece d.degree q`.
  let i0 : d.Λ := SL2.index d q
  have hi0_deg : d.degree i0.val = (q : ℤ) := SL2.degree_multiple d q
  let toPiece : d.nabla (q • SL2.ω d) →ₗ[K] d.cartanPiece d.degree q :=
    { toFun := fun x => ⟨d.cartanFamily.incl i0 x, by
        intro j hj
        have hne : j ≠ i0 := fun h => hj (h ▸ hi0_deg)
        exact Finsupp.single_eq_of_ne hne⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun c x => Subtype.ext (map_smul _ c x) }
  have htoPiece_bij : Function.Bijective toPiece := by
    constructor
    · intro x y hxy
      have h1 : d.cartanFamily.component i0 (d.cartanFamily.incl i0 x) =
          d.cartanFamily.component i0 (d.cartanFamily.incl i0 y) :=
        congrArg (fun z : d.cartanPiece d.degree q => d.cartanFamily.component i0 z.val) hxy
      have hx : d.cartanFamily.component i0 (d.cartanFamily.incl i0 x) = x :=
        IndexedAlgebra.component_incl d.cartanFamily i0 x
      have hy : d.cartanFamily.component i0 (d.cartanFamily.incl i0 y) = y :=
        IndexedAlgebra.component_incl d.cartanFamily i0 y
      exact hx.symm.trans (h1.trans hy)
    · intro z
      refine ⟨d.cartanFamily.component i0 z.val, Subtype.ext ?_⟩
      apply d.cartan_ext
      intro j
      by_cases hj : j = i0
      · subst hj
        exact congrArg Subtype.val
          (IndexedAlgebra.component_incl d.cartanFamily i0 (d.cartanFamily.component i0 z.val))
      · have hdeg_ne : d.degree j.val ≠ (q : ℤ) := fun h => hj ((SL2.row d q j).mp h)
        change (Finsupp.single i0 ((d.cartanFamily.component i0 z.val).val)) j = z.val.val.coeff j
        rw [Finsupp.single_eq_of_ne hj, z.property j hdeg_ne]
  have hrk1 : Module.finrank K (d.nabla (q • SL2.ω d)) =
      Module.finrank K (d.cartanPiece d.degree q) :=
    (LinearEquiv.ofBijective toPiece htoPiece_bij).finrank_eq
  -- Step 2: `d.cartanPiece d.degree q ≃ₗ[K] Untwist.sub ((SL2.group K).Hq q)`.
  have hB_mem : ∀ y : d.Cartan,
      B.lift y ∈ Untwist.sub ((SL2.group K).Hq q) ↔ y ∈ d.cartanPiece d.degree q := fun y => by
    rw [← (SL2.group K).untwistGrading_nat]
    exact B.graded q y
  let toUntw : d.cartanPiece d.degree q →ₗ[K] Untwist.sub ((SL2.group K).Hq q) :=
    { toFun := fun y => ⟨B.lift y.val, (hB_mem y.val).mpr y.property⟩
      map_add' := fun x y => Subtype.ext (map_add B.lift x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul B.lift c x.val) }
  have htoUntw_bij : Function.Bijective toUntw := by
    constructor
    · intro x y hxy
      have hval : (toUntw x).val = (toUntw y).val := congrArg Subtype.val hxy
      exact Subtype.ext (B.lift.injective hval)
    · intro z
      obtain ⟨y, hy⟩ := B.lift.surjective z.val
      have hy_mem : y ∈ d.cartanPiece d.degree q := (hB_mem y).mp (hy.symm ▸ z.property)
      exact ⟨⟨y, hy_mem⟩, Subtype.ext hy⟩
  have hrk2 : Module.finrank K (d.cartanPiece d.degree q) =
      Module.finrank K (Untwist.sub ((SL2.group K).Hq q)) :=
    (LinearEquiv.ofBijective toUntw htoUntw_bij).finrank_eq
  -- Step 3: Explicit `K`-basis of `Untwist.sub ((SL2.group K).Hq q)` of size `q + 1`.
  let degIdx : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun a b => Finsupp.single 0 a + Finsupp.single 1 b
  let mon : Fin (q + 1) → MvPolynomial (Fin 2) K :=
    fun k => MvPolynomial.X 0 ^ k.val * MvPolynomial.X 1 ^ (q - k.val)
  have hmon_hom : ∀ k : Fin (q + 1), (mon k).IsHomogeneous q := fun k => by
    have h0 : (MvPolynomial.X (0 : Fin 2) ^ k.val : MvPolynomial (Fin 2) K).IsHomogeneous k.val := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow k.val
    have h1 : (MvPolynomial.X (1 : Fin 2) ^ (q - k.val) : MvPolynomial (Fin 2) K).IsHomogeneous (q - k.val) := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).pow (q - k.val)
    have hsum : k.val + (q - k.val) = q := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)
    exact hsum ▸ h0.mul h1
  let v_bas : Fin (q + 1) → Untwist.sub ((SL2.group K).Hq q) :=
    fun k => ⟨Untwist.of K (SL2.group K).H (SL2.cup K (mon k)), by
      rw [Untwist.mem_sub, Untwist.val_of, SL2.cup_degree K q]
      exact hmon_hom k⟩
  have hmon_eq : ∀ k : Fin (q + 1),
      mon k = MvPolynomial.monomial (degIdx k.val (q - k.val)) (1 : K) := by
    intro k
    dsimp only [mon, degIdx]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  have hv_indep : LinearIndependent K v_bas := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hc_val : (∑ j : Fin (q + 1), (c j) ^ 2 • mon j) = 0 := by
      have h1 := congrArg (fun x : Untwist.sub ((SL2.group K).Hq q) =>
        (SL2.cup K).symm (Untwist.val x.val)) hc
      have h0_eq : (SL2.cup K).symm (Untwist.val (0 : Untwist.sub ((SL2.group K).Hq q)).val) = 0 := by
        change (SL2.cup K).symm (Untwist.val (0 : Untwist K (SL2.group K).H)) = 0
        exact map_zero _
      rw [Submodule.coe_sum, h0_eq] at h1
      change (SL2.cup K).symm ((Untwist.of K _).symm (∑ j, (c j • v_bas j).val)) = 0 at h1
      rw [map_sum, map_sum] at h1
      refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
      change (c j) ^ 2 • mon j = (SL2.cup K).symm (Untwist.val (c j • (v_bas j).val))
      rw [Untwist.val_smul, Untwist.val_of, map_smul, AlgEquiv.symm_apply_apply]
    have hcoeff := congrArg (fun f : MvPolynomial (Fin 2) K =>
      f.coeff (degIdx k.val (q - k.val))) hc_val
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    rw [Finset.sum_eq_single k] at hcoeff
    · rw [hmon_eq k, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left rfl,
        smul_eq_mul, mul_one] at hcoeff
      exact eq_zero_of_pow_eq_zero hcoeff
    · intro j _ hjk
      rw [hmon_eq j, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_right]
      · simp
      · intro heq
        apply hjk
        apply Fin.ext
        have h0 := congrArg (fun d' : Fin 2 →₀ ℕ => d' 0) heq
        simpa [degIdx] using h0
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v_bas) := by
    intro z _
    let p : MvPolynomial (Fin 2) K := (SL2.cup K).symm (Untwist.val z.val)
    have hp_hom : p.IsHomogeneous q := by
      rw [← SL2.cup_degree K q, AlgEquiv.apply_symm_apply]
      exact z.property
    have hp_sum : p = ∑ k : Fin (q + 1), (p.coeff (degIdx k.val (q - k.val))) • mon k := by
      ext e
      rw [MvPolynomial.coeff_sum]
      by_cases he : e 0 + e 1 = q
      · let k0 : Fin (q + 1) := ⟨e 0, by omega⟩
        have he_eq : degIdx k0.val (q - k0.val) = e := by
          ext i
          fin_cases i
          · simp [degIdx, k0]
          · simp [degIdx, k0]; omega
        rw [Finset.sum_eq_single k0]
        · rw [hmon_eq k0, he_eq, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
            ite_eq_left rfl, smul_eq_mul, mul_one]
        · intro j _ hjk
          rw [hmon_eq j, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_right]
          · simp
          · intro hje
            apply hjk
            apply Fin.ext
            have h0 := congrArg (fun d' : Fin 2 →₀ ℕ => d' 0) hje
            simpa [degIdx, k0] using h0
        · intro hk0; exact absurd (Finset.mem_univ k0) hk0
      · have hp0 : p.coeff e = 0 := by
          by_contra hnz
          have hd := hp_hom hnz
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Fin.sum_univ_two] at hd
          simp at hd
          exact he hd
        rw [hp0]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hmon_eq j, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_right]
        · simp
        · intro hje
          apply he
          have h0 := congrArg (fun d' : Fin 2 →₀ ℕ => d' 0) hje
          have h1 := congrArg (fun d' : Fin 2 →₀ ℕ => d' 1) hje
          simp [degIdx] at h0 h1
          have := Nat.lt_succ_iff.mp j.isLt
          omega
    choose rt hrt using fun k : Fin (q + 1) =>
      IsAlgClosed.exists_pow_nat_eq (p.coeff (degIdx k.val (q - k.val))) (by decide : 0 < 2)
    have hz_eq : z = ∑ k : Fin (q + 1), rt k • v_bas k := by
      apply Subtype.ext
      apply (Untwist.of K (SL2.group K).H).symm.injective
      rw [Submodule.coe_sum]
      change Untwist.val z.val = (Untwist.of K (SL2.group K).H).symm (∑ k : Fin (q + 1), (rt k • v_bas k).val)
      have hcup : Untwist.val z.val = SL2.cup K p := (AlgEquiv.apply_symm_apply _ _).symm
      rw [hcup, hp_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change SL2.cup K (p.coeff (degIdx k.val (q - k.val)) • mon k) =
        Untwist.val (rt k • (v_bas k).val)
      rw [Untwist.val_smul, Untwist.val_of, hrt k, map_smul]
    rw [hz_eq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let bas := Module.Basis.mk hv_indep hv_span
  have hrk3 : Module.finrank K (Untwist.sub ((SL2.group K).Hq q)) = q + 1 := by
    rw [Module.finrank_eq_card_basis bas, Fintype.card_fin]
  rw [hrk1, hrk2, hrk3]

private theorem sl2_cone_even_weights_and_W2 {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {F : (SL2.group K).Flag} (d : F.Data) :
    let G := SL2.group K
    let X_R := G.coneAction (SL2.reductive K).smooth
    (G.polyD.restrict (SL2.h K) ∈ d.W X_R.rep 2 ∧
     G.polyD.restrict (SL2.u K) ∈ d.W X_R.rep 2 ∧
     G.polyD.restrict (SL2.v K) ∈ d.W X_R.rep 2) ∧
    (∀ x : G.Cone, ∃ n : ℕ, x ∈ d.W X_R.rep (2 * (n : ℤ))) ∧
    (∀ m : ℤ, d.W X_R.rep (2 * m + 1) = d.W X_R.rep (2 * m)) := by
  intro G X_R
  have red : G.Reductive := SL2.reductive K
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, _⟩ := rc.extend red
  let α : F.P := SL2.ω d + SL2.ω d
  have hα_root : α ∈ d.roots := by rw [SL2.roots d]; exact Finset.mem_singleton_self _
  have hα_casc : α ∈ d.cascade := by rw [SL2.cascade_all d]; exact hα_root
  let rt : d.Root α := p.member ⟨α, hα_casc⟩
  let eL : Fin 3 → G.lie := ![rt.corootTangent, rt.plus.vector, rt.minus.vector]
  let wL : Fin 3 → F.P := ![0, α, -α]
  have heL_wt : ∀ k : Fin 3, F.T.Weight (wL k) (eL k) := by
    intro k
    fin_cases k
    · intro t
      have hcomm : localAd (F.T.τ t) rt.corootTangent = rt.corootTangent := by
        apply Subtype.ext; apply Dual.ext; intro a
        have hv1 := rt.coroot_velocity.conj (F.T.τ t) a
        have hv2 := rt.coroot_velocity a
        have hfn : (fun s : K =>
            (F.T.τ t * F.T.τ (cocharacter (d.coroot α) (Symbol.RationalPath.unitLine 1 s)) *
              (F.T.τ t)⁻¹).eval a) =
            (fun s : K => (F.T.τ (cocharacter (d.coroot α)
              (Symbol.RationalPath.unitLine 1 s))).eval a) := by
          funext s
          have hmul : F.T.τ t * F.T.τ (cocharacter (d.coroot α) (Symbol.RationalPath.unitLine 1 s)) *
              (F.T.τ t)⁻¹ = F.T.τ (cocharacter (d.coroot α) (Symbol.RationalPath.unitLine 1 s)) := by
            rw [← map_inv, ← map_mul, ← map_mul, mul_comm t, mul_assoc, mul_inv_cancel, mul_one]
          rw [hmul]
        rw [hfn] at hv1
        exact Symbol.RationalPath.First.unique hv1 hv2
      simpa [eL, wL, character_zero] using hcomm
    · exact rt.plus.vector_weight
    · exact rt.minus.vector_weight
  have hcor_ne : rt.corootTangent ≠ 0 := by
    apply rt.coroot_ne (b := SL2.ω d)
    have hp1 : Lattice.pair (SL2.ω d) (d.coroot α) = 1 := by
      rw [← SL2.η d]; exact SL2.degree_ω d
    rw [hp1, Int.cast_one]
    exact one_ne_zero
  have heL_ne : ∀ k : Fin 3, eL k ≠ 0 := by
    have hbr := rt.coroot_bracket hα_root
    intro k
    fin_cases k
    · exact hcor_ne
    · intro h0; change rt.plus.vector = 0 at h0; rw [h0, map_zero] at hbr; exact hcor_ne hbr.symm
    · intro h0; change rt.minus.vector = 0 at h0
      rw [model_ad_symm, h0, map_zero] at hbr; exact hcor_ne hbr.symm
  have hd0 : d.degree (0 : F.P) = 0 := d.degree_zero
  have hd1 : d.degree α = 2 := by rw [d.degree_add, SL2.degree_ω]; omega
  have hd2 : d.degree (-α) = -2 := by rw [Flag.Data.degree, neg_pair]; change -d.degree α = -2; omega
  have hwL_deg : ∀ k : Fin 3, d.degree (wL k) = ![0, 2, -2] k := fun k => by
    fin_cases k
    · exact hd0
    · exact hd1
    · exact hd2
  have hwL_inj : Function.Injective wL := by
    intro i j hij
    have hdeg := congrArg d.degree hij
    rw [hwL_deg i, hwL_deg j] at hdeg
    fin_cases i <;> fin_cases j <;> simp at hdeg ⊢
  have heL_indep : LinearIndependent K eL := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hproj := congrArg (d.weightProj (wL k)) hc
    rw [map_zero, map_sum] at hproj
    rw [Finset.sum_eq_single k] at hproj
    · rw [map_smul, d.weightProj_same (heL_wt k)] at hproj
      exact (smul_eq_zero.mp hproj).resolve_right (heL_ne k)
    · intro j _ hjk
      rw [map_smul, d.weightProj_other (fun h : wL k = wL j => hjk (hwL_inj h.symm)) (heL_wt j),
        smul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  let bL : Module.Basis (Fin 3) K G.lie :=
    basisOfLinearIndependentOfCardEqFinrank heL_indep (by rw [SL2.dimension K, Fintype.card_fin])
  let L1 : Submodule K G.Q := Submodule.span K {SL2.h K, SL2.u K, SL2.v K}
  have hjet_mem_L1 : ∀ f : SL2.Coord K, G.linearJet f ∈ L1 := by
    intro f
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (SL2.ideal K) f
    induction P using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, linearJet_scalar]
      exact L1.zero_mem
    | add P Q hP hQ =>
      rw [map_add, map_add]
      exact L1.add_mem hP hQ
    | mul_X P idx hP =>
      have hidx : G.linearJet (SL2.quotient K (MvPolynomial.X idx)) ∈ L1 := by
        rcases idx with ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · exact Submodule.subset_span (Set.mem_insert (SL2.h K) _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert (SL2.u K) _))
        · exact Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton (SL2.v K))))
        · change G.linearJet (SL2.e K) ∈ L1
          rw [SL2.jet_e K]
          exact Submodule.subset_span (Set.mem_insert (SL2.h K) _)
      rw [map_mul, linearJet_product]
      exact L1.add_mem (L1.smul_mem _ hidx) (L1.smul_mem _ hP)
  have hL1_stable : ∀ (g : G.Point K) (x : G.Q), x ∈ L1 → G.adjoint.act g x ∈ L1 := by
    intro g x hx
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact L1.zero_mem)
      (fun a b _ _ ha hb => by rw [map_add]; exact L1.add_mem ha hb)
      (fun c a _ ha => by rw [map_smul]; exact L1.smul_mem c ha) hx
    intro y hy
    have hact_jet : ∀ f : SL2.Coord K, G.adjoint.act g (G.linearJet f) ∈ L1 := fun f => by
      rw [G.adjoint_act g, Hom.pullQ_linearJet]
      exact hjet_mem_L1 _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact hact_jet (SL2.a K)
    · exact hact_jet (SL2.b K)
    · exact hact_jet (SL2.c K)
  let mkL1 : (G.lie →ₗ[K] K) →ₗ[K] G.Q :=
    { toFun := fun f =>
        f ((SL2.lie K).symm ![1, 0, 0]) • SL2.h K +
        f ((SL2.lie K).symm ![0, 1, 0]) • SL2.u K +
        f ((SL2.lie K).symm ![0, 0, 1]) • SL2.v K
      map_add' := fun f₁ f₂ => by simp only [LinearMap.add_apply, add_smul]; abel
      map_smul' := fun c f => by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hmkL1_mem : ∀ f : G.lie →ₗ[K] K, mkL1 f ∈ L1 := fun f =>
    L1.add_mem (L1.add_mem (L1.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
      (L1.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
      (L1.smul_mem _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hmkL1_eval : ∀ (f : G.lie →ₗ[K] K) (x : G.lie), G.model.atVector x (mkL1 f) = f x := by
    intro f x
    have hx_decomp : x = SL2.lie K x 0 • (SL2.lie K).symm ![1, 0, 0] +
        SL2.lie K x 1 • (SL2.lie K).symm ![0, 1, 0] +
        SL2.lie K x 2 • (SL2.lie K).symm ![0, 0, 1] := by
      apply (SL2.lie K).injective
      rw [map_add, map_add, map_smul, map_smul, map_smul,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      funext i
      fin_cases i <;> simp
    change G.model.atVector x (f ((SL2.lie K).symm ![1, 0, 0]) • SL2.h K +
        f ((SL2.lie K).symm ![0, 1, 0]) • SL2.u K +
        f ((SL2.lie K).symm ![0, 0, 1]) • SL2.v K) = f x
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    conv_rhs => rw [hx_decomp, map_add, map_add, map_smul, map_smul, map_smul]
    have hh : G.model.atVector x (SL2.h K) = SL2.lie K x 0 := by rw [SL2.at_jet]; rfl
    have hu : G.model.atVector x (SL2.u K) = SL2.lie K x 1 := by rw [SL2.at_jet]; rfl
    have hv : G.model.atVector x (SL2.v K) = SL2.lie K x 2 := by rw [SL2.at_jet]; rfl
    rw [hh, hu, hv, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hL1_ext : ∀ {y₁ y₂ : G.Q}, y₁ ∈ L1 → y₂ ∈ L1 →
      (∀ x : G.lie, G.model.atVector x y₁ = G.model.atVector x y₂) → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₂ hev
    have hcoeff : ∀ y ∈ L1, y =
        G.model.atVector ((SL2.lie K).symm ![1, 0, 0]) y • SL2.h K +
        G.model.atVector ((SL2.lie K).symm ![0, 1, 0]) y • SL2.u K +
        G.model.atVector ((SL2.lie K).symm ![0, 0, 1]) y • SL2.v K := by
      intro y hy
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          rw [map_add, map_add, map_add, add_smul, add_smul, add_smul]
          conv_lhs => rw [ha, hb]
          abel)
        (fun c a _ ha => by
          simp only [map_smul, smul_eq_mul]
          conv_lhs => rw [ha]
          simp only [smul_add, smul_smul])
        hy
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · have h0 : G.model.atVector ((SL2.lie K).symm ![1, 0, 0]) (SL2.h K) = 1 := by
          rw [SL2.at_jet]; exact congrFun ((SL2.lie K).apply_symm_apply ![1, 0, 0]) 0
        have h1 : G.model.atVector ((SL2.lie K).symm ![0, 1, 0]) (SL2.h K) = 0 := by
          rw [SL2.at_jet]; exact congrFun ((SL2.lie K).apply_symm_apply ![0, 1, 0]) 0
        have h2 : G.model.atVector ((SL2.lie K).symm ![0, 0, 1]) (SL2.h K) = 0 := by
          rw [SL2.at_jet]; exact congrFun ((SL2.lie K).apply_symm_apply ![0, 0, 1]) 0
        rw [h0, h1, h2]; simp
      · have h0 : G.model.atVector ((SL2.lie K).symm ![1, 0, 0]) (SL2.u K) = 0 := by
          rw [SL2.at_jet]; exact congrFun ((SL2.lie K).apply_symm_apply ![1, 0, 0]) 1
        have h1 : G.model.atVector ((SL2.lie K).symm ![0, 1, 0]) (SL2.u K) = 1 := by
          rw [SL2.at_jet]; exact congrFun ((SL2.lie K).apply_symm_apply ![0, 1, 0]) 1
        have h2 : G.model.atVector ((SL2.lie K).symm ![0, 0, 1]) (SL2.u K) = 0 := by
          rw [SL2.at_jet]; exact congrFun ((SL2.lie K).apply_symm_apply ![0, 0, 1]) 1
        rw [h0, h1, h2]; simp
      · have h0 : G.model.atVector ((SL2.lie K).symm ![1, 0, 0]) (SL2.v K) = 0 := by
          rw [SL2.at_jet]; exact congrFun ((SL2.lie K).apply_symm_apply ![1, 0, 0]) 2
        have h1 : G.model.atVector ((SL2.lie K).symm ![0, 1, 0]) (SL2.v K) = 0 := by
          rw [SL2.at_jet]; exact congrFun ((SL2.lie K).apply_symm_apply ![0, 1, 0]) 2
        have h2 : G.model.atVector ((SL2.lie K).symm ![0, 0, 1]) (SL2.v K) = 1 := by
          rw [SL2.at_jet]; exact congrFun ((SL2.lie K).apply_symm_apply ![0, 0, 1]) 2
        rw [h0, h1, h2]; simp
    rw [hcoeff y₁ hy₁, hcoeff y₂ hy₂, hev, hev, hev]
  let zQ : Fin 3 → G.Q := fun k => mkL1 (bL.coord k)
  have hzQ_wt : ∀ k : Fin 3, zQ k ∈ d.weight G.adjoint.rep (-wL k) := by
    intro k t ht
    obtain ⟨s, rfl⟩ := ht
    rw [G.adjoint.act_rep]
    apply hL1_ext (hL1_stable (F.T.τ s) (zQ k) (hmkL1_mem _))
      (L1.smul_mem _ (hmkL1_mem _))
    intro x
    have h_at : G.model.atVector x (G.adjoint.act (F.T.τ s) (zQ k)) =
        G.model.atVector (localAd (F.T.τ s)⁻¹ x) (zQ k) := by
      rw [G.adjoint_act (F.T.τ s), Hom.pullQ_eval_atVector, localAd, inv_inv]
    rw [h_at, map_smul, hmkL1_eval, hmkL1_eval]
    have hbL : ∀ m : Fin 3, bL m = eL m := fun m => by simp [bL]
    have hcoord_s : bL.coord k (localAd (F.T.τ s)⁻¹ x) =
        (character (-wL k) s : K) * bL.coord k x := by
      conv_lhs => rw [← bL.sum_repr x]
      rw [map_sum, map_sum]
      rw [Finset.sum_eq_single k]
      · rw [map_smul, map_smul, show (F.T.τ s)⁻¹ = F.T.τ s⁻¹ from (map_inv F.T.τ s).symm,
          hbL k, heL_wt k s⁻¹, map_smul, ← hbL k, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same]
        simp only [smul_eq_mul, mul_one]
        rw [show (character (wL k) s⁻¹ : K) = (character (-wL k) s : K) from by
          rw [character_inv, character_neg], mul_comm]
        rfl
      · intro j _ hjk
        rw [map_smul, map_smul, show (F.T.τ s)⁻¹ = F.T.τ s⁻¹ from (map_inv F.T.τ s).symm,
          hbL j, heL_wt j s⁻¹, map_smul, ← hbL j, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hjk)]
        simp
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simpa only [smul_eq_mul, show d.weights.χ (-wL k) (F.T.τ s) = (character (-wL k) s : K) from
      F.T.χ_apply (-wL k) s] using hcoord_s
  have hL1_eq_span_zQ : ∀ y ∈ L1, ∃ c : Fin 3 → K, y = ∑ k : Fin 3, c k • zQ k := by
    intro y hy
    refine ⟨fun k => G.model.atVector (eL k) y, ?_⟩
    apply hL1_ext hy (Submodule.sum_mem _ fun k _ => L1.smul_mem _ (hmkL1_mem _))
    intro x
    rw [map_sum]
    have hev_lin : ∀ a b : G.lie, G.model.atVector (a + b) y =
        G.model.atVector a y + G.model.atVector b y := by
      intro a b
      refine Submodule.span_induction ?_ (by simp)
        (fun p q _ _ hp hq => by simp only [map_add]; rw [hp, hq]; abel)
        (fun c p _ hp => by simp only [map_smul, hp, smul_add]) hy
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · rw [SL2.at_jet, SL2.at_jet, SL2.at_jet]; rfl
      · rw [SL2.at_jet, SL2.at_jet, SL2.at_jet]; rfl
      · rw [SL2.at_jet, SL2.at_jet, SL2.at_jet]; rfl
    have hev_smul : ∀ (r : K) (a : G.lie), G.model.atVector (r • a) y =
        r * G.model.atVector a y := by
      intro r a
      refine Submodule.span_induction ?_ (by simp)
        (fun p q _ _ hp hq => by simp only [map_add]; rw [hp, hq]; ring)
        (fun c p _ hp => by simp only [map_smul, hp, smul_eq_mul]; ring) hy
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · rw [SL2.at_jet, SL2.at_jet]; rfl
      · rw [SL2.at_jet, SL2.at_jet]; rfl
      · rw [SL2.at_jet, SL2.at_jet]; rfl
    conv_lhs => rw [← bL.sum_repr x]
    have hsum_lin : ∀ (s : Finset (Fin 3)) (f : Fin 3 → G.lie),
        G.model.atVector (∑ k ∈ s, f k) y = ∑ k ∈ s, G.model.atVector (f k) y := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        have := hev_smul 0 0
        rw [zero_smul, zero_mul] at this
        exact this
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hev_lin, ih]
    rw [hsum_lin]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbL : bL k = eL k := by simp [bL]
    rw [hev_smul, hbL, map_smul, hmkL1_eval, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
  -- Payoff A: Every `y ∈ L1` lies in `d.W G.adjoint.rep 2`, hence `q h, q u, q v ∈ d.W X_R.rep 2`.
  have hL1_W2 : ∀ y ∈ L1, y ∈ d.W G.adjoint.rep 2 := by
    intro y hy g μ hμ
    obtain ⟨c, hc⟩ := hL1_eq_span_zQ (G.adjoint.act g y) (hL1_stable g y hy)
    rw [G.adjoint.act_rep, hc, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul]
    have hne : μ ≠ -wL k := by
      intro heq
      subst heq
      change (2 : ℤ) < d.height (-wL k) at hμ
      rw [SL2.height d] at hμ
      fin_cases k
      · change (2 : ℤ) < d.degree (-0) at hμ; rw [neg_zero, hd0] at hμ; omega
      · change (2 : ℤ) < d.degree (-α) at hμ; rw [hd2] at hμ; omega
      · change (2 : ℤ) < d.degree (-(-α)) at hμ; rw [neg_neg, hd1] at hμ; omega
    rw [(d.split G.adjoint.rep).proj_other hne (hzQ_wt k), smul_zero]
  have hq_W2 : G.polyD.restrict (SL2.h K) ∈ d.W X_R.rep 2 ∧
      G.polyD.restrict (SL2.u K) ∈ d.W X_R.rep 2 ∧
      G.polyD.restrict (SL2.v K) ∈ d.W X_R.rep 2 := by
    have hmap : ∀ {x : G.Q}, x ∈ d.W G.adjoint.rep 2 → G.polyD.restrict x ∈ d.W X_R.rep 2 :=
      fun hx => algHom_maps_W d G.adjoint X_R G.polyD.restrict
        (fun g y => (AlgebraAction.Equivariant.on_act (G.cone_equivariant red.smooth) g y).symm) 2 hx
    exact ⟨hmap (hL1_W2 _ (Submodule.subset_span (Set.mem_insert _ _))),
      hmap (hL1_W2 _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))),
      hmap (hL1_W2 _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))⟩
  -- Payoff B: Every element of `G.Cone` lies in `S_even` (sum of even-height weight vectors) and some `d.W`.
  let S_even : Submodule K G.Cone :=
    ⨆ (μ : F.P) (_ : Even (d.height μ)), d.weight X_R.rep μ
  have hS_even_one : (1 : G.Cone) ∈ S_even := by
    refine Submodule.mem_iSup_of_mem 0
      (Submodule.mem_iSup_of_mem ⟨0, by rw [SL2.height d, d.degree_zero]; rfl⟩ ?_)
    intro t ht
    obtain ⟨s, rfl⟩ := ht
    rw [X_R.act_rep, map_one,
      show d.weights.χ 0 (F.T.τ s) = (character 0 s : K) from F.T.χ_apply 0 s,
      character_zero, Units.val_one, one_smul]
  have hS_even_mul : ∀ {x y : G.Cone}, x ∈ S_even → y ∈ S_even → x * y ∈ S_even := by
    intro x y hx hy
    induction hx using Submodule.iSup_induction' with
    | mem μ a ha =>
      induction hy using Submodule.iSup_induction' with
      | mem ν b hb =>
        by_cases hμ_ev' : Even (d.height μ)
        · by_cases hν_ev' : Even (d.height ν)
          · have ha' : a ∈ d.weight X_R.rep μ := by simpa [hμ_ev'] using ha
            have hb' : b ∈ d.weight X_R.rep ν := by simpa [hν_ev'] using hb
            have hsum_ev : Even (d.height (μ + ν)) := by
              rw [SL2.height d, d.degree_add, ← SL2.height d, ← SL2.height d]
              exact hμ_ev'.add hν_ev'
            refine Submodule.mem_iSup_of_mem (μ + ν) (Submodule.mem_iSup_of_mem hsum_ev ?_)
            intro t ht
            obtain ⟨s, rfl⟩ := ht
            rw [X_R.act_rep, map_mul, ← X_R.act_rep, ← X_R.act_rep,
              (d.weights.mem_eig _).mp ha' _ ⟨s, rfl⟩, (d.weights.mem_eig _).mp hb' _ ⟨s, rfl⟩,
              smul_mul_smul_comm]
            have hχ : d.weights.χ μ (F.T.τ s) * d.weights.χ ν (F.T.τ s) =
                d.weights.χ (μ + ν) (F.T.τ s) := by
              rw [show d.weights.χ μ (F.T.τ s) = (character μ s : K) from F.T.χ_apply μ s,
                show d.weights.χ ν (F.T.τ s) = (character ν s : K) from F.T.χ_apply ν s,
                show d.weights.χ (μ + ν) (F.T.τ s) = (character (μ + ν) s : K) from
                  F.T.χ_apply (μ + ν) s, character_add, Units.val_mul]
            rw [hχ]
          · simp [hν_ev'] at hb
            rw [hb, mul_zero]; exact S_even.zero_mem
        · simp [hμ_ev'] at ha
          rw [ha, zero_mul]; exact S_even.zero_mem
      | zero => rw [mul_zero]; exact S_even.zero_mem
      | add b₁ b₂ _ _ hb₁ hb₂ => rw [mul_add]; exact S_even.add_mem hb₁ hb₂
    | zero => rw [zero_mul]; exact S_even.zero_mem
    | add a₁ a₂ _ _ ha₁ ha₂ => rw [add_mul]; exact S_even.add_mem ha₁ ha₂
  have hCone_even : ∀ x : G.Cone, x ∈ S_even ∧ ∃ n : ℕ, x ∈ d.W X_R.rep (2 * (n : ℤ)) := by
    intro x
    obtain ⟨q0, rfl⟩ := G.polyD.restrict_surjective x
    obtain ⟨P, rfl⟩ := (SL2.cotangent K).surjective q0
    induction P using MvPolynomial.induction_on with
    | C r =>
      have hC : G.polyD.restrict (SL2.cotangent K (MvPolynomial.C r)) = r • (1 : G.Cone) := by
        rw [MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes, AlgHom.commutes,
          Algebra.algebraMap_eq_smul_one]
      rw [hC]
      exact ⟨S_even.smul_mem r hS_even_one, 0, by
        simpa using (d.W X_R.rep 0).smul_mem r (d.W_one X_R)⟩
    | add P₁ P₂ h₁ h₂ =>
      rw [map_add, map_add]
      obtain ⟨he1, n1, hw1⟩ := h₁
      obtain ⟨he2, n2, hw2⟩ := h₂
      refine ⟨S_even.add_mem he1 he2, max n1 n2, (d.W X_R.rep _).add_mem
        (d.W_mono X_R.rep (by omega) hw1) (d.W_mono X_R.rep (by omega) hw2)⟩
    | mul_X P i ih =>
      rw [map_mul, map_mul]
      obtain ⟨heP, nP, hwP⟩ := ih
      have hXi_L1 : SL2.cotangent K (MvPolynomial.X i) ∈ L1 := by
        fin_cases i
        · change SL2.tangentMap K (MvPolynomial.X 0) ∈ L1
          rw [SL2.tangentMap_h]; exact Submodule.subset_span (Set.mem_insert _ _)
        · change SL2.tangentMap K (MvPolynomial.X 1) ∈ L1
          rw [SL2.tangentMap_u]
          exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · change SL2.tangentMap K (MvPolynomial.X 2) ∈ L1
          rw [SL2.tangentMap_v]
          exact Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hXi_even : G.polyD.restrict (SL2.cotangent K (MvPolynomial.X i)) ∈ S_even := by
        obtain ⟨c, hc⟩ := hL1_eq_span_zQ _ hXi_L1
        rw [hc, map_sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [map_smul]
        refine S_even.smul_mem _ (Submodule.mem_iSup_of_mem (-wL k) (Submodule.mem_iSup_of_mem ?_ ?_))
        · rw [SL2.height d]
          fin_cases k
          · change Even (d.degree (-0)); rw [neg_zero, hd0]; exact ⟨0, rfl⟩
          · change Even (d.degree (-α)); rw [hd2]; exact ⟨-1, by omega⟩
          · change Even (d.degree (-(-α))); rw [neg_neg, hd1]; exact ⟨1, by omega⟩
        · intro t ht
          rw [X_R.act_rep, AlgebraAction.Equivariant.on_act (G.cone_equivariant red.smooth),
            ← G.adjoint.act_rep, (d.weights.mem_eig _).mp (hzQ_wt k) t ht, map_smul]
      have hXi_W2 : G.polyD.restrict (SL2.cotangent K (MvPolynomial.X i)) ∈ d.W X_R.rep 2 :=
        algHom_maps_W d G.adjoint X_R G.polyD.restrict
          (fun g y => (AlgebraAction.Equivariant.on_act (G.cone_equivariant red.smooth) g y).symm) 2
          (hL1_W2 _ hXi_L1)
      refine ⟨hS_even_mul heP hXi_even, nP + 1, ?_⟩
      have hmul := d.W_mul X_R hwP hXi_W2
      rwa [show 2 * (nP : ℤ) + 2 = 2 * ((nP + 1 : ℕ) : ℤ) by push_cast; ring] at hmul
  have hW_parity : ∀ m : ℤ, d.W X_R.rep (2 * m + 1) = d.W X_R.rep (2 * m) := by
    intro m
    apply le_antisymm
    · intro x hx g μ hμ
      change 2 * m < d.height μ at hμ
      by_cases hev : Even (d.height μ)
      · obtain ⟨k, hk⟩ := hev
        exact hx g μ (by change 2 * m + 1 < d.height μ; omega)
      · have hy_ev : X_R.rep.onPoints g x ∈ S_even := (hCone_even _).1
        generalize X_R.rep.onPoints g x = y at hy_ev ⊢
        induction hy_ev using Submodule.iSup_induction' with
        | mem ν a ha =>
          by_cases hν_ev : Even (d.height ν)
          · have ha' : a ∈ d.weight X_R.rep ν := by simpa [hν_ev] using ha
            exact (d.split X_R.rep).proj_other (fun h => hev (h ▸ hν_ev)) ha'
          · simp [hν_ev] at ha
            rw [ha, map_zero]
        | zero => rw [map_zero]
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    · exact d.W_mono X_R.rep (by omega)
  exact ⟨hq_W2, fun x => (hCone_even x).2, hW_parity⟩

private theorem sl2_cone_stage_lower {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {F : (SL2.group K).Flag} (d : F.Data) (n : ℕ)
    (hq_W2 : (SL2.group K).polyD.restrict (SL2.h K) ∈ d.W ((SL2.group K).coneAction (SL2.reductive K).smooth).rep 2 ∧
             (SL2.group K).polyD.restrict (SL2.u K) ∈ d.W ((SL2.group K).coneAction (SL2.reductive K).smooth).rep 2 ∧
             (SL2.group K).polyD.restrict (SL2.v K) ∈ d.W ((SL2.group K).coneAction (SL2.reductive K).smooth).rep 2)
    (hfin_W : Module.Finite K (d.W ((SL2.group K).coneAction (SL2.reductive K).smooth).rep (2 * (n : ℤ)))) :
    (n + 1) ^ 2 ≤
      Module.finrank K (d.W ((SL2.group K).coneAction (SL2.reductive K).smooth).rep (2 * (n : ℤ))) := by
  let := hfin_W
  let G := SL2.group K
  let X_R := G.coneAction (SL2.reductive K).smooth
  let ψ : G.Cone →ₐ[K] MvPolynomial (Fin 2) K :=
    SL2.coneAt K ![MvPolynomial.X 0 * MvPolynomial.X 1,
      MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2 =
          MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 := mul_pow _ _ _
      rw [h1]
      exact CharTwo.add_self_eq_zero _)
  let qH : G.Cone := G.polyD.restrict (SL2.h K)
  let qU : G.Cone := G.polyD.restrict (SL2.u K)
  let qV : G.Cone := G.polyD.restrict (SL2.v K)
  have hpow_W : ∀ (x : G.Cone) (k : ℕ), x ∈ d.W X_R.rep 2 → x ^ k ∈ d.W X_R.rep (2 * (k : ℤ)) := by
    intro x k hx
    induction k with
    | zero => simpa using d.W_one X_R
    | succ k ih =>
      rw [pow_succ]
      have hm := d.W_mul X_R ih hx
      rwa [show 2 * (k : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hm
  let I : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1)).sigma (fun k => Finset.range (2 * k + 1)) |>.map
      ⟨fun p => (p.1, p.2), fun _ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)⟩
  have hI_card : I.card = (n + 1) ^ 2 := by
    rw [Finset.card_map, Finset.card_sigma]
    have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (2 * k + 1) = (m + 1) ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; ring
    simpa only [Finset.card_range] using hsum n
  let elt : ℕ × ℕ → G.Cone := fun p =>
    let k := p.1; let i := p.2; let j := 2 * k - i
    if Even i then qU ^ (i / 2) * qV ^ (j / 2)
    else qH * qU ^ (i / 2) * qV ^ (j / 2)
  have helt_mem : ∀ p ∈ I, elt p ∈ d.W X_R.rep (2 * (n : ℤ)) := by
    intro p hp
    rw [Finset.mem_map] at hp
    obtain ⟨⟨k, i⟩, hki, rfl⟩ := hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hki
    dsimp only [elt] at hki ⊢
    split_ifs with hev
    · have hmul := d.W_mul X_R (hpow_W qU (i / 2) hq_W2.2.1) (hpow_W qV ((2 * k - i) / 2) hq_W2.2.2)
      refine d.W_mono X_R.rep ?_ hmul
      omega
    · have hodd : i % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
      have hmul1 := d.W_mul X_R hq_W2.1 (hpow_W qU (i / 2) hq_W2.2.1)
      have hmul2 := d.W_mul X_R hmul1 (hpow_W qV ((2 * k - i) / 2) hq_W2.2.2)
      refine d.W_mono X_R.rep ?_ hmul2
      omega
  let degIdx : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun a b => Finsupp.single 0 a + Finsupp.single 1 b
  have hψ_elt : ∀ p ∈ I,
      ψ (elt p) = MvPolynomial.monomial (degIdx p.2 (2 * p.1 - p.2)) (1 : K) := by
    intro p hp
    rw [Finset.mem_map] at hp
    obtain ⟨⟨k, i⟩, hki, hp_eq⟩ := hp
    have hp_val : p = (k, i) := hp_eq.symm
    subst hp_val
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hki
    dsimp only at hki
    have hψH : ψ qH = MvPolynomial.X 0 * MvPolynomial.X 1 :=
      (SL2.coneAt_restrict K _ _ (SL2.h K)).trans (SL2.atMatrix_h K _)
    have hψU : ψ qU = MvPolynomial.X 0 ^ 2 :=
      (SL2.coneAt_restrict K _ _ (SL2.u K)).trans (SL2.atMatrix_u K _)
    have hψV : ψ qV = MvPolynomial.X 1 ^ 2 :=
      (SL2.coneAt_restrict K _ _ (SL2.v K)).trans (SL2.atMatrix_v K _)
    have hmon : ∀ a b : ℕ, (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ a *
        MvPolynomial.X 1 ^ b = MvPolynomial.monomial (degIdx a b) 1 := fun a b => by
      dsimp only [degIdx]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    dsimp only [elt]
    split_ifs with hev
    · obtain ⟨t, ht⟩ := hev
      rw [map_mul, map_pow, map_pow, hψU, hψV, ← pow_mul, ← pow_mul, hmon]
      have h1 : 2 * (i / 2) = i := by omega
      have h2 : 2 * ((2 * k - i) / 2) = 2 * k - i := by omega
      rw [h1, h2]
    · have hodd : i % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
      rw [map_mul, map_mul, map_pow, map_pow, hψH, hψU, hψV, ← pow_mul, ← pow_mul]
      have hre : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 *
          MvPolynomial.X 0 ^ (2 * (i / 2)) * MvPolynomial.X 1 ^ (2 * ((2 * k - i) / 2)) =
          MvPolynomial.X 0 ^ (1 + 2 * (i / 2)) *
          MvPolynomial.X 1 ^ (1 + 2 * ((2 * k - i) / 2)) := by
        rw [pow_add, pow_add, pow_one, pow_one]; ring
      rw [hre, hmon]
      have h1 : 1 + 2 * (i / 2) = i := by omega
      have h2 : 1 + 2 * ((2 * k - i) / 2) = 2 * k - i := by omega
      rw [h1, h2]
  let vec : I → d.W X_R.rep (2 * (n : ℤ)) := fun p => ⟨elt p.val, helt_mem p.val p.property⟩
  have hvec_indep : LinearIndependent K vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p0
    have hψ0 : (∑ p : I, c p • ψ (elt p.val)) = 0 := by
      have h1 := congrArg (fun z : d.W X_R.rep (2 * (n : ℤ)) => ψ z.val) hc
      have h0 : ψ (0 : d.W X_R.rep (2 * (n : ℤ))).val = 0 := map_zero ψ
      rw [Submodule.coe_sum, h0, map_sum] at h1
      refine (Finset.sum_congr rfl fun p _ => ?_).symm.trans h1
      exact map_smul ψ (c p) (elt p.val)
    have hcoeff := congrArg (fun f : MvPolynomial (Fin 2) K =>
      f.coeff (degIdx p0.val.2 (2 * p0.val.1 - p0.val.2))) hψ0
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    rw [Finset.sum_eq_single p0] at hcoeff
    · rw [hψ_elt p0.val p0.property, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        ite_eq_left rfl, smul_eq_mul, mul_one] at hcoeff
      exact hcoeff
    · intro p _ hpp0
      rw [hψ_elt p.val p.property, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_right]
      · simp
      · intro heq
        apply hpp0
        apply Subtype.ext
        have h0 := congrArg (fun d' : Fin 2 →₀ ℕ => d' 0) heq
        have h1 := congrArg (fun d' : Fin 2 →₀ ℕ => d' 1) heq
        simp [degIdx] at h0 h1
        have hp_le : p.val.2 ≤ 2 * p.val.1 := by
          have hm := p.property
          rw [Finset.mem_map] at hm
          obtain ⟨⟨k, i⟩, hki, hmk⟩ := hm
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hki
          dsimp only at hki hmk
          have h1' : k = p.val.1 := congrArg Prod.fst hmk
          have h2' : i = p.val.2 := congrArg Prod.snd hmk
          omega
        have hp0_le : p0.val.2 ≤ 2 * p0.val.1 := by
          have hm := p0.property
          rw [Finset.mem_map] at hm
          obtain ⟨⟨k, i⟩, hki, hmk⟩ := hm
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hki
          dsimp only at hki hmk
          have h1' : k = p0.val.1 := congrArg Prod.fst hmk
          have h2' : i = p0.val.2 := congrArg Prod.snd hmk
          omega
        exact Prod.ext (by omega) h0
    · intro hp0; exact absurd (Finset.mem_univ p0) hp0
  have hcard_le := hvec_indep.fintype_card_le_finrank
  rwa [Fintype.card_coe, hI_card] at hcard_le

private theorem sl2_cone_embed_ext {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {F : (SL2.group K).Flag} (d : F.Data) :
    let G := SL2.group K
    let X_R := G.coneAction (SL2.reductive K).smooth
    let X_E := G.extUntwist (SL2.reductive K).smooth
    ∃ φ : G.Cone →ₐ[K] Untwist K G.FirstExt,
      Function.Injective φ ∧
      (∀ (g : G.Point K) (x : G.Cone), φ (X_R.act g x) = X_E.act g (φ x)) ∧
      (∀ (m : ℤ) (x : G.Cone), x ∈ d.W X_R.rep m ↔ φ x ∈ d.W X_E.rep m) := by
  intro G X_R X_E
  have red : G.Reductive := SL2.reductive K
  let := red.domain
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨hn_rc, hX_rsq, o, _, _, _⟩ := (d.degrees red).both rc (rc.negative red)
  let e := o.lie.squareRoot red.smooth
  let φ : G.Cone →ₐ[K] Untwist K G.FirstExt := e.symm.toAlgHom.comp o.lie.upper
  have hφ_inj : Function.Injective φ := e.symm.injective.comp o.lie.upper_injective
  have hφ_act : ∀ (g : G.Point K) (x : G.Cone), φ (X_R.act g x) = X_E.act g (φ x) := by
    intro g x
    apply e.injective
    have hL : e (φ (X_R.act g x)) = o.lie.upper (X_R.act g x) := e.apply_symm_apply _
    have hR : e (X_E.act g (φ x)) =
        ((G.coneAction red.smooth).coverAction (coneEval rc.X hX_rsq) red.smooth).act g
          (o.lie.upper x) := by
      have h1 := coneOrNorm_squareRoot_act red o g (φ x)
      have h2 : e (φ x) = o.lie.upper x := e.apply_symm_apply _
      exact h1.trans (congrArg _ h2)
    rw [hL, hR]
    exact (AlgebraAction.Equivariant.on_act (o.lie.upper_equivariant red.smooth) g x).symm
  have hφ_W_iff : ∀ (m : ℤ) (x : G.Cone), x ∈ d.W X_R.rep m ↔ φ x ∈ d.W X_E.rep m := by
    intro m x
    refine ⟨algHom_maps_W d X_R X_E φ hφ_act m, fun hφx g μ hμ => ?_⟩
    have hφ_eig : ∀ (ν : F.P) (y : G.Cone), y ∈ d.weight X_R.rep ν → φ y ∈ d.weight X_E.rep ν := by
      intro ν y hy t ht
      rw [X_E.act_rep, ← hφ_act, ← X_R.act_rep, (d.weights.mem_eig _).mp hy t ht, map_smul]
    apply hφ_inj
    rw [map_zero]
    have hproj_comm : φ ((d.split X_R.rep).proj μ (X_R.rep.onPoints g x)) =
        (d.split X_E.rep).proj μ (X_E.rep.onPoints g (φ x)) := by
      rw [X_E.act_rep, ← hφ_act, ← X_R.act_rep]
      set y := X_R.rep.onPoints g x
      conv_rhs => rw [← (d.split X_R.rep).sum_proj y, map_sum, map_sum]
      rw [Finset.sum_eq_single μ]
      · exact ((d.split X_E.rep).proj_same (hφ_eig μ _ ((d.split X_R.rep).weight_proj μ y))).symm
      · intro ν _ hνμ
        exact (d.split X_E.rep).proj_other hνμ.symm (hφ_eig ν _ ((d.split X_R.rep).weight_proj ν y))
      · intro hμs
        change (d.split X_E.rep).proj μ (φ ((d.split X_R.rep).components y μ)) = 0
        rw [(d.split X_R.rep).zero_outside hμs, map_zero, map_zero]
    rw [hproj_comm]
    exact hφx g μ hμ
  exact ⟨φ, hφ_inj, hφ_act, hφ_W_iff⟩

private theorem sl2_cone_isDomain (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    IsDomain (SL2.group K).Cone := by
  let G := SL2.group K
  have red : G.Reductive := SL2.reductive K
  let := red.domain
  let X_R := G.coneAction red.smooth
  obtain ⟨⟨F0⟩, hdata0⟩ := root_data_existence K G red
  obtain ⟨d0⟩ := hdata0 F0
  obtain ⟨rc0⟩ := d0.cascadeParameters_exist red
  obtain ⟨_, hX0, o0, _, _, _⟩ := (d0.degrees red).both rc0 (rc0.negative red)
  exact Function.Injective.isDomain
    ((X_R.reducedRight (coneEval rc0.X hX0)).val.toRingHom.comp o0.lie.upper.toRingHom)
    (Subtype.val_injective.comp o0.lie.upper_injective)

private theorem goodFiltration_of_even_embed
    {K A R E : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R] [CommRing E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
    (X_R : G.AlgebraAction R) (X_E : G.AlgebraAction E)
    (idx : ℕ → d.Λ)
    (hidx_row : ∀ (q : ℕ) (j : d.Λ), d.height j.val = (q : ℤ) → j = idx q)
    (hnab_rk : ∀ q, Module.finrank K (d.nabla (idx q).val) = q + 1)
    (hex : d.Expansion) (fin : d.FiniteSections) (eH : d.HeightIso X_E)
    (φ : R →ₐ[K] E) (hφ_inj : Function.Injective φ)
    (hφ_act : ∀ (g : G.Point K) (x : R), φ (X_R.act g x) = X_E.act g (φ x))
    (hφ_W_iff : ∀ (m : ℤ) (x : R), x ∈ d.W X_R.rep m ↔ φ x ∈ d.W X_E.rep m)
    (hR_exh : ∀ x : R, ∃ n : ℕ, x ∈ d.W X_R.rep (2 * (n : ℤ)))
    (hW_parity : ∀ m : ℤ, d.W X_R.rep (2 * m + 1) = d.W X_R.rep (2 * m))
    (hlower : ∀ (n : ℕ), Module.Finite K (d.W X_R.rep (2 * (n : ℤ))) →
      (n + 1) ^ 2 ≤ Module.finrank K (d.W X_R.rep (2 * (n : ℤ)))) :
    Nonempty (d.GoodFiltration X_R) := by
  have hW_neg1 : d.W X_R.rep (-1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hφx : φ x ∈ d.W X_E.rep (-1) := (hφ_W_iff (-1) x).mp hx
    rw [eH.W_negative (by omega : (-1 : ℤ) < 0), Submodule.mem_bot] at hφx
    exact hφ_inj (hφx.trans (map_zero φ).symm)
  let stage : ℕ → Submodule K R := fun n => d.W X_R.rep (2 * (n : ℤ) - 1)
  have hstage_succ : ∀ n : ℕ, stage (n + 1) = d.W X_R.rep (2 * (n : ℤ)) := fun n => by
    dsimp only [stage]
    rw [show 2 * ((n + 1 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) + 1 by push_cast; ring, hW_parity]
  have hstage_succ_mp : ∀ (n : ℕ) {x : R}, x ∈ stage (n + 1) → x ∈ d.W X_R.rep (2 * (n : ℤ)) :=
    fun n _ hx => hstage_succ n ▸ hx
  have hstage_fin : ∀ n : ℕ, Module.Finite K (stage n) := fun n => by
    obtain ⟨hfin_E, _⟩ := eH.height_size hex fin (2 * (n : ℤ) - 1)
    let := hfin_E
    let incl : stage n →ₗ[K] d.W X_E.rep (2 * (n : ℤ) - 1) :=
      { toFun := fun x => ⟨φ x.val, (hφ_W_iff _ x.val).mp x.property⟩
        map_add' := fun x y => Subtype.ext (map_add φ x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul φ c x.val) }
    exact Module.Finite.of_injective incl
      (fun x y hxy => Subtype.ext (hφ_inj (congrArg Subtype.val hxy)))
  let inclW (n : ℕ) : stage (n + 1) →ₗ[K] d.W X_E.rep (2 * (n : ℤ)) :=
    { toFun := fun x => ⟨φ x.val, (hφ_W_iff _ _).mp (hstage_succ_mp n x.property)⟩
      map_add' := fun x y => Subtype.ext (map_add φ x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul φ c x.val) }
  let mkP (n : ℕ) : stage (n + 1) →ₗ[K] d.nabla (idx (2 * n)).val :=
    (d.cartanFamily.component (idx (2 * n))).comp
      (eH.equiv.toLinearMap.comp
        (((d.heightFiltration X_E).term (2 * (n : ℤ))).comp (inclW n)))
  have hmkP_ker : ∀ (n : ℕ) (x : stage (n + 1)), mkP n x = 0 ↔ x.val ∈ stage n := by
    intro n x
    set lead := (d.heightFiltration X_E).term (2 * (n : ℤ)) (inclW n x)
    have hpiece : eH.equiv lead ∈ d.cartanPiece d.height (2 * (n : ℤ)) :=
      (eH.height (2 * (n : ℤ)) lead).mpr ⟨inclW n x, rfl⟩
    constructor
    · intro h0
      have hz0 : eH.equiv lead = 0 := by
        apply d.cartan_ext
        intro j
        by_cases hj : j = idx (2 * n)
        · subst hj; exact congrArg Subtype.val h0
        · have hne : d.height j.val ≠ 2 * (n : ℤ) := fun heq =>
            hj (hidx_row (2 * n) j (by push_cast; exact heq))
          exact hpiece j hne
      have hlead0 : lead = 0 := eH.equiv.injective (hz0.trans (map_zero eH.equiv).symm)
      have hφ_prev : φ x.val ∈ d.W X_E.rep (2 * (n : ℤ) - 1) :=
        ((d.heightFiltration X_E).term_zero_iff (inclW n x)).mp hlead0
      exact (hφ_W_iff (2 * (n : ℤ) - 1) x.val).mpr hφ_prev
    · intro hxprev
      have hφ_prev : φ x.val ∈ d.W X_E.rep (2 * (n : ℤ) - 1) :=
        (hφ_W_iff (2 * (n : ℤ) - 1) x.val).mp hxprev
      have hlead0 : lead = 0 :=
        ((d.heightFiltration X_E).term_zero_iff (inclW n x)).mpr hφ_prev
      change d.cartanFamily.component (idx (2 * n)) (eH.equiv lead) = 0
      rw [hlead0, map_zero, map_zero]
  have hmkP_eq : ∀ (n : ℕ) (g : G.Point K) (x : stage (n + 1)),
      mkP n ⟨X_R.act g x.val, d.W_act X_R x.property g⟩ =
        inducedAct d.weights (idx (2 * n)).val g (mkP n x) := by
    intro n g x
    apply Subtype.ext; funext y
    have hx2 : x.val ∈ d.W X_R.rep (2 * (n : ℤ)) := hstage_succ_mp n x.property
    have hact_lead : (d.heightFiltration X_E).term (2 * (n : ℤ))
          (inclW n ⟨X_R.act g x.val, d.W_act X_R x.property g⟩) =
        d.leading X_E (2 * (n : ℤ)) (X_E.act g (φ x.val))
          (d.W_act X_E ((hφ_W_iff _ _).mp hx2) g) :=
      congrArg ((d.heightFiltration X_E).term (2 * (n : ℤ))) (Subtype.ext (hφ_act g x.val))
    have h_rhs : (inducedAct d.weights (idx (2 * n)).val g (mkP n x)).val y =
        (eH.equiv (d.leading X_E (2 * (n : ℤ)) (φ x.val) ((hφ_W_iff _ _).mp hx2))).val.coeff
          (idx (2 * n)) (g⁻¹ * y) := rfl
    change (eH.equiv ((d.heightFiltration X_E).term (2 * (n : ℤ))
      (inclW n ⟨X_R.act g x.val, d.W_act X_R x.property g⟩))).val.coeff
      (idx (2 * n)) y = _
    rw [hact_lead, h_rhs]
    exact eH.action (2 * (n : ℤ)) (φ x.val) ((hφ_W_iff _ _).mp hx2) g (idx (2 * n)) y
  have hker_rk : ∀ n : ℕ, Module.finrank K (LinearMap.ker (mkP n)) = Module.finrank K (stage n) := by
    intro n
    have hker_eq : LinearMap.ker (mkP n) = (stage n).comap (stage (n + 1)).subtype := by
      ext x; exact hmkP_ker n x
    rw [hker_eq]
    let mono_n : stage n ≤ stage (n + 1) := d.W_mono X_R.rep (by push_cast; omega)
    let e_k : stage n ≃ₗ[K] (stage n).comap (stage (n + 1)).subtype :=
      { toFun := fun x => ⟨⟨x.val, mono_n x.property⟩, x.property⟩
        invFun := fun x => ⟨x.val.val, x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e_k.finrank_eq.symm
  have hupper : ∀ n : ℕ, Module.finrank K (stage n) ≤ n ^ 2 := by
    intro n
    induction n with
    | zero =>
      have hs0 : stage 0 = ⊥ := by simpa [stage] using hW_neg1
      rw [hs0, finrank_bot]; simp
    | succ n ih =>
      let := hstage_fin (n + 1)
      let := hstage_fin n
      let : Module.Finite K (d.nabla (idx (2 * n)).val) := fin (idx (2 * n))
      have hrr := LinearMap.finrank_range_add_finrank_ker (mkP n)
      rw [hker_rk n] at hrr
      have hrng_le : Module.finrank K (LinearMap.range (mkP n)) ≤ 2 * n + 1 := by
        have := Submodule.finrank_le (LinearMap.range (mkP n))
        rwa [hnab_rk (2 * n)] at this
      calc Module.finrank K (stage (n + 1))
          ≤ n ^ 2 + (2 * n + 1) := by omega
        _ = (n + 1) ^ 2 := by ring
  have hstage_rk : ∀ n : ℕ, Module.finrank K (stage n) = n ^ 2 := fun n => by
    cases n with
    | zero =>
      have hs0 : stage 0 = ⊥ := by simpa [stage] using hW_neg1
      rw [hs0, finrank_bot]; simp
    | succ m =>
      have hlow : (m + 1) ^ 2 ≤ Module.finrank K (stage (m + 1)) := by
        rw [hstage_succ m]
        exact hlower m (hstage_succ m ▸ hstage_fin (m + 1))
      exact le_antisymm (hupper (m + 1)) hlow
  refine ⟨{
    stage := stage
    zero := by simpa [stage] using hW_neg1
    mono := fun {m n} hmn => d.W_mono X_R.rep (by omega)
    exhaustive := fun x => by
      obtain ⟨n, hxn⟩ := hR_exh x
      exact ⟨n + 1, hstage_succ n ▸ hxn⟩
    stable := fun n g x hx => d.W_act X_R hx g
    factor := fun n => Or.inr ⟨(idx (2 * n)).val,
      ((d.mem_Λ _).mp (idx (2 * n)).property).2, mkP n, ?_, hmkP_ker n, hmkP_eq n⟩ }⟩
  let := hstage_fin (n + 1)
  let := hstage_fin n
  let : Module.Finite K (d.nabla (idx (2 * n)).val) := fin (idx (2 * n))
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hrr := LinearMap.finrank_range_add_finrank_ker (mkP n)
  rw [hker_rk n, hstage_rk n, hstage_rk (n + 1)] at hrr
  rw [hnab_rk (2 * n)]
  have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  omega

private theorem sl2_goodFiltration_at_flag {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (F : (SL2.group K).Flag) (d : F.Data) :
    Nonempty (d.GoodFiltration ((SL2.group K).coneAction (SL2.reductive K).smooth)) := by
  have red : (SL2.group K).Reductive := SL2.reductive K
  let := red.domain
  obtain ⟨hrank, _⟩ := root_structure K (SL2.group K) red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨_, hs, _⟩ := rc.extend red
  have hex : d.Expansion := hs.lattice hrank.central
  have fin : d.FiniteSections := (d.both red).2.character.finite_sections
  obtain ⟨φ, hφ_inj, hφ_act, hφ_W_iff⟩ := sl2_cone_embed_ext d
  obtain ⟨hq_W2, hCone_exh, hW_parity⟩ := sl2_cone_even_weights_and_W2 d
  obtain ⟨eH, _⟩ := (d.weights_and_degrees red).ext.height
  exact goodFiltration_of_even_embed d
    ((SL2.group K).coneAction red.smooth) ((SL2.group K).extUntwist red.smooth)
    (SL2.index d)
    (fun q j hj => by rw [SL2.height d] at hj; exact (SL2.row d q j).mp hj)
    (fun q => sl2_nabla_finrank d q)
    hex fin eH φ hφ_inj hφ_act hφ_W_iff hCone_exh hW_parity
    (fun n hfin => sl2_cone_stage_lower d n hq_W2 hfin)

/-- **UNCONDITIONAL Condition (5) for `SL₂`** over every algebraically closed field `K` of
characteristic `2`: `(SL2.group K).Cone` itself admits a genuine `d.GoodFiltration` for every
flag `(F, d)`, with successive quotients `∇(2 n • ω)` (`n = 0, 1, 2, …`). -/
theorem sl2_coneOrNormHasGoodFiltration (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    ConeOrNormHasGoodFiltration (SL2.reductive K) := by
  let := sl2_cone_isDomain K
  exact ⟨(SL2.group K).Cone, inferInstance, inferInstance, inferInstance,
    (SL2.group K).coneAction (SL2.reductive K).smooth, AlgHom.id K (SL2.group K).Cone,
    Function.injective_id, fun _ _ => rfl,
    fun r => ⟨r, 1, one_ne_zero, by simp⟩,
    fun _ => isIntegral_algebraMap,
    fun F d => sl2_goodFiltration_at_flag F d⟩

/-- **UNCONDITIONAL satisfaction of ALL 7 conditions of `thm:exponential` for `SL₂`** over every
algebraically closed characteristic-2 field `K`. -/
theorem sl2_all_six_conditions_hold (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    HasDominantEquivariantRationalMapSymm (SL2.reductive K) ∧
    ExpIsVarietyIso (SL2.reductive K) ∧
    ExpActsTriviallyOnKerAd (SL2.reductive K) ∧
    CascadeCorootsMod2Indep (SL2.reductive K) ∧
    ConeOrNormHasGoodFiltration (SL2.reductive K) ∧
    AbstractVarietyIso K (SL2.group K) ∧
    StableAbstractVarietyIso K (SL2.group K) := by
  have h2 : ExpIsVarietyIso (SL2.reductive K) := sl2_expIsVarietyIso K
  have h1 : HasDominantEquivariantRationalMapSymm (SL2.reductive K) :=
    expIsVarietyIso_implies_dominantRationalSymm (SL2.reductive K) h2
  have h3 : ExpActsTriviallyOnKerAd (SL2.reductive K) :=
    expIsVarietyIso_implies_actsTrivially (SL2.reductive K) h2
  have h4 : CascadeCorootsMod2Indep (SL2.reductive K) :=
    expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep (SL2.reductive K) h3
  have h5 : ConeOrNormHasGoodFiltration (SL2.reductive K) := sl2_coneOrNormHasGoodFiltration K
  have h6 : AbstractVarietyIso K (SL2.group K) :=
    expIsVarietyIso_implies_abstractVarietyIso (SL2.reductive K) h2
  have h7 : StableAbstractVarietyIso K (SL2.group K) :=
    abstractVarietyIso_implies_stable (SL2.group K) h6
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end RankOneExamples

end
end CharTwo.ExtensionA204.IntegrationDischarge

#print axioms CharTwo.ExtensionA204.IntegrationDischarge.no_root_add_cascade_eq_neg_cascade
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascade_coroot_kernel_vector
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.awayLiftAlgHom_algebraMap
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.awayLiftAlgHom_comp
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.expIsVarietyIso_implies_dominantRationalSymm
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.borel_orbit_open_of_detects
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.dominantRationalSymm_implies_cascadeCorootsMod2Indep
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.coneOrNormGoodFilt_implies_cascadeCorootsMod2Indep
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.pair_dualW0
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.dualW0_cascade_coroot
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascadeCorootsMod2Indep_iff_antiFixedCocharEqCascadeSpan
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascadeCorootsMod2Indep_implies_noExtraLongNegatedRoot
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascadeCorootsMod2Indep_excludes_adjacent_long_fixed
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascadeCorootsMod2Indep_excludes_G2_long_A2
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.expIsVarietyIso_implies_abstractVarietyIso
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.thm_exponential_unconditional_core
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.thm_exponential_six_way
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.pgl2_not_cascadeCorootsMod2Indep
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.pgl2_all_conditions_fail
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.sl2_expIsVarietyIso
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.sl2_coneOrNormHasGoodFiltration
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.sl2_all_six_conditions_hold
