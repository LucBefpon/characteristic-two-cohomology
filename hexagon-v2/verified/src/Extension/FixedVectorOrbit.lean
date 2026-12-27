import Extension.FixedVector
import CharTwo.SymbolRootFrame
import CharTwo.SymbolCascadeOrdinary

/-!
# `J_n ≤ J_{S_*}`, `Ad(u) S_* = X + X_4`, `G.rsq S_* = 0`, and `z`-conjugation (`prop:fixed-vector`)

Building on `Extension.FixedVector` (canonical `n`-compatible frame `NCompatFrame`, divided powers,
`R_*`, `S_*`, and `Root.q`-invariance), this module completes the proof of Proposition
`prop:fixed-vector` (`baseline/cohomology.tex` L1208–1241) without classification or Chevalley
basis axioms:
1. Invariance of `S_*` under `q_γ(t) q_{w₀ γ}(t)` for all `w₀`-exchanged roots `γ ∈ d.roots \ R⁺`.
2. `J_n ≤ J_{S_*}` via `SubgroupDirections.translate` on `S_H * S_B`.
3. `localAd (p.upperProduct 1) S_* = X + X_4` (`eq:fixed-curve`) and `G.rsq S_* = 0`.
4. Explicit `z`-conjugation carrying `(p.n, S_*) ↦ (y_*, X)` with `y_* = correctedArc.specialize 1`,
   yielding `y_* ∈ G · n` and `J_{y_*} ≤ J_X`.
-/

namespace CharTwo.Extension.FixedVectorOrbit
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.RootWeights
open CharTwo.Extension.Rigidity CharTwo.Extension.FixedVector Polynomial
open scoped Pointwise

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ### Part 1: `w₀`-exchanged root pairs and `J_n ≤ J_{S_*}` -/

section ExchangedPairs

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {p : d.RootGroups} (fr : NCompatFrame p)

/-- Canonical `n`-reflection element `(fr.root |α| _).n` for any signed root `α ∈ R`. -/
def rootN (α : F.P) (hα : α ∈ negatedRoots d) : G.Point K := by
  classical
  exact if hpos : α ∈ posNegatedRoots d then (fr.root α hpos).n
  else
    have hneg : -α ∈ posNegatedRoots d := by
      obtain ⟨hαs, hαw⟩ := (mem_negatedRoots d).mp hα
      have hnp : -α ∈ d.roots := ((d.mem_signedRoots α).mp hαs).resolve_left fun hp =>
        hpos (mem_posNegatedRoots.mpr ⟨hp, hαw⟩)
      exact mem_posNegatedRoots.mpr ⟨hnp, by rw [map_neg, hαw, neg_neg]⟩
    (fr.root (-α) hneg).n

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem rootN_sq {α : F.P} (hα : α ∈ negatedRoots d) :
    rootN fr α hα * rootN fr α hα = 1 := by
  classical
  unfold rootN
  split_ifs with hpos <;> exact Root.n_sq _

omit [Algebra.FiniteType K A] in
theorem rootN_comm_n (hstr : p.Strong) {α : F.P} (hα : α ∈ negatedRoots d) :
    Commute (rootN fr α hα) p.n := by
  classical
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  unfold rootN
  split_ifs with hpos
  · have h := (fr.compat α hpos).n_comm hn2 (mem_posNegatedRoots.mp hpos).1
    change (fr.root α hpos).n * p.n = p.n * (fr.root α hpos).n
    calc (fr.root α hpos).n * p.n = (p.n * (fr.root α hpos).n * p.n) * p.n := by rw [h]
      _ = p.n * (fr.root α hpos).n * (p.n * p.n) := by simp only [mul_assoc]
      _ = p.n * (fr.root α hpos).n := by rw [hn2, mul_one]
  · set hneg : -α ∈ posNegatedRoots d := by
      obtain ⟨hαs, hαw⟩ := (mem_negatedRoots d).mp hα
      have hnp : -α ∈ d.roots := ((d.mem_signedRoots α).mp hαs).resolve_left fun hp =>
        hpos (mem_posNegatedRoots.mpr ⟨hp, hαw⟩)
      exact mem_posNegatedRoots.mpr ⟨hnp, by rw [map_neg, hαw, neg_neg]⟩
    have h := (fr.compat (-α) hneg).n_comm hn2 (mem_posNegatedRoots.mp hneg).1
    change (fr.root (-α) hneg).n * p.n = p.n * (fr.root (-α) hneg).n
    calc (fr.root (-α) hneg).n * p.n = (p.n * (fr.root (-α) hneg).n * p.n) * p.n := by rw [h]
      _ = p.n * (fr.root (-α) hneg).n * (p.n * p.n) := by simp only [mul_assoc]
      _ = p.n * (fr.root (-α) hneg).n := by rw [hn2, mul_one]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem rootN_implements (_hs : d.RootSupport) {α : F.P} (hα : α ∈ negatedRoots d) :
    F.Implements (rootN fr α hα) (if α ∈ d.roots then d.rootReflection α else d.rootReflection (-α)) := by
  classical
  unfold rootN
  obtain ⟨hαs, hαw⟩ := (mem_negatedRoots d).mp hα
  by_cases hpos : α ∈ posNegatedRoots d
  · have hαr : α ∈ d.roots := (mem_posNegatedRoots.mp hpos).1
    rw [dite_eq_left hpos, ite_eq_left hαr]
    exact (fr.root α hpos).implements
  · have hnot : α ∉ d.roots := fun hp => hpos (mem_posNegatedRoots.mpr ⟨hp, hαw⟩)
    rw [dite_eq_right hpos, ite_eq_right hnot]
    exact (fr.root (-α) _).implements

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem rootN_adjoint_weight (hs : d.RootSupport) {α δ : F.P}
    (hα : α ∈ negatedRoots d) {v : G.lie} (hv : F.T.Weight δ v) :
    F.T.Weight (signedReflection d α δ) (localAd (rootN fr α hα) v) := by
  classical
  obtain ⟨hαs, hαw⟩ := (mem_negatedRoots d).mp hα
  have himp := rootN_implements fr hs hα
  have hadj := himp.adjoint hv
  rcases (d.mem_signedRoots α).mp hαs with hαr | hαn
  · rw [ite_eq_left hαr] at hadj
    rwa [signedReflection_eq_pos hαr]
  · have hnot : α ∉ d.roots := fun h => hs.signed.asymmetric h hαn
    rw [ite_eq_right hnot] at hadj
    rwa [signedReflection_eq_neg hs hαn]

theorem rootN_comm_of_orth_signed (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α β : F.P} (hα : α ∈ negatedRoots d) (hβ : β ∈ negatedRoots d)
    (horth : d.metric α β = 0) :
    Commute (rootN fr α hα) (rootN fr β hβ) := by
  classical
  have hzero : ∀ {a b : F.P}, a ∈ d.roots → d.metric a b = 0 → Lattice.pair b (d.coroot a) = 0 := by
    intro a b ha hm
    have h1 := d.metric_pair ha b
    rw [d.metric_symm b a, hm, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (d.metric_pos ((d.positive a).mp ha).1).ne'
  unfold rootN
  by_cases ha : α ∈ posNegatedRoots d
  · rw [dite_eq_left ha]
    by_cases hb : β ∈ posNegatedRoots d
    · rw [dite_eq_left hb]
      exact fr.rootN_comm_of_orth hs hnod hrank ha hb (hzero (mem_posNegatedRoots.mp ha).1 horth)
    · rw [dite_eq_right hb]
      exact fr.rootN_comm_of_orth hs hnod hrank ha _
        (hzero (mem_posNegatedRoots.mp ha).1 (by rw [metric_neg_right, horth, neg_zero]))
  · rw [dite_eq_right ha]
    have hna : -α ∈ posNegatedRoots d := by
      obtain ⟨hαs, hαw⟩ := (mem_negatedRoots d).mp hα
      have hnp : -α ∈ d.roots := ((d.mem_signedRoots α).mp hαs).resolve_left fun hp =>
        ha (mem_posNegatedRoots.mpr ⟨hp, hαw⟩)
      exact mem_posNegatedRoots.mpr ⟨hnp, by rw [map_neg, hαw, neg_neg]⟩
    by_cases hb : β ∈ posNegatedRoots d
    · rw [dite_eq_left hb]
      exact fr.rootN_comm_of_orth hs hnod hrank hna hb
        (hzero (mem_posNegatedRoots.mp hna).1 (by rw [d.metric_neg, horth, neg_zero]))
    · rw [dite_eq_right hb]
      exact fr.rootN_comm_of_orth hs hnod hrank hna _
        (hzero (mem_posNegatedRoots.mp hna).1 (by rw [d.metric_neg, metric_neg_right, horth, neg_zero, neg_zero]))

/-- Universal `m = 1` bracket formula against ANY weight vector `v` of weight `δ ∈ Φ`
(not necessarily in `R`!): if `⟨δ, α^∨⟩ = -1` and `δ - α ∉ Φ`, then
`[v, E_* α] = localAd (rootN fr α) v`! -/
theorem ad_E_m1_any (hs : p.RootSpaces) (hnod : d.NoDouble)
    {α δ : F.P} (hα : α ∈ negatedRoots d) (hδ : δ ∈ d.signedRoots)
    (hbot : δ - α ∉ d.signedRoots) (hpair : Lattice.pair δ (signedCoroot d α) = -1)
    {v : G.lie} (hv : F.T.Weight δ v) :
    G.model.ad v (fr.E α) = localAd (rootN fr α hα) v := by
  classical
  obtain ⟨hαs, hαw⟩ := (mem_negatedRoots d).mp hα
  have hne : δ ≠ α := fun h => by rw [h, signedCoroot_pair_self d hαs] at hpair; omega
  have hneg : δ ≠ -α := fun h => by rw [h, neg_pair, signedCoroot_pair_self d hαs] at hpair; omega
  have hst := alpha_string_structure p hs hnod hαs hδ hne hneg hbot
  have hδ_ne : δ ≠ δ + α := fun h => d.signedRoot_ne ⟨α, hαs⟩ (by
    have := congrArg (· - δ) h; simpa using this.symm)
  rcases (d.mem_signedRoots α).mp hαs with hαp | hαn
  · have hαpos : α ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hαp, hαw⟩
    set r := fr.root α hαpos
    have hrn : rootN fr α hα = r.n := by unfold rootN; rw [dite_eq_left hαpos]
    have hEα : fr.E α = r.plus.vector := fr.E_pos hαpos
    have hminus_fix : ∀ t : K, localAd (r.minus.u t) v = v := fun t => by
      apply r.minus.fixed_of_terms
      intro n hn
      have hwt := r.minus.term_weight hv n
      rw [smul_neg, ← sub_eq_add_neg] at hwt
      by_contra hne0
      exact (hst.2.2.2 n hn).1 ((d.mem_signedRoots _).mpr (hs.support _ (hst.2.2.2 n hn).2 _ hne0 hwt))
    have hplus_hi : ∀ n : ℕ, 1 < n → r.plus.term v n = 0 := by
      intro n hn
      have hwt := r.plus.term_weight hv n
      by_contra hne0
      have h := hst.2.2.1 n (by omega)
      exact h.1 ((d.mem_signedRoots _).mpr (hs.support _ h.2 _ hne0 hwt))
    have hexp : localAd (r.plus.u 1) v = v + G.model.ad v r.plus.vector := by
      rw [parameter_expansion_exact r.plus v 1 hplus_hi 1, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, one_smul, pow_one, one_smul, r.plus.term_zero,
        r.plus.term_one]
    have hn_fix : localAd r.n (localAd (r.plus.u 1) v) = localAd (r.plus.u 1) v := by
      have hp2 : r.plus.u 1 * r.plus.u 1 = 1 := by
        rw [← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]
      rw [← localAd_mul, r.representative, mul_assoc, hp2, mul_one, localAd_mul, hminus_fix 1]
    have hproj := congrArg (d.weightProj (δ + α)) hn_fix
    rw [hexp, map_add, map_add, map_add] at hproj
    have href_δ : d.rootReflection α δ = δ + α := by
      rw [d.reflection_apply, ← signedCoroot_eq_pos hαp, hpair, neg_one_smul, sub_neg_eq_add]
    have href_δα : d.rootReflection α (δ + α) = δ := by
      rw [← href_δ, reflection_involutive hαp]
    have hwt1 : F.T.Weight (δ + α) (localAd r.n v) := by
      have := r.implements.adjoint hv; rwa [href_δ] at this
    have hwt2 : F.T.Weight δ (localAd r.n (G.model.ad v r.plus.vector)) := by
      have := r.implements.adjoint (ad_weight hv r.plus.vector_weight); rwa [href_δα] at this
    rw [d.weightProj_same hwt1, d.weightProj_other hδ_ne.symm hwt2, add_zero,
      d.weightProj_other hδ_ne.symm hv, zero_add,
      d.weightProj_same (ad_weight hv r.plus.vector_weight)] at hproj
    rw [hEα, hrn]
    exact hproj.symm
  · have hαneg : -α ∈ posNegatedRoots d :=
      mem_posNegatedRoots.mpr ⟨hαn, by rw [map_neg, hαw, neg_neg]⟩
    have hnot_pos : α ∉ posNegatedRoots d := fun hp =>
      hs.support.signed.asymmetric (mem_posNegatedRoots.mp hp).1 hαn
    set r := fr.root (-α) hαneg
    have hrn : rootN fr α hα = r.n := by unfold rootN; rw [dite_eq_right hnot_pos]
    have hEα : fr.E α = r.minus.vector := fr.E_neg hs.support hαneg
    have hplus_fix : ∀ t : K, localAd (r.plus.u t) v = v := fun t => by
      apply r.plus.fixed_of_terms
      intro n hn
      have hwt := r.plus.term_weight hv n
      rw [smul_neg, ← sub_eq_add_neg] at hwt
      by_contra hne0
      exact (hst.2.2.2 n hn).1 ((d.mem_signedRoots _).mpr (hs.support _ (hst.2.2.2 n hn).2 _ hne0 hwt))
    have hminus_hi : ∀ n : ℕ, 1 < n → r.minus.term v n = 0 := by
      intro n hn
      have hwt : F.T.Weight (δ + (n : ℤ) • α) (r.minus.term v n) := by
        have h := r.minus.term_weight hv n
        have hnn : -(-α) = α := neg_neg α
        rwa [show δ + (n : ℤ) • (-(-α)) = δ + (n : ℤ) • α by rw [hnn]] at h
      by_contra hne0
      have h := hst.2.2.1 n (by omega)
      exact h.1 ((d.mem_signedRoots _).mpr (hs.support _ h.2 _ hne0 hwt))
    have hexp : localAd (r.minus.u 1) v = v + G.model.ad v r.minus.vector := by
      rw [parameter_expansion_exact r.minus v 1 hminus_hi 1, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, one_smul, pow_one, one_smul, r.minus.term_zero,
        r.minus.term_one]
    have hrn_symm : r.n = r.minus.u 1 * r.plus.u 1 * r.minus.u 1 := by
      rw [← Root.q_one r, Root.q_symm r hαn 1]
    have hn_fix : localAd r.n (localAd (r.minus.u 1) v) = localAd (r.minus.u 1) v := by
      have hm2 : r.minus.u 1 * r.minus.u 1 = 1 := by
        rw [← r.minus.add, CharTwo.add_self_eq_zero, r.minus.zero]
      rw [← localAd_mul, hrn_symm, mul_assoc, hm2, mul_one, localAd_mul, hplus_fix 1]
    have hproj := congrArg (d.weightProj (δ + α)) hn_fix
    rw [hexp, map_add, map_add, map_add] at hproj
    have href_δ : d.rootReflection (-α) δ = δ + α := by
      rw [← signedReflection_eq_neg hs.support hαn, signedReflection, hpair, neg_one_smul,
        sub_neg_eq_add]
    have href_δα : d.rootReflection (-α) (δ + α) = δ := by
      rw [← href_δ, reflection_involutive hαn]
    have hwt1 : F.T.Weight (δ + α) (localAd r.n v) := by
      have := r.implements.adjoint hv; rwa [href_δ] at this
    have hwt_m : F.T.Weight α r.minus.vector := by simpa only [neg_neg] using r.minus.vector_weight
    have hwt2 : F.T.Weight δ (localAd r.n (G.model.ad v r.minus.vector)) := by
      have := r.implements.adjoint (ad_weight hv hwt_m); rwa [href_δα] at this
    rw [d.weightProj_same hwt1, d.weightProj_other hδ_ne.symm hwt2, add_zero,
      d.weightProj_other hδ_ne.symm hv, zero_add,
      d.weightProj_same (ad_weight hv hwt_m)] at hproj
    rw [hEα, hrn]
    exact hproj.symm

/-- `d.w₀` sends every positive root to a negative root, hence fixes no root in `Φ`. -/
theorem w0_opposes (hs : p.RootSpaces) (hrank : d.RootRank) : d.Opposes :=
  (hrank.frame p.root (fun _ ha => hs.plus_nonzero ha)).opposes

theorem w0_no_fixed_root (hs : p.RootSpaces) (hrank : d.RootRank)
    {δ : F.P} (hδ : δ ∈ d.signedRoots) : d.w₀ δ ≠ δ := by
  have hopp := w0_opposes hs hrank
  intro hfix
  rcases (d.mem_signedRoots δ).mp hδ with hpos | hneg
  · have h1 := hopp δ hpos
    rw [hfix] at h1
    exact hs.support.signed.asymmetric hpos h1
  · have h1 := hopp (-δ) hneg
    rw [map_neg, hfix, neg_neg] at h1
    exact hs.support.signed.asymmetric h1 hneg

/-- Arithmetic of a `w₀`-exchanged root pair `(γ, γ' := d.w₀ γ)` (`γ ∈ d.roots \ R⁺`). -/
theorem exchanged_pair_props (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    {γ : F.P} (hγ : γ ∈ d.roots) (hnotR : d.w₀ γ ≠ -γ) :
    let γ' := d.w₀ γ
    let b := Lattice.pair γ (signedCoroot d γ')
    (-γ' ∈ d.roots) ∧ (γ' ∈ d.signedRoots) ∧ (γ ≠ γ') ∧ (γ ≠ -γ') ∧
    (γ + γ' ∉ d.signedRoots) ∧ (γ + γ' ≠ 0) ∧
    (b = 0 ∨ b = 1) ∧
    (∀ i j : ℕ, 0 < i → 0 < j →
      (i : ℤ) • γ + (j : ℤ) • γ' ∉ d.signedRoots ∧ (i : ℤ) • γ + (j : ℤ) • γ' ≠ 0) ∧
    (γ - γ' = ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) • β) ∧
    (∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) = 2 - b) := by
  intro γ' b
  have hγs : γ ∈ d.signedRoots := (d.mem_signedRoots γ).mpr (Or.inl hγ)
  have hopp := w0_opposes hs hrank
  have hnegγ' : -γ' ∈ d.roots := hopp γ hγ
  have hγ's : γ' ∈ d.signedRoots := (d.mem_signedRoots γ').mpr (Or.inr hnegγ')
  have hne : γ ≠ γ' := fun h => w0_no_fixed_root hs hrank hγs h.symm
  have hneg : γ ≠ -γ' := fun h => hnotR (by
    have h1 := congrArg Neg.neg h
    rw [neg_neg] at h1
    exact h1.symm)
  have hsum_ne0 : γ + γ' ≠ 0 := fun h => hneg (eq_neg_of_add_eq_zero_left h)
  have hsum_fix : d.w₀ (γ + γ') = γ + γ' := by
    rw [map_add, show d.w₀ γ' = γ from hw γ, add_comm]
  have hsum_not : γ + γ' ∉ d.signedRoots := fun hmem =>
    w0_no_fixed_root hs hrank hmem hsum_fix
  have hmet_eq : d.metric γ' γ' = d.metric γ γ := w0_metric_invariant p himp γ γ
  have hpair_symm : Lattice.pair γ' (signedCoroot d γ) = b := by
    have h1 := signedCoroot_metric_pair d hγ's γ
    have h2 := signedCoroot_metric_pair d hγs γ'
    rw [hmet_eq] at h1
    rw [d.metric_symm γ' γ] at h2
    have hγpos : 0 < d.metric γ γ := d.metric_pos ((d.positive γ).mp hγ).1
    nlinarith
  have hbd := pair_prod_le_three hs.support hnod hγ's hγs hne hneg
  rw [hpair_symm] at hbd
  have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : b * b ≤ 3 := hbd.2
    have : -1 ≤ b := by nlinarith
    have : b ≤ 1 := by nlinarith
    omega
  have hb01 : b = 0 ∨ b = 1 := by
    rcases hb_cases with hbneg | hb0 | hb1
    · exfalso
      exact hsum_not (add_mem_signedRoots_of_pair_neg p hs hnod hγ's hγs hne hneg (by omega))
    · exact Or.inl hb0
    · exact Or.inr hb1
  have hno_comb : ∀ i j : ℕ, 0 < i → 0 < j →
      (i : ℤ) • γ + (j : ℤ) • γ' ∉ d.signedRoots ∧ (i : ℤ) • γ + (j : ℤ) • γ' ≠ 0 := by
    intro i j hi hj
    have hγpos : 0 < d.metric γ γ := d.metric_pos ((d.positive γ).mp hγ).1
    have hmet_γγ' : 2 * d.metric γ γ' = b * d.metric γ γ := by
      have h1 := signedCoroot_metric_pair d hγ's γ; rw [hmet_eq] at h1; exact h1.symm
    have hne0 : (i : ℤ) • γ + (j : ℤ) • γ' ≠ 0 := by
      intro h0
      have hm0 : d.metric ((i : ℤ) • γ + (j : ℤ) • γ') ((i : ℤ) • γ + (j : ℤ) • γ') = 0 := by
        rw [h0, metric_zero_left]
      rw [metric_add_left, metric_add_right, metric_add_right, d.metric_smul, metric_smul_right,
        d.metric_smul, metric_smul_right, d.metric_smul, metric_smul_right, d.metric_smul,
        metric_smul_right, hmet_eq, d.metric_symm γ' γ] at hm0
      have hcoeff_pos : 0 < (i : ℤ) * i + (j : ℤ) * j + b * i * j := by
        have hi1 : (1 : ℤ) ≤ i := by omega
        have hj1 : (1 : ℤ) ≤ j := by omega
        rcases hb01 with hb0 | hb1
        · rw [hb0]; nlinarith
        · rw [hb1]; nlinarith
      have hpos_sum : 0 < ((i : ℤ) * i + (j : ℤ) * j + b * i * j) * d.metric γ γ :=
        mul_pos hcoeff_pos hγpos
      have hm_calc : ((i : ℤ) * i + (j : ℤ) * j + b * i * j) * d.metric γ γ = 0 := by
        have : (i : ℤ) * ((j : ℤ) * (2 * d.metric γ γ')) = (i : ℤ) * ((j : ℤ) * (b * d.metric γ γ)) := by
          rw [hmet_γγ']
        linarith
      omega
    refine ⟨?_, hne0⟩
    intro hmem
    by_cases hij : i = 1 ∧ j = 1
    · rw [hij.1, hij.2, Nat.cast_one, one_smul, one_smul] at hmem
      exact hsum_not hmem
    · have hne_γ : (i : ℤ) • γ + (j : ℤ) • γ' ≠ γ := fun h => by
        have hm := congrArg (fun x => Lattice.pair x (signedCoroot d γ')) h
        rw [add_pair, smul_pair, smul_pair, signedCoroot_pair_self d hγ's] at hm
        have h1 : (i : ℤ) * b + (j : ℤ) * 2 = b := hm
        have hm2 := congrArg (fun x => Lattice.pair x (signedCoroot d γ)) h
        rw [add_pair, smul_pair, smul_pair, signedCoroot_pair_self d hγs, hpair_symm] at hm2
        have h2 : (i : ℤ) * 2 + (j : ℤ) * b = 2 := hm2
        rcases hb01 with hb0 | hb1
        · rw [hb0] at h1 h2; omega
        · rw [hb1] at h1 h2; omega
      have hne_nγ : (i : ℤ) • γ + (j : ℤ) • γ' ≠ -γ := fun h => by
        have hm := congrArg (fun x => Lattice.pair x (signedCoroot d γ')) h
        rw [add_pair, smul_pair, smul_pair, signedCoroot_pair_self d hγ's, neg_pair] at hm
        have h1 : (i : ℤ) * b + (j : ℤ) * 2 = -b := hm
        rcases hb01 with hb0 | hb1
        · rw [hb0] at h1; omega
        · rw [hb1] at h1; omega
      have hne_γ' : (i : ℤ) • γ + (j : ℤ) • γ' ≠ γ' := fun h => by
        have hm := congrArg (fun x => Lattice.pair x (signedCoroot d γ)) h
        rw [add_pair, smul_pair, smul_pair, signedCoroot_pair_self d hγs, hpair_symm] at hm
        have h1 : (i : ℤ) * 2 + (j : ℤ) * b = b := hm
        have hm2 := congrArg (fun x => Lattice.pair x (signedCoroot d γ')) h
        rw [add_pair, smul_pair, smul_pair, signedCoroot_pair_self d hγ's] at hm2
        have h2 : (i : ℤ) * b + (j : ℤ) * 2 = 2 := hm2
        rcases hb01 with hb0 | hb1
        · rw [hb0] at h1 h2; omega
        · rw [hb1] at h1 h2; omega
      have hne_nγ' : (i : ℤ) • γ + (j : ℤ) • γ' ≠ -γ' := fun h => by
        have hm := congrArg (fun x => Lattice.pair x (signedCoroot d γ)) h
        rw [add_pair, smul_pair, smul_pair, signedCoroot_pair_self d hγs, neg_pair, hpair_symm] at hm
        have h1 : (i : ℤ) * 2 + (j : ℤ) * b = -b := hm
        rcases hb01 with hb0 | hb1
        · rw [hb0] at h1; omega
        · rw [hb1] at h1; omega
      have ha1 := pair_abs_le_three hs.support hnod hγs hmem hne_γ hne_nγ
      have ha2 := pair_abs_le_three hs.support hnod hγ's hmem hne_γ' hne_nγ'
      rw [add_pair, smul_pair, smul_pair, signedCoroot_pair_self d hγs, hpair_symm] at ha1
      rw [add_pair, smul_pair, smul_pair, signedCoroot_pair_self d hγ's] at ha2
      have hle1 : (i : ℤ) * 2 + (j : ℤ) * b ≤ 3 := (abs_le.mp ha1).2
      have hle2 : (i : ℤ) * b + (j : ℤ) * 2 ≤ 3 := (abs_le.mp ha2).2
      rcases hb01 with hb0 | hb1
      · rw [hb0] at hle1 hle2; omega
      · rw [hb1] at hle1 hle2; omega
  -- `γ - γ' = ∑_{β ∈ K} ⟨γ, β^∨⟩ • β`
  have hdiffΓ : γ - γ' ∈ d.Γ := by
    rw [d.mem_Γ, map_sub, show d.w₀ γ' = γ from hw γ, neg_sub]
  have hpair_γ'_β : ∀ β ∈ d.cascade, Lattice.pair γ' (d.coroot β) = -Lattice.pair γ (d.coroot β) := by
    intro β hβK
    have hβr := d.recursion.subset hβK
    have hβw : d.w₀ β = -β := (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hβK)).2
    have h1 := signedCoroot_w0_pair p hs himp ((d.mem_signedRoots β).mpr (Or.inl hβr)) γ
    rw [hβw, signedCoroot_neg hs.support ((d.mem_signedRoots β).mpr (Or.inl hβr)),
      signedCoroot_eq_pos hβr, pair_neg_right] at h1
    exact eq_neg_of_add_eq_zero_left (by change Lattice.pair (d.w₀ γ) (d.coroot β) + _ = 0; omega)
  have hdiff_eq : γ - γ' = ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) • β := by
    have htw := hex.twice hdiffΓ
    have hrhs : ∑ β ∈ d.cascade, Lattice.pair (γ - γ') (d.coroot β) • β =
        (2 : ℤ) • ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) • β := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun β hβK => ?_
      rw [sub_pair, hpair_γ'_β β hβK, sub_neg_eq_add, smul_smul, two_mul]
    rw [hrhs, ← two_smul ℤ (γ - γ')] at htw
    funext k
    have hk := congrFun htw k
    change 2 * (γ - γ') k = 2 * (∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) • β) k at hk
    omega
  have hnorm : ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) = 2 - b := by
    have hp := congrArg (fun x => Lattice.pair x (d.coroot γ)) hdiff_eq
    rw [sub_pair, (d.reflection γ hγ).1, sum_pair] at hp
    have hsymm' : Lattice.pair γ' (d.coroot γ) = b := by
      rw [← signedCoroot_eq_pos hγ]; exact hpair_symm
    rw [hsymm'] at hp
    have hsum : ∑ β ∈ d.cascade, Lattice.pair (Lattice.pair γ (d.coroot β) • β) (d.coroot γ) =
        ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) :=
      Finset.sum_congr rfl fun β _ => smul_pair _ _ _
    rw [hsum] at hp
    exact hp.symm
  exact ⟨hnegγ', hγ's, hne, hneg, hsum_not, hsum_ne0, hb01, hno_comb, hdiff_eq, hnorm⟩

/-- For any `w₀`-exchanged root `γ ∈ d.roots \ R⁺`, letting `q_γ := (p.root γ hγ).plus` and
`q_{γ'} := Parameter.conjBy q_γ p.n ...`, `q_γ.u s` and `q_{γ'}.u t` commute,
`q_γ.u t * q_{γ'}.u t` centralizes `p.n`, AND fixes `S_*` for ALL `t : K`! -/
theorem localAd_exchanged_SStar (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    {γ : F.P} (hγ : γ ∈ d.roots) (hnotR : d.w₀ γ ≠ -γ) :
    have hstr : p.Strong := hs.support.strong p
    have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
    let qγ := (p.root γ hγ).plus
    let qγ' := Parameter.conjBy qγ p.n d.w₀.toLinearMap himp hn2 rfl
    (∀ s t : K, Commute (qγ.u s) (qγ'.u t)) ∧
    (∀ t : K, p.n * (qγ.u t * qγ'.u t) * p.n = qγ.u t * qγ'.u t) ∧
    (∀ t : K, localAd (qγ.u t * qγ'.u t) (SStar fr) = SStar fr) := by
  classical
  have hstr : p.Strong := hs.support.strong p
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  let qγ := (p.root γ hγ).plus
  let qγ' := Parameter.conjBy qγ p.n d.w₀.toLinearMap himp hn2 rfl
  set γ' := d.w₀ γ
  set b := Lattice.pair γ (signedCoroot d γ')
  have hexp := exchanged_pair_props hs hnod hrank hex hw himp hγ hnotR
  obtain ⟨hnegγ', hγ's, hne, hneg, hsum_not, hsum_ne0, hb01, hno_comb, hdiff_eq, hnorm⟩ := hexp
  have hγs : γ ∈ d.signedRoots := (d.mem_signedRoots γ).mpr (Or.inl hγ)
  have hSpos : 0 < d.metric γ γ := d.metric_pos ((d.positive γ).mp hγ).1
  have hmet_γ' : d.metric γ' γ' = d.metric γ γ := w0_metric_invariant p himp γ γ
  have hmet_γγ' : 2 * d.metric γ γ' = b * d.metric γ γ := by
    have h1 := signedCoroot_metric_pair d hγ's γ; rw [hmet_γ'] at h1; exact h1.symm
  -- 1. Commutation and `p.n`-invariance of `qγ.u t * qγ'.u t`
  have hcomm : ∀ s t : K, Commute (qγ.u s) (qγ'.u t) := by
    apply Parameter.commutes
    intro i j hi hj v hv
    by_contra hne0
    have h := hno_comb i j hi hj
    exact h.1 ((d.mem_signedRoots _).mpr (hs.support _ h.2 _ hne0 hv))
  have hn_comm : ∀ t : K, p.n * (qγ.u t * qγ'.u t) * p.n = qγ.u t * qγ'.u t := by
    intro t
    have h1 : p.n * qγ.u t * p.n = qγ'.u t := rfl
    have h2 : p.n * qγ'.u t * p.n = qγ.u t := by
      change p.n * (p.n * qγ.u t * p.n) * p.n = qγ.u t
      calc p.n * (p.n * qγ.u t * p.n) * p.n
          = (p.n * p.n) * qγ.u t * (p.n * p.n) := by simp only [mul_assoc]
        _ = qγ.u t := by rw [hn2, one_mul, mul_one]
    calc p.n * (qγ.u t * qγ'.u t) * p.n
        = (p.n * qγ.u t * p.n) * (p.n * qγ'.u t * p.n) := by
          simp only [mul_assoc]
          rw [← mul_assoc p.n p.n, hn2, one_mul]
      _ = qγ'.u t * qγ.u t := by rw [h1, h2]
      _ = qγ.u t * qγ'.u t := (hcomm t t).symm.eq
  refine ⟨hcomm, hn_comm, ?_⟩
  -- Basic action of `qγ` and `qγ'` on `dEta` and `fr.E α`
  have hEγ'_eq : localAd p.n qγ.vector = qγ'.vector :=
    localAd_parameter_vector_inv hn2 (fun _ => rfl)
  have hEγ_eq : localAd p.n qγ'.vector = qγ.vector := by
    rw [← hEγ'_eq, ← localAd_mul, hn2, localAd_one]
  have hdeg_γ' : d.degree γ' = -d.degree γ := by
    rw [d.degree_sum, d.degree_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β hβK => ?_
    have hβr := d.recursion.subset hβK
    have hβw : d.w₀ β = -β := (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hβK)).2
    have h1 := signedCoroot_w0_pair p hs himp ((d.mem_signedRoots β).mpr (Or.inl hβr)) γ
    rw [hβw, signedCoroot_neg hs.support ((d.mem_signedRoots β).mpr (Or.inl hβr)),
      signedCoroot_eq_pos hβr, pair_neg_right] at h1
    change Lattice.pair (d.w₀ γ) (d.coroot β) = -Lattice.pair γ (d.coroot β)
    omega
  have hdEta_act : ∀ t : K, localAd (qγ.u t * qγ'.u t) (dEta p) =
      dEta p + (d.degree γ : K) • t • (qγ.vector + qγ'.vector) := by
    intro t
    have hqγ_dEta : localAd (qγ.u t) (dEta p) = dEta p + (d.degree γ : K) • t • qγ.vector := by
      have hhi : ∀ n : ℕ, 1 < n → qγ.term (dEta p) n = 0 := fun n hn => by
        have hwt := qγ.term_weight (dEta_weight_zero p) n
        rw [zero_add] at hwt
        exact hs.support.multiple hnod hγ n (by omega) _ hwt
      rw [parameter_expansion_exact qγ (dEta p) 1 hhi t, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, one_smul, pow_one, qγ.term_zero, qγ.term_one,
        F.T.tangent_ad (dEta_mem_torus p) qγ.vector_weight, dEta_dChar, smul_comm]
    have hqγ'_dEta : localAd (qγ'.u t) (dEta p) = dEta p + (d.degree γ : K) • t • qγ'.vector := by
      have hhi : ∀ n : ℕ, 1 < n → qγ'.term (dEta p) n = 0 := fun n hn => by
        have hwt := qγ'.term_weight (dEta_weight_zero p) n
        rw [zero_add] at hwt
        exact signed_multiple_zero hs.support hnod hγ's n (by omega) hwt
      have hqγ'_wt : F.T.Weight γ' qγ'.vector := qγ'.vector_weight
      rw [parameter_expansion_exact qγ' (dEta p) 1 hhi t, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, one_smul, pow_one, qγ'.term_zero, qγ'.term_one,
        F.T.tangent_ad (dEta_mem_torus p) hqγ'_wt, dEta_dChar, hdeg_γ', Int.cast_neg]
      have hnegK : -(d.degree γ : K) = (d.degree γ : K) :=
        (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)).symm
      rw [hnegK, smul_comm]
    have hqγ_fix_qγ' : localAd (qγ.u t) qγ'.vector = qγ'.vector := by
      apply qγ.fixed_of_terms
      intro n hn
      have hwt := qγ.term_weight qγ'.vector_weight n
      rw [add_comm] at hwt
      by_contra hne0
      have h := hno_comb n 1 hn zero_lt_one
      rw [Nat.cast_one, one_smul] at h
      exact h.1 ((d.mem_signedRoots _).mpr (hs.support _ h.2 _ hne0 hwt))
    rw [localAd_mul, hqγ'_dEta, map_add, map_smul, map_smul, hqγ_dEta, hqγ_fix_qγ',
      smul_add, smul_add, add_assoc]
  -- Useful relation for EVERY `α ∈ R`: `⟨α, γ'^∨⟩ = -⟨α, γ^∨⟩`
  have hpair_α_γ' : ∀ {α : F.P}, α ∈ negatedRoots d →
      Lattice.pair α (signedCoroot d γ') = -Lattice.pair α (d.coroot γ) := by
    intro α hα
    have h1 := signedCoroot_w0_pair p hs himp hγs α
    rw [((mem_negatedRoots d).mp hα).2, neg_pair, signedCoroot_eq_pos hγ] at h1
    change Lattice.pair α (signedCoroot d (d.w₀ γ)) = -Lattice.pair α (d.coroot γ)
    omega
  have hα_ne_γ : ∀ {α : F.P}, α ∈ negatedRoots d → α ≠ γ ∧ α ≠ -γ ∧ α ≠ γ' ∧ α ≠ -γ' := by
    intro α hα
    have hαw := ((mem_negatedRoots d).mp hα).2
    refine ⟨fun h => hnotR (by subst h; exact hαw),
      fun h => hnotR (by
        have h1 : γ = -α := by rw [← neg_neg γ, ← h]
        have h2 : d.w₀ γ = -(-α) := by rw [h1, map_neg, hαw]
        rwa [← h1] at h2),
      fun h => hnotR (by
        have h1 := congrArg d.w₀ h
        rw [hαw, show d.w₀ γ' = γ from hw γ, h] at h1
        have h2 := congrArg Neg.neg h1
        rw [neg_neg] at h2
        exact h2),
      fun h => hnotR (by
        have h1 := congrArg d.w₀ h
        rw [hαw, map_neg, show d.w₀ γ' = γ from hw γ, h, neg_neg] at h1
        exact h1)⟩
  -- Helper: if `α ∈ R` satisfies `⟨α, γ^∨⟩ = 0` and `α + γ ∉ Φ`, then BOTH `qγ.u t` and `qγ'.u t` fix `fr.E α`!
  have hfix_of_orth_and_not_add : ∀ {α : F.P} (hα : α ∈ negatedRoots d),
      Lattice.pair α (d.coroot γ) = 0 → α + γ ∉ d.signedRoots →
      ∀ t : K, localAd (qγ.u t * qγ'.u t) (fr.E α) = fr.E α := by
    intro α hα hpair0 hnot_add t
    have hαs := ((mem_negatedRoots d).mp hα).1
    have hne_all := hα_ne_γ hα
    have hnot_add' : α + γ' ∉ d.signedRoots := by
      intro hmem
      have hwmem := neg_mem_signedRoots (w0_mem_signedRoots p hs himp hmem)
      rw [map_add, ((mem_negatedRoots d).mp hα).2, show d.w₀ γ' = γ from hw γ,
        neg_add, neg_neg] at hwmem
      have hmem2 := neg_mem_signedRoots hwmem
      have hsub_eq : -(α + -γ) = -α + γ := by abel
      -- Wait: `-(α + -γ) = -α + γ`, actually we wanted `α + γ`! Look: `w₀(α + γ') = -α + γ`
      -- and `s_γ`? No! `⟨α, γ^∨⟩ = 0` means `s_γ(α) = α`, so `s_γ(-α + γ) = -α - γ = -(α + γ)`!!
      have hsr := rootReflection_mem_signedRoots p hs hγ (w0_mem_signedRoots p hs himp hmem)
      rw [map_add, ((mem_negatedRoots d).mp hα).2, show d.w₀ γ' = γ from hw γ,
        d.reflection_apply, add_pair, neg_pair, hpair0, neg_zero, (d.reflection γ hγ).1,
        zero_add, two_smul] at hsr
      have heq : -α + γ - (γ + γ) = -(α + γ) := by abel
      rw [heq] at hsr
      exact hnot_add (by simpa only [neg_neg] using neg_mem_signedRoots hsr)
    have hq1 : localAd (qγ.u t) (fr.E α) = fr.E α := by
      apply qγ.fixed_of_terms
      intro n hn
      have hwt := qγ.term_weight (fr.E_weight hα) n
      by_contra hne0
      have hwt_ne0 : α + (n : ℤ) • γ ≠ 0 := by
        intro h0
        have hp := congrArg (fun x => Lattice.pair x (d.coroot γ)) h0
        rw [add_pair, smul_pair, hpair0, (d.reflection γ hγ).1, zero_pair] at hp
        omega
      have hmem : α + (n : ℤ) • γ ∈ d.signedRoots :=
        (d.mem_signedRoots _).mpr (hs.support _ hwt_ne0 _ hne0 hwt)
      by_cases hn1 : n = 1
      · subst hn1; exact hnot_add (by simpa using hmem)
      · have hne1 : α + (n : ℤ) • γ ≠ γ := fun h => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot γ)) h
          rw [add_pair, smul_pair, hpair0, (d.reflection γ hγ).1] at hp; omega
        have hne2 : α + (n : ℤ) • γ ≠ -γ := fun h => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot γ)) h
          rw [add_pair, smul_pair, hpair0, neg_pair, (d.reflection γ hγ).1] at hp; omega
        have habs := pair_abs_le_three hs.support hnod hγs hmem hne1 hne2
        rw [signedCoroot_eq_pos hγ, add_pair, smul_pair, hpair0, (d.reflection γ hγ).1] at habs
        have := (abs_le.mp habs).2; omega
    have hq2 : localAd (qγ'.u t) (fr.E α) = fr.E α := by
      apply qγ'.fixed_of_terms
      intro n hn
      have hwt := qγ'.term_weight (fr.E_weight hα) n
      have hp0' : Lattice.pair α (signedCoroot d γ') = 0 := by rw [hpair_α_γ' hα, hpair0, neg_zero]
      by_contra hne0
      have hwt_ne0 : α + (n : ℤ) • γ' ≠ 0 := by
        intro h0
        have hp := congrArg (fun x => Lattice.pair x (signedCoroot d γ')) h0
        rw [add_pair, smul_pair, hp0', signedCoroot_pair_self d hγ's, zero_pair] at hp
        omega
      have hmem : α + (n : ℤ) • γ' ∈ d.signedRoots :=
        (d.mem_signedRoots _).mpr (hs.support _ hwt_ne0 _ hne0 hwt)
      by_cases hn1 : n = 1
      · subst hn1; exact hnot_add' (by simpa using hmem)
      · have hne1 : α + (n : ℤ) • γ' ≠ γ' := fun h => by
          have hp := congrArg (fun x => Lattice.pair x (signedCoroot d γ')) h
          rw [add_pair, smul_pair, hp0', signedCoroot_pair_self d hγ's] at hp; omega
        have hne2 : α + (n : ℤ) • γ' ≠ -γ' := fun h => by
          have hp := congrArg (fun x => Lattice.pair x (signedCoroot d γ')) h
          rw [add_pair, smul_pair, hp0', neg_pair, signedCoroot_pair_self d hγ's] at hp; omega
        have habs := pair_abs_le_three hs.support hnod hγ's hmem hne1 hne2
        rw [add_pair, smul_pair, hp0', signedCoroot_pair_self d hγ's] at habs
        have := (abs_le.mp habs).2; omega
    rw [localAd_mul, hq2, hq1]
  -- Helper: if `α ∈ R` has `⟨α, γ^∨⟩ = -1`, `α - γ ∉ Φ`, `α + γ' ∉ Φ`, then
  -- `localAd (qγ.u t * qγ'.u t) (fr.E α) = fr.E α + t • localAd (rootN fr α hα) qγ.vector`!
  have hact_neg1 : ∀ {α : F.P} (hα : α ∈ negatedRoots d),
      Lattice.pair α (d.coroot γ) = -1 → Lattice.pair γ (signedCoroot d α) = -1 →
      α - γ ∉ d.signedRoots → α + γ' ∉ d.signedRoots →
      ∀ t : K, localAd (qγ.u t * qγ'.u t) (fr.E α) =
        fr.E α + t • localAd (rootN fr α hα) qγ.vector := by
    intro α hα hαγ hγα hsub hadd' t
    have hαs := ((mem_negatedRoots d).mp hα).1
    have hne_all := hα_ne_γ hα
    have hqγ'_fix : localAd (qγ'.u t) (fr.E α) = fr.E α := by
      apply qγ'.fixed_of_terms
      intro n hn
      have hwt := qγ'.term_weight (fr.E_weight hα) n
      have hp1' : Lattice.pair α (signedCoroot d γ') = 1 := by rw [hpair_α_γ' hα, hαγ]; decide
      by_contra hne0
      have hwt_ne0 : α + (n : ℤ) • γ' ≠ 0 := by
        intro h0
        have hp := congrArg (fun x => Lattice.pair x (signedCoroot d γ')) h0
        rw [add_pair, smul_pair, hp1', signedCoroot_pair_self d hγ's, zero_pair] at hp; omega
      have hmem : α + (n : ℤ) • γ' ∈ d.signedRoots :=
        (d.mem_signedRoots _).mpr (hs.support _ hwt_ne0 _ hne0 hwt)
      by_cases hn1 : n = 1
      · subst hn1; exact hadd' (by simpa using hmem)
      · have hne1 : α + (n : ℤ) • γ' ≠ γ' := fun h => by
          have hp := congrArg (fun x => Lattice.pair x (signedCoroot d γ')) h
          rw [add_pair, smul_pair, hp1', signedCoroot_pair_self d hγ's] at hp; omega
        have hne2 : α + (n : ℤ) • γ' ≠ -γ' := fun h => by
          have hp := congrArg (fun x => Lattice.pair x (signedCoroot d γ')) h
          rw [add_pair, smul_pair, hp1', neg_pair, signedCoroot_pair_self d hγ's] at hp; omega
        have habs := pair_abs_le_three hs.support hnod hγ's hmem hne1 hne2
        rw [add_pair, smul_pair, hp1', signedCoroot_pair_self d hγ's] at habs
        have := (abs_le.mp habs).2; omega
    have hst := alpha_string_structure p hs hnod hγs hαs hne_all.1 hne_all.2.1 hsub
    rw [signedCoroot_eq_pos hγ, hαγ] at hst
    have hhi : ∀ n : ℕ, 1 < n → qγ.term (fr.E α) n = 0 := fun n hn => by
      have hwt := qγ.term_weight (fr.E_weight hα) n
      by_contra hne0
      have h := hst.2.2.1 n (by omega)
      exact h.1 ((d.mem_signedRoots _).mpr (hs.support _ h.2 _ hne0 hwt))
    have hbot_swap : γ - α ∉ d.signedRoots := fun h => by
      have h' := neg_mem_signedRoots h; rw [neg_sub] at h'; exact hsub h'
    rw [localAd_mul, hqγ'_fix, parameter_expansion_exact qγ (fr.E α) 1 hhi t,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one,
      qγ.term_zero, qγ.term_one, ad_comm,
      ad_E_m1_any fr hs hnod hα hγs hbot_swap hγα qγ.vector_weight]
  -- Symmetric helper for `⟨α, γ^∨⟩ = +1` (apply `localAd p.n` to `hact_neg1` on `-α`!)
  have hact_pos1 : ∀ {α : F.P} (hα : α ∈ negatedRoots d),
      Lattice.pair α (d.coroot γ) = 1 → Lattice.pair γ (signedCoroot d α) = 1 →
      α + γ ∉ d.signedRoots → α - γ' ∉ d.signedRoots →
      ∀ t : K, localAd (qγ.u t * qγ'.u t) (fr.E α) =
        fr.E α + t • localAd (rootN fr α hα) qγ'.vector := by
    intro α hα hαγ hγα hadd hsub' t
    have hnα := neg_mem_negatedRoots hα
    have h1 := hact_neg1 hnα
      (by rw [neg_pair, hαγ])
      (by rw [signedCoroot_neg hs.support ((mem_negatedRoots d).mp hα).1, pair_neg_right, hγα])
      (fun h => hadd (by have h' := neg_mem_signedRoots h; rwa [sub_eq_add_neg, neg_add, neg_neg, neg_neg] at h'))
      (fun h => hsub' (by have h' := neg_mem_signedRoots h; rwa [neg_add, neg_neg, ← sub_eq_add_neg] at h'))
      t
    have hact := congrArg (localAd p.n) h1
    have hconj_g : p.n * (qγ.u t * qγ'.u t) = (qγ.u t * qγ'.u t) * p.n := by
      calc p.n * (qγ.u t * qγ'.u t) = (p.n * (qγ.u t * qγ'.u t) * p.n) * p.n := by
            rw [mul_assoc, hn2, mul_one]
        _ = (qγ.u t * qγ'.u t) * p.n := by rw [hn_comm t]
    have hrootN_neg : rootN fr (-α) hnα = rootN fr α hα := by
      classical
      unfold rootN
      obtain ⟨hαs, hαw⟩ := (mem_negatedRoots d).mp hα
      rcases (d.mem_signedRoots α).mp hαs with hαp | hαn
      · have hpos : α ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hαp, hαw⟩
        have hnot : -α ∉ posNegatedRoots d := fun h =>
          hs.support.signed.asymmetric hαp (mem_posNegatedRoots.mp h).1
        rw [dite_eq_right hnot, dite_eq_left hpos]
        exact (fr.root_congr (neg_neg α) _ hpos).2.2.1
      · have hneg : -α ∈ posNegatedRoots d :=
          mem_posNegatedRoots.mpr ⟨hαn, by rw [map_neg, hαw, neg_neg]⟩
        have hnot : α ∉ posNegatedRoots d := fun h =>
          hs.support.signed.asymmetric (mem_posNegatedRoots.mp h).1 hαn
        rw [dite_eq_left hneg, dite_eq_right hnot]
    rw [← localAd_mul, hconj_g, localAd_mul, map_add, map_smul,
      fr.localAd_n_E hstr hs.support hnα, neg_neg,
      ← localAd_mul, hrootN_neg, (rootN_comm_n fr hstr hα).symm.eq,
      localAd_mul (rootN fr α hα) p.n, hEγ'_eq] at hact
    exact hact
  -- Helper: nonnegativity of each cascade term `⟨γ, β^∨⟩ * ⟨β, γ^∨⟩`
  have hterm_nn : ∀ β ∈ d.cascade, 0 ≤ Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) := by
    intro β hβK
    have hβr := d.recursion.subset hβK
    have hβpos : 0 < d.metric β β := d.metric_pos ((d.positive β).mp hβr).1
    have h1 := d.metric_pair hβr γ
    have h2 := d.metric_pair hγ β
    rw [d.metric_symm β γ] at h2
    have hprod : (Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ)) *
        (d.metric β β * d.metric γ γ) = 4 * (d.metric γ β) ^ 2 := by
      calc (Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ)) *
            (d.metric β β * d.metric γ γ)
          = (Lattice.pair γ (d.coroot β) * d.metric β β) *
            (Lattice.pair β (d.coroot γ) * d.metric γ γ) := by ring
        _ = (2 * d.metric γ β) * (2 * d.metric γ β) := by rw [h1, h2]
        _ = 4 * (d.metric γ β) ^ 2 := by ring
    have hpos_p : 0 < d.metric β β * d.metric γ γ := mul_pos hβpos hSpos
    nlinarith only [hprod, hpos_p, sq_nonneg (d.metric γ β)]
  -- NOW SPLIT ON `b = 1` vs `b = 0`!
  rcases hb01 with hb0 | hb1
  · -- ========================================================================
    -- CASE `b = 0`: `∑_{β ∈ K} n_β * m_β = 2`
    -- ========================================================================
    rw [hb0, sub_zero] at hnorm
    -- First rule out a single `β ∈ K` with `n_β * m_β = 2`!
    have hno_term2 : ∀ β ∈ d.cascade,
        Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) ≠ 2 := by
      intro β hβK h2
      have hrest : ∀ β' ∈ d.cascade, β' ≠ β → Lattice.pair γ (d.coroot β') = 0 := by
        intro β' hβ'K hne'
        have hzero_prod : Lattice.pair γ (d.coroot β') * Lattice.pair β' (d.coroot γ) = 0 := by
          have hsub : ∑ x ∈ ({β, β'} : Finset F.P),
              Lattice.pair γ (d.coroot x) * Lattice.pair x (d.coroot γ) ≤
              ∑ x ∈ d.cascade, Lattice.pair γ (d.coroot x) * Lattice.pair x (d.coroot γ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
              (fun x hx _ => hterm_nn x hx)
          rw [Finset.sum_pair hne'.symm, h2, hnorm] at hsub
          have := hterm_nn β' hβ'K
          omega
        have hβ'r := d.recursion.subset hβ'K
        have h1 := d.metric_pair hβ'r γ
        have h2' := d.metric_pair hγ β'
        rw [d.metric_symm β' γ] at h2'
        have hβ'pos := d.metric_pos ((d.positive β').mp hβ'r).1
        rcases mul_eq_zero.mp hzero_prod with h | h
        · exact h
        · rw [h, zero_mul] at h2'
          have : Lattice.pair γ (d.coroot β') * d.metric β' β' = 0 := by linarith only [h1, h2']
          exact (mul_eq_zero.mp this).resolve_right hβ'pos.ne'
      have hdiff1 : γ - γ' = Lattice.pair γ (d.coroot β) • β := by
        rw [hdiff_eq, Finset.sum_eq_single β (fun β' hβ' hne' => by rw [hrest β' hβ' hne', zero_smul])
          (fun hnot => (hnot hβK).elim)]
      set nβ := Lattice.pair γ (d.coroot β)
      set mβ := Lattice.pair β (d.coroot γ)
      have hcases : (nβ = 1 ∧ mβ = 2) ∨ (nβ = -1 ∧ mβ = -2) ∨ (nβ = 2 ∧ mβ = 1) ∨ (nβ = -2 ∧ mβ = -1) := by
        have hle : |nβ| ≤ 2 := by
          have hm0 : mβ ≠ 0 := by intro h0; rw [h0, mul_zero] at h2; omega
          have h1 : |nβ| * |mβ| = 2 := by rw [← abs_mul, h2]; decide
          have h2' : 1 ≤ |mβ| := Int.one_le_abs hm0
          nlinarith only [h1, h2', abs_nonneg nβ]
        have h1 : nβ = -2 ∨ nβ = -1 ∨ nβ = 0 ∨ nβ = 1 ∨ nβ = 2 := by
          have := (abs_le.mp hle).1; have := (abs_le.mp hle).2; omega
        rcases h1 with h | h | h | h | h <;> rw [h] at h2 <;> omega
      have hβr := d.recursion.subset hβK
      have hβs : β ∈ d.signedRoots := (d.mem_signedRoots β).mpr (Or.inl hβr)
      have hβw : d.w₀ β = -β := (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hβK)).2
      rcases hcases with ⟨hn1, hm2⟩ | ⟨hn1, hm2⟩ | ⟨hn2', hm1⟩ | ⟨hn2', hm1⟩
      · -- `γ - γ' = β`, `⟨β, γ^∨⟩ = 2` ⇒ `s_γ(β) = β - 2γ = -(γ + γ') ∈ Φ` (fixed by `w₀`!)
        have hsr := rootReflection_mem_signedRoots p hs hγ hβs
        rw [d.reflection_apply, show Lattice.pair β (d.coroot γ) = 2 from hm2,
          show β = γ - γ' by rw [hdiff1, show nβ = 1 from hn1, one_smul]] at hsr
        have heq : γ - γ' - (2 : ℤ) • γ = -(γ + γ') := by rw [two_smul]; abel
        rw [heq] at hsr
        exact hsum_not (by simpa only [neg_neg] using neg_mem_signedRoots hsr)
      · -- `γ - γ' = -β`, `⟨β, γ^∨⟩ = -2` ⇒ `s_γ(β) = β + 2γ = γ + γ' ∈ Φ`!
        have hsr := rootReflection_mem_signedRoots p hs hγ hβs
        rw [d.reflection_apply, show Lattice.pair β (d.coroot γ) = -2 from hm2,
          show β = -(γ - γ') by rw [hdiff1, show nβ = -1 from hn1, neg_one_smul, neg_neg]] at hsr
        have heq : -(γ - γ') - (-2 : ℤ) • γ = γ + γ' := by rw [neg_smul, two_smul]; abel
        rw [heq] at hsr
        exact hsum_not hsr
      · -- `γ - γ' = 2β`, `⟨β, γ^∨⟩ = 1` ⇒ `s_γ(β) = β - γ` is fixed by `w₀`!
        have hsr := rootReflection_mem_signedRoots p hs hγ hβs
        rw [d.reflection_apply, show Lattice.pair β (d.coroot γ) = 1 from hm1, one_smul] at hsr
        have hfix : d.w₀ (β - γ) = β - γ := by
          rw [map_sub, hβw]
          change -β - γ' = β - γ
          have h2β : γ - γ' = β + β := by
            rw [hdiff1, show nβ = 2 from hn2', two_smul]
          calc -β - γ' = -β + (γ - γ') - γ := by abel
            _ = -β + (β + β) - γ := by rw [h2β]
            _ = β - γ := by abel
        exact w0_no_fixed_root hs hrank hsr hfix
      · -- `γ - γ' = -2β`, `⟨β, γ^∨⟩ = -1` ⇒ `s_γ(β) = β + γ` is fixed by `w₀`!
        have hsr := rootReflection_mem_signedRoots p hs hγ hβs
        rw [d.reflection_apply, show Lattice.pair β (d.coroot γ) = -1 from hm1, neg_one_smul,
          sub_neg_eq_add] at hsr
        have hfix : d.w₀ (β + γ) = β + γ := by
          rw [map_add, hβw]
          change -β + γ' = β + γ
          have h2β : γ - γ' = -(β + β) := by
            rw [hdiff1, show nβ = -2 from hn2', neg_smul, two_smul]
          calc -β + γ' = -β - (γ - γ') + γ := by abel
            _ = -β - (-(β + β)) + γ := by rw [h2β]
            _ = β + γ := by abel
        exact w0_no_fixed_root hs hrank hsr hfix
    -- Therefore there exist TWO DISTINCT `β₁ ≠ β₂ ∈ d.cascade` with term `1` each!
    have hex_pair : ∃ β₁ ∈ d.cascade, ∃ β₂ ∈ d.cascade, β₁ ≠ β₂ ∧
        Lattice.pair γ (d.coroot β₁) * Lattice.pair β₁ (d.coroot γ) = 1 ∧
        Lattice.pair γ (d.coroot β₂) * Lattice.pair β₂ (d.coroot γ) = 1 ∧
        ∀ β ∈ d.cascade, β ≠ β₁ → β ≠ β₂ → Lattice.pair γ (d.coroot β) = 0 := by
      have hex1 : ∃ β₁ ∈ d.cascade,
          Lattice.pair γ (d.coroot β₁) * Lattice.pair β₁ (d.coroot γ) = 1 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) = 0 := by
          apply Finset.sum_eq_zero
          intro β hβK
          have hnn := hterm_nn β hβK
          have hle : Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) ≤ 2 := by
            have := Finset.single_le_sum (fun x hx => hterm_nn x hx) hβK; omega
          have hne1 := hall β hβK
          have hne2 := hno_term2 β hβK
          omega
        omega
      obtain ⟨β₁, hβ₁K, h1⟩ := hex1
      have hsum_er : ∑ β ∈ d.cascade.erase β₁,
          Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) = 1 := by
        have := Finset.add_sum_erase d.cascade
          (fun β => Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ)) hβ₁K
        omega
      have hex2 : ∃ β₂ ∈ d.cascade.erase β₁,
          Lattice.pair γ (d.coroot β₂) * Lattice.pair β₂ (d.coroot γ) = 1 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ β ∈ d.cascade.erase β₁,
            Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) = 0 := by
          apply Finset.sum_eq_zero
          intro β hβe
          have hβK := Finset.mem_of_mem_erase hβe
          have hnn := hterm_nn β hβK
          have hle : Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) ≤ 1 := by
            have := Finset.single_le_sum (fun x hx => hterm_nn x (Finset.mem_of_mem_erase hx)) hβe
            omega
          have hne1 := hall β hβe
          omega
        omega
      obtain ⟨β₂, hβ₂e, h2⟩ := hex2
      have hβ₂K := Finset.mem_of_mem_erase hβ₂e
      have hne12 : β₁ ≠ β₂ := (Finset.ne_of_mem_erase hβ₂e).symm
      refine ⟨β₁, hβ₁K, β₂, hβ₂K, hne12, h1, h2, fun β hβK hne1 hne2 => ?_⟩
      have hzero_p : Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) = 0 := by
        have hβe : β ∈ (d.cascade.erase β₁).erase β₂ :=
          Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hβK⟩⟩
        have hsum0 : ∑ x ∈ (d.cascade.erase β₁).erase β₂,
            Lattice.pair γ (d.coroot x) * Lattice.pair x (d.coroot γ) = 0 := by
          have := Finset.add_sum_erase (d.cascade.erase β₁)
            (fun x => Lattice.pair γ (d.coroot x) * Lattice.pair x (d.coroot γ)) hβ₂e
          omega
        have hle := Finset.single_le_sum
          (fun x hx => hterm_nn x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) hβe
        have hnn := hterm_nn β hβK
        omega
      have hβr := d.recursion.subset hβK
      have h1' := d.metric_pair hβr γ
      have h2' := d.metric_pair hγ β
      rw [d.metric_symm β γ] at h2'
      have hβpos := d.metric_pos ((d.positive β).mp hβr).1
      rcases mul_eq_zero.mp hzero_p with h | h
      · exact h
      · rw [h, zero_mul] at h2'
        have : Lattice.pair γ (d.coroot β) * d.metric β β = 0 := by linarith only [h1', h2']
        exact (mul_eq_zero.mp this).resolve_right hβpos.ne'
    obtain ⟨β₁, hβ₁K, β₂, hβ₂K, hne12, hprod1, hprod2, hrest⟩ := hex_pair
    set ε₁ := Lattice.pair γ (d.coroot β₁)
    set ε₂ := Lattice.pair γ (d.coroot β₂)
    have hε₁ : (ε₁ = 1 ∧ Lattice.pair β₁ (d.coroot γ) = 1) ∨
        (ε₁ = -1 ∧ Lattice.pair β₁ (d.coroot γ) = -1) := by
      have habs1 : |ε₁| ≤ 1 := by
        have hm0 : Lattice.pair β₁ (d.coroot γ) ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod1; omega
        have h1' : |ε₁| * |Lattice.pair β₁ (d.coroot γ)| = 1 := by rw [← abs_mul, hprod1]; decide
        have h2' : 1 ≤ |Lattice.pair β₁ (d.coroot γ)| := Int.one_le_abs hm0
        nlinarith only [h1', h2', abs_nonneg ε₁]
      have h1 : ε₁ = -1 ∨ ε₁ = 0 ∨ ε₁ = 1 := by
        have hlo := (abs_le.mp habs1).1; have hhi := (abs_le.mp habs1).2; omega
      rcases h1 with h | h | h <;> rw [h] at hprod1 <;> omega
    have hε₂ : (ε₂ = 1 ∧ Lattice.pair β₂ (d.coroot γ) = 1) ∨
        (ε₂ = -1 ∧ Lattice.pair β₂ (d.coroot γ) = -1) := by
      have habs2 : |ε₂| ≤ 1 := by
        have hm0 : Lattice.pair β₂ (d.coroot γ) ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod2; omega
        have h1' : |ε₂| * |Lattice.pair β₂ (d.coroot γ)| = 1 := by rw [← abs_mul, hprod2]; decide
        have h2' : 1 ≤ |Lattice.pair β₂ (d.coroot γ)| := Int.one_le_abs hm0
        nlinarith only [h1', h2', abs_nonneg ε₂]
      have h1 : ε₂ = -1 ∨ ε₂ = 0 ∨ ε₂ = 1 := by
        have hlo := (abs_le.mp habs2).1; have hhi := (abs_le.mp habs2).2; omega
      rcases h1 with h | h | h <;> rw [h] at hprod2 <;> omega
    have hβ₁r := d.recursion.subset hβ₁K
    have hβ₂r := d.recursion.subset hβ₂K
    have hβ₁R := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβ₁K)
    have hβ₂R := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβ₂K)
    have hmet_β₁ : d.metric β₁ β₁ = d.metric γ γ := by
      have h1 : ε₁ * d.metric β₁ β₁ = 2 * d.metric γ β₁ := d.metric_pair hβ₁r γ
      have h2 := d.metric_pair hγ β₁
      rw [d.metric_symm β₁ γ] at h2
      rcases hε₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha] at h1 <;> rw [hb] at h2 <;> omega
    have hmet_β₂ : d.metric β₂ β₂ = d.metric γ γ := by
      have h1 : ε₂ * d.metric β₂ β₂ = 2 * d.metric γ β₂ := d.metric_pair hβ₂r γ
      have h2 := d.metric_pair hγ β₂
      rw [d.metric_symm β₂ γ] at h2
      rcases hε₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha] at h1 <;> rw [hb] at h2 <;> omega
    have hdiff2 : γ - γ' = ε₁ • β₁ + ε₂ • β₂ := by
      rw [hdiff_eq]
      have hsub : {β₁, β₂} ⊆ d.cascade := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub (fun β hβK hnot => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hrest β hβK hnot.1 hnot.2, zero_smul]), Finset.sum_pair hne12]
    have hdeg_even : (d.degree γ : K) = 0 := by
      have hdeg_val : d.degree γ = ε₁ + ε₂ := by
        rw [d.degree_sum]
        have hsub : {β₁, β₂} ⊆ d.cascade := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub (fun β hβK hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hrest β hβK hnot.1 hnot.2), Finset.sum_pair hne12]
      rw [hdeg_val]
      rcases hε₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hε₂ with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] <;> simp
    -- Key formula for ANY `α ∈ R`: `2 * ⟨α, γ^∨⟩ = ε₁ * ⟨α, β₁^∨⟩ + ε₂ * ⟨α, β₂^∨⟩`
    have h2pair : ∀ {α : F.P}, α ∈ negatedRoots d →
        2 * Lattice.pair α (d.coroot γ) =
          ε₁ * Lattice.pair α (d.coroot β₁) + ε₂ * Lattice.pair α (d.coroot β₂) := by
      intro α hα
      have h1 := d.metric_pair hγ α
      have h2 := signedCoroot_metric_pair d hγ's α
      rw [hmet_γ', hpair_α_γ' hα] at h2
      have hsubm : 2 * Lattice.pair α (d.coroot γ) * d.metric γ γ = 2 * d.metric α (γ - γ') := by
        rw [metric_sub_right]; linarith
      rw [hdiff2, metric_add_right, metric_smul_right, metric_smul_right] at hsubm
      have hb1 := d.metric_pair hβ₁r α
      have hb2 := d.metric_pair hβ₂r α
      rw [hmet_β₁] at hb1; rw [hmet_β₂] at hb2
      have hcomb : 2 * Lattice.pair α (d.coroot γ) * d.metric γ γ =
          (ε₁ * Lattice.pair α (d.coroot β₁) + ε₂ * Lattice.pair α (d.coroot β₂)) * d.metric γ γ := by
        calc 2 * Lattice.pair α (d.coroot γ) * d.metric γ γ
            = ε₁ * (2 * d.metric α β₁) + ε₂ * (2 * d.metric α β₂) := by linarith
          _ = ε₁ * (Lattice.pair α (d.coroot β₁) * d.metric γ γ) +
              ε₂ * (Lattice.pair α (d.coroot β₂) * d.metric γ γ) := by rw [← hb1, ← hb2]
          _ = (ε₁ * Lattice.pair α (d.coroot β₁) + ε₂ * Lattice.pair α (d.coroot β₂)) * d.metric γ γ := by
              ring
      exact mul_right_cancel₀ hSpos.ne' hcomb
    -- Classify ALL `α ∈ R` with `α + γ ∈ Φ`: MUST have `⟨α, γ^∨⟩ = -1`, `⟨γ, α^∨⟩ = -1`, `metric α = metric γ`,
    -- and `α' := α + γ - γ' ∈ R` with `α ⊥ α'`, `α, α' ∈ RStar`, `⟨α', γ^∨⟩ = 1`!
    have hadd_char : ∀ {α : F.P} (hα : α ∈ negatedRoots d), α + γ ∈ d.signedRoots →
        Lattice.pair α (d.coroot γ) = -1 ∧ Lattice.pair γ (signedCoroot d α) = -1 ∧
        d.metric α α = d.metric γ γ ∧
        α + γ - γ' ∈ negatedRoots d ∧
        d.metric α (α + γ - γ') = 0 ∧
        α ∈ RStar d ∧ α + γ - γ' ∈ RStar d ∧
        α - γ ∉ d.signedRoots ∧ α + γ' ∉ d.signedRoots := by
      intro α hα hαγ_mem
      have hαs := ((mem_negatedRoots d).mp hα).1
      have hαw := ((mem_negatedRoots d).mp hα).2
      have hne_all := hα_ne_γ hα
      have hαpos : 0 < d.metric α α := signedCoroot_metric_pos d hαs
      set m := Lattice.pair α (d.coroot γ)
      set n := Lattice.pair γ (signedCoroot d α)
      have h1 : m * d.metric γ γ = 2 * d.metric α γ := d.metric_pair hγ α
      have h2 : n * d.metric α α = 2 * d.metric γ α := signedCoroot_metric_pair d hαs γ
      rw [d.metric_symm γ α] at h2
      have hmet_αγ' : d.metric α γ' = -d.metric α γ := by
        have h' := signedCoroot_metric_pair d hγ's α
        rw [hmet_γ', hpair_α_γ' hα] at h'; linarith
      have hmet_γγ'0 : d.metric γ γ' = 0 := by
        have hb0' : b = 0 := hb0
        rw [hb0', zero_mul] at hmet_γγ'; omega
      -- Step A: `m = -1`!
      have hm_eq : m = -1 := by
        have habs := pair_abs_le_three hs.support hnod hγs hαs hne_all.1 hne_all.2.1
        rw [signedCoroot_eq_pos hγ] at habs
        have hlo := (abs_le.mp habs).1; have hhi := (abs_le.mp habs).2
        have hm_cases : m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hm_cases with hm | hm | hm | hm | hm | hm | hm
        · -- `m = -3`: `metric(α + γ - γ') = (2 - 3) S < 0`!
          have hn1 : n = -1 := by
            have hbd := pair_prod_le_three hs.support hnod hγs hαs hne_all.1 hne_all.2.1
            rw [signedCoroot_eq_pos hγ] at hbd
            have h1' : -3 * d.metric γ γ = 2 * d.metric α γ := by rwa [hm] at h1
            nlinarith only [hbd.1, hbd.2, hm, h1', h2, hSpos, hαpos]
          have hmetα : d.metric α α = 3 * d.metric γ γ := by
            rw [hm] at h1; rw [hn1] at h2; linarith only [h1, h2]
          have hmet_diff : d.metric (α + γ - γ') (α + γ - γ') = -d.metric γ γ := by
            rw [d.metric_sub, metric_sub_right, metric_sub_right, metric_add_left, metric_add_right,
              metric_add_right, metric_add_left, metric_add_right, d.metric_symm γ α,
              d.metric_symm γ' α, d.metric_symm γ' γ, hmet_γ', hmet_γγ'0, hmet_αγ']
            rw [hm] at h1; linarith only [h1, hmetα]
          have := d.metric_nonneg (α + γ - γ')
          omega
        · -- `m = -2`: `metric(α + γ - γ') = 0` ⇒ `α = -(ε₁ β₁ + ε₂ β₂)`, contradicts `no_mix`!
          have hn1 : n = -1 := by
            have hbd := pair_prod_le_three hs.support hnod hγs hαs hne_all.1 hne_all.2.1
            rw [signedCoroot_eq_pos hγ] at hbd
            have h1' : -2 * d.metric γ γ = 2 * d.metric α γ := by rwa [hm] at h1
            nlinarith only [hbd.1, hbd.2, hm, h1', h2, hSpos, hαpos]
          have hmetα : d.metric α α = 2 * d.metric γ γ := by
            rw [hm] at h1; rw [hn1] at h2; linarith only [h1, h2]
          have hmet_diff : d.metric (α + γ - γ') (α + γ - γ') = 0 := by
            rw [d.metric_sub, metric_sub_right, metric_sub_right, metric_add_left, metric_add_right,
              metric_add_right, metric_add_left, metric_add_right, d.metric_symm γ α,
              d.metric_symm γ' α, d.metric_symm γ' γ, hmet_γ', hmet_γγ'0, hmet_αγ']
            rw [hm] at h1; linarith only [h1, hmetα]
          have h0 : α + γ - γ' = 0 := by
            by_contra hnz; have := d.metric_pos hnz; omega
          have hα_mix : α = (-ε₁) • β₁ + (-ε₂) • β₂ := by
            have hsub0 : α = -(γ - γ') := eq_neg_of_add_eq_zero_left (by rwa [← add_sub_assoc])
            rw [hsub0, hdiff2, neg_add, ← neg_smul, ← neg_smul]
          exfalso
          have hε1_ne : -ε₁ ≠ 0 := by rcases hε₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hε2_ne : -ε₂ ≠ 0 := by rcases hε₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          exact fr.E_ne_zero hs.support hnod hα
            (hs.support.no_mix hβ₁K hβ₂K hne12 hε1_ne hε2_ne (hα_mix ▸ fr.E_weight hα))
        · exact hm
        · -- `m = 0`: `metric(α + γ) = metric α + S`, `⟨γ, (α+γ)^∨⟩ = 1` ⇒ `metric α = S`,
          -- then `⟨α+γ, w₀(α+γ)^∨⟩ = -1` ⇒ `(α+γ) + (-α+γ') = γ + γ' ∈ Φ`!
          have hαγ0 : d.metric α γ = 0 := by rw [hm, zero_mul] at h1; omega
          have hmet_sum : d.metric (α + γ) (α + γ) = d.metric α α + d.metric γ γ := by
            rw [metric_add_left, metric_add_right, metric_add_right, d.metric_symm γ α, hαγ0]; omega
          have hmet_g : d.metric γ (α + γ) = d.metric γ γ := by
            rw [metric_add_right, d.metric_symm γ α, hαγ0]; omega
          have hp_g := signedCoroot_metric_pair d hαγ_mem γ
          rw [hmet_sum, hmet_g] at hp_g
          have hpair_pos : 0 < Lattice.pair γ (signedCoroot d (α + γ)) := by
            nlinarith only [hp_g, hSpos, hαpos]
          have hpair_lt2 : Lattice.pair γ (signedCoroot d (α + γ)) < 2 := by
            nlinarith only [hp_g, hSpos, hαpos]
          have hpair_1 : Lattice.pair γ (signedCoroot d (α + γ)) = 1 := by omega
          have hmetα : d.metric α α = d.metric γ γ := by rw [hpair_1, one_mul] at hp_g; omega
          have hwδ_mem := w0_mem_signedRoots p hs himp hαγ_mem
          have hwδ_eq : d.w₀ (α + γ) = -α + γ' := by rw [map_add, hαw]
          have hmet_w : d.metric (α + γ) (d.w₀ (α + γ)) = -d.metric γ γ := by
            rw [hwδ_eq, metric_add_left, metric_add_right, metric_add_right, metric_neg_right,
              d.metric_symm γ (-α), d.metric_neg, hαγ0, hmet_αγ', hαγ0, hmet_γγ'0, hmetα]; omega
          have hp_w := signedCoroot_metric_pair d hwδ_mem (α + γ)
          rw [w0_metric_invariant p himp, hmet_sum, hmetα, hmet_w] at hp_w
          have hpw_neg1 : Lattice.pair (α + γ) (signedCoroot d (d.w₀ (α + γ))) = -1 :=
            mul_right_cancel₀ hSpos.ne' (by linarith only [hp_w])
          have hδ_ne1 : α + γ ≠ d.w₀ (α + γ) := fun h => w0_no_fixed_root hs hrank hαγ_mem h.symm
          have hδ_ne2 : α + γ ≠ -(d.w₀ (α + γ)) := fun h => by
            rw [hwδ_eq, neg_add, neg_neg] at h
            have := congrArg (· - α) h
            have : γ = -γ' := by
              calc γ = (α + γ) - α := by abel
                _ = (α + -γ') - α := by rw [h]
                _ = -γ' := by abel
            exact hneg this
          have hsum_in := add_mem_signedRoots_of_pair_neg p hs hnod hwδ_mem hαγ_mem hδ_ne1 hδ_ne2 (by omega)
          rw [hwδ_eq] at hsum_in
          have heq : α + γ + (-α + γ') = γ + γ' := by abel
          rw [heq] at hsum_in
          exact (hsum_not hsum_in).elim
        · -- `m = 1`: `⟨α+γ, γ^∨⟩ = 3` ⇒ `metric(α+γ) = 3S`, `metric α = S`,
          -- `metric(α+γ, -α+γ') = -2S` ⇒ `⟨α+γ, w₀(α+γ)^∨⟩ = -4/3 ∉ ℤ`!
          have hαγ_ne1 : α + γ ≠ γ := fun h => d.signedRoot_ne ⟨α, hαs⟩ (by
            have := congrArg (· - γ) h; simpa using this)
          have hαγ_ne2 : α + γ ≠ -γ := fun h => by
            have := congrArg (fun x => Lattice.pair x (d.coroot γ)) h
            rw [add_pair, neg_pair, (d.reflection γ hγ).1] at this; omega
          have hp_g : Lattice.pair (α + γ) (signedCoroot d γ) = 3 := by
            rw [signedCoroot_eq_pos hγ, add_pair, (d.reflection γ hγ).1]; omega
          have hbd_sum := pair_prod_le_three hs.support hnod hγs hαγ_mem hαγ_ne1 hαγ_ne2
          rw [hp_g] at hbd_sum
          have hp_g2 : Lattice.pair γ (signedCoroot d (α + γ)) = 1 := by
            have h1' := signedCoroot_metric_pair d hαγ_mem γ
            have h2' := d.metric_pair hγ (α + γ)
            rw [add_pair, (d.reflection γ hγ).1, show Lattice.pair α (d.coroot γ) = 1 from hm] at h2'
            rw [d.metric_symm γ (α + γ)] at h1'
            have hpos_sum := signedCoroot_metric_pos d hαγ_mem
            nlinarith only [hbd_sum.1, hbd_sum.2, h1', h2', hSpos, hpos_sum]
          have hmet_sum : d.metric (α + γ) (α + γ) = 3 * d.metric γ γ := by
            have h1' := signedCoroot_metric_pair d hαγ_mem γ
            have h2' := d.metric_pair hγ (α + γ)
            rw [add_pair, (d.reflection γ hγ).1, show Lattice.pair α (d.coroot γ) = 1 from hm] at h2'
            rw [d.metric_symm γ (α + γ), hp_g2] at h1'; omega
          have hmetα : d.metric α α = d.metric γ γ := by
            have hsum_exp : d.metric (α + γ) (α + γ) = d.metric α α + 2 * d.metric α γ + d.metric γ γ := by
              rw [metric_add_left, metric_add_right, metric_add_right, d.metric_symm γ α]; ring
            rw [hm] at h1; linarith only [hsum_exp, hmet_sum, h1]
          have hwδ_mem := w0_mem_signedRoots p hs himp hαγ_mem
          have hwδ_eq : d.w₀ (α + γ) = -α + γ' := by rw [map_add, hαw]
          have hmet_w : d.metric (α + γ) (d.w₀ (α + γ)) = -2 * d.metric γ γ := by
            rw [hwδ_eq, metric_add_left, metric_add_right, metric_add_right, metric_neg_right,
              d.metric_symm γ (-α), d.metric_neg, hmet_αγ', hmet_γγ'0, hmetα]
            rw [hm] at h1; linarith only [h1]
          have hp_w := signedCoroot_metric_pair d hwδ_mem (α + γ)
          rw [w0_metric_invariant p himp, hmet_sum, hmet_w] at hp_w
          have hdiv : 3 * Lattice.pair (α + γ) (signedCoroot d (d.w₀ (α + γ))) = -4 :=
            mul_right_cancel₀ hSpos.ne' (by linarith only [hp_w])
          omega
        · -- `m = 2`: `⟨α+γ, γ^∨⟩ = 4 > 3`, impossible!
          have hαγ_ne1 : α + γ ≠ γ := fun h => d.signedRoot_ne ⟨α, hαs⟩ (by
            have := congrArg (· - γ) h; simpa using this)
          have hαγ_ne2 : α + γ ≠ -γ := fun h => by
            have := congrArg (fun x => Lattice.pair x (d.coroot γ)) h
            rw [add_pair, neg_pair, (d.reflection γ hγ).1] at this; omega
          have habs2 := pair_abs_le_three hs.support hnod hγs hαγ_mem hαγ_ne1 hαγ_ne2
          rw [signedCoroot_eq_pos hγ, add_pair, (d.reflection γ hγ).1] at habs2
          have := (abs_le.mp habs2).2; omega
        · -- `m = 3`: `⟨α+γ, γ^∨⟩ = 5 > 3`, impossible!
          have hαγ_ne1 : α + γ ≠ γ := fun h => d.signedRoot_ne ⟨α, hαs⟩ (by
            have := congrArg (· - γ) h; simpa using this)
          have hαγ_ne2 : α + γ ≠ -γ := fun h => by
            have := congrArg (fun x => Lattice.pair x (d.coroot γ)) h
            rw [add_pair, neg_pair, (d.reflection γ hγ).1] at this; omega
          have habs2 := pair_abs_le_three hs.support hnod hγs hαγ_mem hαγ_ne1 hαγ_ne2
          rw [signedCoroot_eq_pos hγ, add_pair, (d.reflection γ hγ).1] at habs2
          have := (abs_le.mp habs2).2; omega
      -- Step B: `n = -1` and `metric α = metric γ`!
      have hn_eq : n = -1 := by
        have hbd := pair_prod_le_three hs.support hnod hγs hαs hne_all.1 hne_all.2.1
        rw [signedCoroot_eq_pos hγ, show Lattice.pair α (d.coroot γ) = -1 from hm_eq] at hbd
        have h1' : -d.metric γ γ = 2 * d.metric α γ := by rw [hm_eq, neg_one_mul] at h1; exact h1
        have hn_neg : n < 0 := by nlinarith only [h1', h2, hSpos, hαpos]
        have hn_ge : -3 ≤ n := by linarith only [hbd.2]
        -- Compute `metric(α + γ) = metric α` and `⟨α+γ, w₀(α+γ)^∨⟩ = 2(-n - 1) ∈ {0, 1}`!
        have hmet_sum : d.metric (α + γ) (α + γ) = d.metric α α := by
          rw [metric_add_left, metric_add_right, metric_add_right, d.metric_symm γ α]; linarith only [h1']
        have hwδ_mem := w0_mem_signedRoots p hs himp hαγ_mem
        have hwδ_eq : d.w₀ (α + γ) = -α + γ' := by rw [map_add, hαw]
        have hmet_w : d.metric (α + γ) (d.w₀ (α + γ)) = d.metric γ γ - d.metric α α := by
          rw [hwδ_eq, metric_add_left, metric_add_right, metric_add_right, metric_neg_right,
            d.metric_symm γ (-α), d.metric_neg, hmet_αγ', hmet_γγ'0]; linarith only [h1']
        have hS_eq : d.metric γ γ = (-n) * d.metric α α := by linarith only [h1', h2]
        have hp_w := signedCoroot_metric_pair d hwδ_mem (α + γ)
        rw [w0_metric_invariant p himp, hmet_sum, hmet_w, hS_eq] at hp_w
        have hpw_val : Lattice.pair (α + γ) (signedCoroot d (d.w₀ (α + γ))) = 2 * (-n - 1) :=
          mul_right_cancel₀ hαpos.ne' (by linarith only [hp_w])
        have hδ_ne1 : α + γ ≠ d.w₀ (α + γ) := fun h => w0_no_fixed_root hs hrank hαγ_mem h.symm
        have hδ_ne2 : α + γ ≠ -(d.w₀ (α + γ)) := fun h => by
          rw [hwδ_eq, neg_add, neg_neg] at h
          apply hneg
          calc γ = (α + γ) - α := by abel
            _ = (α + -γ') - α := by rw [h]
            _ = -γ' := by abel
        have hbd_w := pair_prod_le_three hs.support hnod hwδ_mem hαγ_mem hδ_ne1 hδ_ne2
        have hsymm_w : Lattice.pair (d.w₀ (α + γ)) (signedCoroot d (α + γ)) =
            Lattice.pair (α + γ) (signedCoroot d (d.w₀ (α + γ))) := by
          have h1'' := signedCoroot_metric_pair d hαγ_mem (d.w₀ (α + γ))
          have h2'' := signedCoroot_metric_pair d hwδ_mem (α + γ)
          rw [w0_metric_invariant p himp, d.metric_symm (α + γ) (d.w₀ (α + γ))] at h2''
          have hpos_sum := signedCoroot_metric_pos d hαγ_mem
          exact mul_right_cancel₀ hpos_sum.ne' (h1''.trans h2''.symm)
        rw [hsymm_w, hpw_val] at hbd_w
        nlinarith only [hbd_w.2, hn_neg, hn_ge]
      have hmetα : d.metric α α = d.metric γ γ := by
        rw [hm_eq, neg_one_mul] at h1; rw [hn_eq, neg_one_mul] at h2; linarith only [h1, h2]
      -- Step C: `α' := α + γ - γ' = α + ε₁ β₁ + ε₂ β₂ ∈ R`, `α ⊥ α'`, and `α, α' ∈ RStar d`!
      have h2p := h2pair hα
      rw [show Lattice.pair α (d.coroot γ) = -1 from hm_eq] at h2p
      have hα'_eq : α + γ - γ' = α + ε₁ • β₁ + ε₂ • β₂ := by
        rw [add_sub_assoc, hdiff2, add_assoc]
      have horth : d.metric α (α + γ - γ') = 0 := by
        rw [metric_sub_right, metric_add_right, hmet_αγ', hmetα]
        rw [hm_eq, neg_one_mul] at h1; linarith only [h1]
      have hα'_w : d.w₀ (α + γ - γ') = -(α + γ - γ') := by
        rw [map_sub, map_add, hαw, show d.w₀ γ' = γ from hw γ]; abel
      have hpair_β_bd : ∀ β ∈ d.cascade, d.metric β β = d.metric γ γ →
          |Lattice.pair α (d.coroot β)| ≤ 2 := by
        intro β hβK hmb
        have hβr := d.recursion.subset hβK
        have hβs : β ∈ d.signedRoots := (d.mem_signedRoots β).mpr (Or.inl hβr)
        by_cases h1' : α = β
        · rw [h1', (d.reflection β hβr).1]; decide
        by_cases h2' : α = -β
        · rw [h2', neg_pair, (d.reflection β hβr).1]; decide
        have hbd := pair_prod_le_three hs.support hnod hβs hαs h1' h2'
        rw [signedCoroot_eq_pos hβr] at hbd
        have hpeq : Lattice.pair β (signedCoroot d α) = Lattice.pair α (d.coroot β) := by
          have ha1 := d.metric_pair hβr α
          have ha2 := signedCoroot_metric_pair d hαs β
          rw [hmb] at ha1
          rw [hmetα, d.metric_symm β α] at ha2
          exact mul_right_cancel₀ hSpos.ne' (ha2.trans ha1.symm)
        rw [hpeq] at hbd
        have hsq3 : |Lattice.pair α (d.coroot β)| * |Lattice.pair α (d.coroot β)| ≤ 3 := by
          rw [← abs_mul, abs_of_nonneg hbd.1]; exact hbd.2
        nlinarith only [hsq3, abs_nonneg (Lattice.pair α (d.coroot β))]
      have hb1_bd := hpair_β_bd β₁ hβ₁K hmet_β₁
      have hb2_bd := hpair_β_bd β₂ hβ₂K hmet_β₂
      set k₁ := ε₁ * Lattice.pair α (d.coroot β₁)
      set k₂ := ε₂ * Lattice.pair α (d.coroot β₂)
      have hk1_le : |k₁| ≤ 2 := by
        rcases hε₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [k₁, h, hb1_bd]
      have hk2_le : |k₂| ≤ 2 := by
        rcases hε₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [k₂, h, hb2_bd]
      have hk_cases : (k₁ = -2 ∧ k₂ = 0) ∨ (k₁ = 0 ∧ k₂ = -2) ∨ (k₁ = -1 ∧ k₂ = -1) := by
        have := (abs_le.mp hk1_le).1; have := (abs_le.mp hk1_le).2
        have := (abs_le.mp hk2_le).1; have := (abs_le.mp hk2_le).2
        omega
      have hα'_mem_and_RStar : α + γ - γ' ∈ negatedRoots d ∧ α ∈ RStar d ∧ α + γ - γ' ∈ RStar d := by
        have hpair_eq_pm2 : ∀ {β : F.P} (hβK : β ∈ d.cascade) (ε : ℤ),
            d.metric β β = d.metric γ γ → (ε = 1 ∨ ε = -1) →
            ε * Lattice.pair α (d.coroot β) = -2 → α = (-ε) • β := by
          intro β hβK ε hmb hε hp2
          have hβr := d.recursion.subset hβK
          have h1' := d.metric_pair hβr α
          have hmet_zero : d.metric (α + ε • β) (α + ε • β) = 0 := by
            rw [metric_add_left, metric_add_right, metric_add_right, d.metric_smul,
              metric_smul_right, d.metric_smul, metric_smul_right, d.metric_symm β α, hmb, hmetα]
            rw [hmb] at h1'
            rcases hε with rfl | rfl
            · rw [one_mul] at hp2; rw [hp2] at h1'; linarith
            · have hp2' : Lattice.pair α (d.coroot β) = 2 := by omega
              rw [hp2'] at h1'; linarith
          have h0 : α + ε • β = 0 := by by_contra hnz; have := d.metric_pos hnz; omega
          have := eq_neg_of_add_eq_zero_left h0
          rwa [← neg_smul] at this
        have hα_in_RStar_of_comp : ∀ (x : F.P), x ∈ negatedRoots d → d.metric x x = d.metric γ γ →
            (SameComponent d x β₁ ∨ SameComponent d x β₂) → x ∈ RStar d := by
          intro x hxR hmx hsc
          refine mem_RStar.mpr ⟨hxR, ?_⟩
          by_cases hlong : IsLongInR d x
          · exact Or.inl hlong
          · right
            rcases hsc with hsc1 | hsc2
            · refine ⟨β₁, hβ₁K, hsc1, fun hβlong => hlong fun δ hδR hδsc => ?_⟩
              rw [hmx, ← hmet_β₁]; exact hβlong δ hδR (hsc1.symm.trans hδsc)
            · refine ⟨β₂, hβ₂K, hsc2, fun hβlong => hlong fun δ hδR hδsc => ?_⟩
              rw [hmx, ← hmet_β₂]; exact hβlong δ hδR (hsc2.symm.trans hδsc)
        rcases hk_cases with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
        · have hα_eq : α = (-ε₁) • β₁ := hpair_eq_pm2 hβ₁K ε₁ hmet_β₁
            (hε₁.imp And.left And.left) hk1
          have hα'_eq2 : α + γ - γ' = ε₂ • β₂ := by
            rw [hα'_eq, hα_eq, neg_smul]; abel
          have hα_in : α ∈ RStar d := by
            rcases hε₁ with ⟨h, _⟩ | ⟨h, _⟩
            · rw [hα_eq, h, neg_one_smul]; exact neg_cascade_mem_RStar hex hw hβ₁K
            · rw [hα_eq, h, neg_neg, one_smul]; exact cascade_mem_RStar hex hw hβ₁K
          have hα'_in : α + γ - γ' ∈ RStar d := by
            rcases hε₂ with ⟨h, _⟩ | ⟨h, _⟩
            · rw [hα'_eq2, h, one_smul]; exact cascade_mem_RStar hex hw hβ₂K
            · rw [hα'_eq2, h, neg_one_smul]; exact neg_cascade_mem_RStar hex hw hβ₂K
          exact ⟨(mem_RStar.mp hα'_in).1, hα_in, hα'_in⟩
        · have hα_eq : α = (-ε₂) • β₂ := hpair_eq_pm2 hβ₂K ε₂ hmet_β₂
            (hε₂.imp And.left And.left) hk2
          have hα'_eq2 : α + γ - γ' = ε₁ • β₁ := by
            rw [hα'_eq, hα_eq, neg_smul]; abel
          have hα_in : α ∈ RStar d := by
            rcases hε₂ with ⟨h, _⟩ | ⟨h, _⟩
            · rw [hα_eq, h, neg_one_smul]; exact neg_cascade_mem_RStar hex hw hβ₂K
            · rw [hα_eq, h, neg_neg, one_smul]; exact cascade_mem_RStar hex hw hβ₂K
          have hα'_in : α + γ - γ' ∈ RStar d := by
            rcases hε₁ with ⟨h, _⟩ | ⟨h, _⟩
            · rw [hα'_eq2, h, one_smul]; exact cascade_mem_RStar hex hw hβ₁K
            · rw [hα'_eq2, h, neg_one_smul]; exact neg_cascade_mem_RStar hex hw hβ₁K
          exact ⟨(mem_RStar.mp hα'_in).1, hα_in, hα'_in⟩
        · -- `k₁ = -1`, `k₂ = -1`: `s_{β₂}(s_{β₁}(α)) = α + ε₁ β₁ + ε₂ β₂ = α'`!
          have hp1 : Lattice.pair α (d.coroot β₁) = -ε₁ := by
            rcases hε₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [k₁] at hk1 <;> rw [h] at hk1 <;> omega
          have hp2 : Lattice.pair α (d.coroot β₂) = -ε₂ := by
            rcases hε₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [k₂] at hk2 <;> rw [h] at hk2 <;> omega
          have h12_orth : Lattice.pair β₁ (d.coroot β₂) = 0 := hex.orthogonal hw hβ₁K hβ₂K hne12
          have hstep1 : d.rootReflection β₁ α = α + ε₁ • β₁ := by
            rw [d.reflection_apply, hp1, neg_smul, sub_neg_eq_add]
          have hstep2 : d.rootReflection β₂ (d.rootReflection β₁ α) = α + γ - γ' := by
            rw [hstep1, d.reflection_apply, add_pair, smul_pair, h12_orth, mul_zero, add_zero, hp2,
              neg_smul, sub_neg_eq_add, ← hα'_eq]
          have hα's : α + γ - γ' ∈ d.signedRoots := by
            rw [← hstep2]
            exact rootReflection_mem_signedRoots p hs hβ₂r
              (rootReflection_mem_signedRoots p hs hβ₁r hαs)
          have hα'R : α + γ - γ' ∈ negatedRoots d := (mem_negatedRoots d).mpr ⟨hα's, hα'_w⟩
          have hmetα' : d.metric (α + γ - γ') (α + γ - γ') = d.metric γ γ := by
            rw [← hstep2, d.metric_invariant hβ₂r, d.metric_invariant hβ₁r, hmetα]
          have hmet_αβ₁ : d.metric α β₁ ≠ 0 := by
            have h' := d.metric_pair hβ₁r α
            rw [hp1, hmet_β₁] at h'
            rcases hε₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h' <;> omega
          have hmet_α'β₁ : d.metric (α + γ - γ') β₁ ≠ 0 := by
            have h' := d.metric_pair hβ₁r (α + γ - γ')
            have hpα'1 : Lattice.pair (α + γ - γ') (d.coroot β₁) = ε₁ := by
              rw [hα'_eq, add_pair, add_pair, smul_pair, smul_pair, hp1,
                (d.reflection β₁ hβ₁r).1, hex.orthogonal hw hβ₂K hβ₁K hne12.symm]; ring
            rw [hpα'1, hmet_β₁] at h'
            rcases hε₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h' <;> omega
          exact ⟨hα'R,
            hα_in_RStar_of_comp α hα hmetα (Or.inl (SameComponent.step hα hβ₁R hmet_αβ₁)),
            hα_in_RStar_of_comp (α + γ - γ') hα'R hmetα' (Or.inl (SameComponent.step hα'R hβ₁R hmet_α'β₁))⟩
      -- Step D: `α - γ ∉ Φ` and `α + γ' ∉ Φ`!
      have hnot_sub : α - γ ∉ d.signedRoots := by
        intro hsub
        have hmem_neg : (-α) + γ ∈ d.signedRoots := by
          have h' := neg_mem_signedRoots hsub
          rwa [neg_sub, sub_eq_add_neg, add_comm] at h'
        -- Apply Step A's contradiction for `⟨-α, γ^∨⟩ = +1`!
        have hp_neg : Lattice.pair (-α) (d.coroot γ) = 1 := by
          rw [neg_pair, show Lattice.pair α (d.coroot γ) = -1 from hm_eq]; decide
        have hne1 : -α + γ ≠ γ := fun h => d.signedRoot_ne ⟨α, hαs⟩ (by
          have := congrArg (· - γ) h; simpa using this)
        have hne2 : -α + γ ≠ -γ := fun h => by
          have := congrArg (fun x => Lattice.pair x (d.coroot γ)) h
          rw [add_pair, neg_pair, neg_pair, (d.reflection γ hγ).1,
            show Lattice.pair α (d.coroot γ) = -1 from hm_eq] at this; omega
        have hp_g : Lattice.pair (-α + γ) (signedCoroot d γ) = 3 := by
          rw [signedCoroot_eq_pos hγ, add_pair, (d.reflection γ hγ).1, hp_neg]; decide
        have hbd_sum := pair_prod_le_three hs.support hnod hγs hmem_neg hne1 hne2
        rw [hp_g] at hbd_sum
        have hp_g2 : Lattice.pair γ (signedCoroot d (-α + γ)) = 1 := by
          have h1' := signedCoroot_metric_pair d hmem_neg γ
          have h2' := d.metric_pair hγ (-α + γ)
          rw [add_pair, (d.reflection γ hγ).1, hp_neg] at h2'
          rw [d.metric_symm γ (-α + γ)] at h1'
          have hpos_sum := signedCoroot_metric_pos d hmem_neg
          nlinarith only [hbd_sum.1, hbd_sum.2, h1', h2', hSpos, hpos_sum]
        have hmet_sum : d.metric (-α + γ) (-α + γ) = 3 * d.metric γ γ := by
          have h1' := signedCoroot_metric_pair d hmem_neg γ
          have h2' := d.metric_pair hγ (-α + γ)
          rw [add_pair, (d.reflection γ hγ).1, hp_neg] at h2'
          rw [d.metric_symm γ (-α + γ), hp_g2] at h1'; omega
        have hwδ_mem := w0_mem_signedRoots p hs himp hmem_neg
        have hwδ_eq : d.w₀ (-α + γ) = α + γ' := by rw [map_add, map_neg, hαw, neg_neg]
        have hmet_αγ_v : 2 * d.metric α γ = -d.metric γ γ := by
          rw [hm_eq] at h1; linarith
        have hmet_w : d.metric (-α + γ) (d.w₀ (-α + γ)) = -2 * d.metric γ γ := by
          rw [hwδ_eq, metric_add_left, metric_add_right, metric_add_right, d.metric_neg,
            d.metric_neg, d.metric_symm γ α, hmet_αγ', hmet_γγ'0, hmetα]
          linarith
        have hp_w := signedCoroot_metric_pair d hwδ_mem (-α + γ)
        rw [w0_metric_invariant p himp, hmet_sum, hmet_w] at hp_w
        have hdiv : 3 * Lattice.pair (-α + γ) (signedCoroot d (d.w₀ (-α + γ))) = -4 :=
          mul_right_cancel₀ hSpos.ne' (by linarith)
        omega
      have hnot_add' : α + γ' ∉ d.signedRoots := by
        intro hmem
        have hwmem := w0_mem_signedRoots p hs himp hmem
        rw [map_add, hαw, show d.w₀ γ' = γ from hw γ] at hwmem
        have hneg_m := neg_mem_signedRoots hwmem
        rw [neg_add, neg_neg, ← sub_eq_add_neg] at hneg_m
        exact hnot_sub hneg_m
      exact ⟨hm_eq, hn_eq, hmetα, hα'_mem_and_RStar.1, horth, hα'_mem_and_RStar.2.1,
        hα'_mem_and_RStar.2.2, hnot_sub, hnot_add'⟩
    -- NOW PROVE `localAd (qγ.u t * qγ'.u t) (SStar fr) = SStar fr` for `b = 0`!
    intro t
    rw [SStar, map_add, hdEta_act t, hdeg_even, zero_smul, add_zero]
    congr 1
    -- Split `RStar d` into three disjoint subsets:
    -- `A := {α ∈ RStar d | α + γ ∈ Φ}`, `B := {α ∈ RStar d | α + γ' ∈ Φ}`, `C := the rest`!
    set A := (RStar d).filter (fun α => α + γ ∈ d.signedRoots)
    set B := (RStar d).filter (fun α => α + γ' ∈ d.signedRoots)
    set C := (RStar d).filter (fun α => α + γ ∉ d.signedRoots ∧ α + γ' ∉ d.signedRoots)
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro α hαA hαB
      have hαR := (mem_RStar.mp (Finset.mem_filter.mp hαA).1).1
      exact (hadd_char hαR (Finset.mem_filter.mp hαA).2).2.2.2.2.2.2.2.2
        (Finset.mem_filter.mp hαB).2
    have hABC_eq : RStar d = (A ∪ B) ∪ C := by
      ext α
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hα
        by_cases h1 : α + γ ∈ d.signedRoots
        · exact Or.inl (Or.inl ⟨hα, h1⟩)
        · by_cases h2 : α + γ' ∈ d.signedRoots
          · exact Or.inl (Or.inr ⟨hα, h2⟩)
          · exact Or.inr ⟨hα, h1, h2⟩
      · rintro ((⟨hα, _⟩ | ⟨hα, _⟩) | ⟨hα, _⟩) <;> exact hα
    have hAB_C_disj : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h2.2.1 h
      · exact h2.2.2 h
    rw [hABC_eq, Finset.sum_union hAB_C_disj, Finset.sum_union hAB_disj, map_add, map_add]
    -- Every `α ∈ C` is individually fixed!
    have hC_fix : localAd (qγ.u t * qγ'.u t) (∑ α ∈ C, fr.E α) = ∑ α ∈ C, fr.E α := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun α hαC => ?_
      obtain ⟨hαRS, hnot1, hnot2⟩ := Finset.mem_filter.mp hαC
      have hαR := (mem_RStar.mp hαRS).1
      have hαs := ((mem_negatedRoots d).mp hαR).1
      have hne_all := hα_ne_γ hαR
      have hp0 : Lattice.pair α (d.coroot γ) = 0 := by
        by_contra hne0
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · exact hnot1 (add_mem_signedRoots_of_pair_neg p hs hnod hγs hαs hne_all.1 hne_all.2.1
            (by rwa [signedCoroot_eq_pos hγ]))
        · have hneg' : Lattice.pair α (signedCoroot d γ') < 0 := by rw [hpair_α_γ' hαR]; omega
          exact hnot2 (add_mem_signedRoots_of_pair_neg p hs hnod hγ's hαs hne_all.2.2.1 hne_all.2.2.2 hneg')
      exact hfix_of_orth_and_not_add hαR hp0 hnot1 t
    -- Map `α ↦ α + γ - γ'` is a bijection `A ≃ B`!
    have hB_eq_img : B = A.image (fun α => α + γ - γ') := by
      ext x
      simp only [Finset.mem_image, A, B, Finset.mem_filter]
      constructor
      · rintro ⟨hxRS, hxγ'⟩
        have hxR := (mem_RStar.mp hxRS).1
        -- Apply `hadd_char` to `-x` (since `(-x) + γ = -d.w₀(x + γ') ∈ Φ`!)
        have hnxR := neg_mem_negatedRoots hxR
        have hnxγ : (-x) + γ ∈ d.signedRoots := by
          have hw' := w0_mem_signedRoots p hs himp hxγ'
          rwa [map_add, ((mem_negatedRoots d).mp hxR).2, show d.w₀ γ' = γ from hw γ] at hw'
        have hch := hadd_char hnxR hnxγ
        set α := x - γ + γ'
        have hα_eq : α = -((-x) + γ - γ') := by dsimp only [α]; abel
        have hαRS : α ∈ RStar d := by rw [hα_eq]; exact neg_mem_RStar hch.2.2.2.2.2.2.1
        have hαγ : α + γ ∈ d.signedRoots := by
          have : α + γ = x + γ' := by dsimp only [α]; abel
          rwa [this]
        exact ⟨α, ⟨hαRS, hαγ⟩, by dsimp only [α]; abel⟩
      · rintro ⟨α, ⟨hαRS, hαγ⟩, rfl⟩
        have hαR := (mem_RStar.mp hαRS).1
        have hch := hadd_char hαR hαγ
        refine ⟨hch.2.2.2.2.2.2.1, ?_⟩
        have : α + γ - γ' + γ' = α + γ := sub_add_cancel _ _
        rwa [this]
    have hAB_fix : localAd (qγ.u t * qγ'.u t) ((∑ α ∈ A, fr.E α) + ∑ α ∈ B, fr.E α) =
        (∑ α ∈ A, fr.E α) + ∑ α ∈ B, fr.E α := by
      rw [hB_eq_img, Finset.sum_image (fun a _ b _ h => by
        have := congrArg (· + γ' - γ) h; simpa only [sub_add_cancel, add_sub_cancel_right] using this),
        ← Finset.sum_add_distrib, map_sum]
      refine Finset.sum_congr rfl fun α hαA => ?_
      obtain ⟨hαRS, hαγ⟩ := Finset.mem_filter.mp hαA
      have hαR := (mem_RStar.mp hαRS).1
      have hch := hadd_char hαR hαγ
      set α' := α + γ - γ'
      have hα'R : α' ∈ negatedRoots d := hch.2.2.2.1
      have hα'γ_p : Lattice.pair α' (d.coroot γ) = 1 := by
        simp only [α', sub_pair, add_pair, hch.1, (d.reflection γ hγ).1]
        have h1 : Lattice.pair γ' (d.coroot γ) = 0 := by
          have h1' := signedCoroot_metric_pair d hγs γ'
          rw [signedCoroot_eq_pos hγ, d.metric_symm γ' γ] at h1'
          have hb0' : b = 0 := hb0
          rw [hb0', zero_mul] at hmet_γγ'
          have : Lattice.pair γ' (d.coroot γ) * d.metric γ γ = 0 := by linarith only [h1', hmet_γγ']
          exact (mul_eq_zero.mp this).resolve_right hSpos.ne'
        omega
      have hγα'_p : Lattice.pair γ (signedCoroot d α') = 1 := by
        have hmetα' : d.metric α' α' = d.metric γ γ := by
          rw [show α' = α + γ - γ' from rfl, d.metric_sub, metric_sub_right, metric_sub_right,
            metric_add_left, metric_add_right, metric_add_right, metric_add_left, metric_add_right,
            d.metric_symm γ α, d.metric_symm γ' α, d.metric_symm γ' γ, hmet_γ']
          have hαγ_m : 2 * d.metric α γ = -d.metric γ γ := by
            have := d.metric_pair hγ α; rw [hch.1] at this; linarith only [this]
          have hαγ'_m : 2 * d.metric α γ' = d.metric γ γ := by
            have := signedCoroot_metric_pair d hγ's α
            rw [hmet_γ', hpair_α_γ' hαR, hch.1] at this; linarith only [this]
          have hγγ'0 : d.metric γ γ' = 0 := by
            have hb0' : b = 0 := hb0
            rw [hb0', zero_mul] at hmet_γγ'; omega
          linarith only [hch.2.2.1, hαγ_m, hαγ'_m, hγγ'0]
        have h1 := d.metric_pair hγ α'
        have h2 := signedCoroot_metric_pair d ((mem_negatedRoots d).mp hα'R).1 γ
        rw [hα'γ_p] at h1
        rw [hmetα', d.metric_symm γ α'] at h2
        exact mul_right_cancel₀ hSpos.ne' (by linarith only [h1, h2])
      have hα'_not_add : α' + γ ∉ d.signedRoots := fun hmem => by
        have := (hadd_char hα'R hmem).1; omega
      have hα'_not_sub' : α' - γ' ∉ d.signedRoots := fun hmem => by
        have hw' := w0_mem_signedRoots p hs himp hmem
        rw [map_sub, ((mem_negatedRoots d).mp hα'R).2, show d.w₀ γ' = γ from hw γ] at hw'
        have hneg' := neg_mem_signedRoots hw'
        rw [sub_eq_add_neg, neg_add, neg_neg, neg_neg] at hneg'
        exact hα'_not_add hneg'
      rw [map_add,
        hact_neg1 hαR hch.1 hch.2.1 hch.2.2.2.2.2.2.2.1 hch.2.2.2.2.2.2.2.2 t,
        hact_pos1 hα'R hα'γ_p hγα'_p hα'_not_add hα'_not_sub' t]
      -- Show `localAd (rootN fr α hαR) qγ.vector = localAd (rootN fr α' hα'R) qγ'.vector`!
      have hcancel : localAd (rootN fr α hαR) qγ.vector = localAd (rootN fr α' hα'R) qγ'.vector := by
        set h := rootN fr α hαR * rootN fr α' hα'R * p.n
        have hc1 : Commute (rootN fr α hαR) (rootN fr α' hα'R) :=
          rootN_comm_of_orth_signed fr hs hnod hrank hαR hα'R hch.2.2.2.2.1
        have hc2 : Commute (rootN fr α hαR) p.n := rootN_comm_n fr hstr hαR
        have hc3 : Commute (rootN fr α' hα'R) p.n := rootN_comm_n fr hstr hα'R
        have hh2 : h * h = 1 := by
          dsimp only [h]
          calc rootN fr α hαR * rootN fr α' hα'R * p.n * (rootN fr α hαR * rootN fr α' hα'R * p.n)
              = (rootN fr α hαR * rootN fr α hαR) * (rootN fr α' hα'R * rootN fr α' hα'R) * (p.n * p.n) := by
                have h1 : rootN fr α' hα'R * (p.n * rootN fr α hαR) = rootN fr α hαR * (rootN fr α' hα'R * p.n) := by
                  rw [← hc2.eq, ← mul_assoc, hc1.symm.eq, mul_assoc]
                calc rootN fr α hαR * rootN fr α' hα'R * p.n * (rootN fr α hαR * rootN fr α' hα'R * p.n)
                    = rootN fr α hαR * (rootN fr α' hα'R * (p.n * rootN fr α hαR)) * rootN fr α' hα'R * p.n := by
                      simp only [mul_assoc]
                  _ = rootN fr α hαR * (rootN fr α hαR * (rootN fr α' hα'R * p.n)) * rootN fr α' hα'R * p.n := by
                      rw [h1]
                  _ = (rootN fr α hαR * rootN fr α hαR) * rootN fr α' hα'R * (p.n * rootN fr α' hα'R) * p.n := by
                      simp only [mul_assoc]
                  _ = (rootN fr α hαR * rootN fr α hαR) * (rootN fr α' hα'R * rootN fr α' hα'R) * (p.n * p.n) := by
                      rw [← hc3.eq]; simp only [mul_assoc]
            _ = 1 := by rw [rootN_sq, rootN_sq, hn2, one_mul, one_mul]
        -- Check weight of `localAd h qγ.vector` is `γ`!
        have hh_wt : F.T.Weight γ (localAd h qγ.vector) := by
          dsimp only [h]
          rw [localAd_mul, localAd_mul, hEγ'_eq]
          have hw1 := rootN_adjoint_weight fr hs.support hα'R qγ'.vector_weight
          have hw2 := rootN_adjoint_weight fr hs.support hαR hw1
          have hpair_γ'_α' : Lattice.pair γ' (signedCoroot d α') = -1 := by
            have h1 := signedCoroot_w0_pair p hs himp ((mem_negatedRoots d).mp hα'R).1 γ
            rw [((mem_negatedRoots d).mp hα'R).2,
              signedCoroot_neg hs.support ((mem_negatedRoots d).mp hα'R).1, pair_neg_right,
              hγα'_p] at h1
            change -Lattice.pair γ' (signedCoroot d α') = 1 at h1
            omega
          have hstep1 : signedReflection d α' γ' = α + γ := by
            rw [signedReflection, hpair_γ'_α', neg_one_smul, sub_neg_eq_add]
            dsimp only [α']; abel
          have hpair_α'_α : Lattice.pair (α + γ) (signedCoroot d α) = 1 := by
            rw [add_pair, signedCoroot_pair_self d ((mem_negatedRoots d).mp hαR).1, hch.2.1]; decide
          have hstep2 : signedReflection d α (α + γ) = γ := by
            rw [signedReflection, hpair_α'_α, one_smul, add_comm, add_sub_cancel_right]
          change F.T.Weight (signedReflection d α (signedReflection d α' γ')) _ at hw2
          rwa [hstep1, hstep2] at hw2
        obtain ⟨lam, hlam⟩ := hs.plus γ hγ _ hh_wt
        have hlam_sq : lam ^ 2 = 1 := by
          have h2 := congrArg (localAd h) hlam
          rw [← localAd_mul, hh2, localAd_one, map_smul, hlam, smul_smul, ← sq] at h2
          have hne_v : qγ.vector ≠ 0 := hs.plus_nonzero hγ
          have h1 : (1 : K) • qγ.vector = lam ^ 2 • qγ.vector := by rw [one_smul]; exact h2
          exact (smul_left_injective K hne_v h1).symm
        have hlam1 : lam = 1 := by
          apply frobenius_inj K 2
          change lam ^ 2 = 1 ^ 2
          rw [one_pow, hlam_sq]
        rw [hlam1, one_smul] at hlam
        have hfin := congrArg (localAd (rootN fr α hαR)) hlam
        dsimp only [h] at hfin
        rw [← localAd_mul, ← mul_assoc, ← mul_assoc, rootN_sq, one_mul, localAd_mul, hEγ'_eq] at hfin
        exact hfin.symm
      rw [hcancel]
      have hrew : (fr.E α + t • localAd (rootN fr α' hα'R) qγ'.vector) +
          (fr.E α' + t • localAd (rootN fr α' hα'R) qγ'.vector) =
          (fr.E α + fr.E α') + (t • localAd (rootN fr α' hα'R) qγ'.vector +
            t • localAd (rootN fr α' hα'R) qγ'.vector) := by abel
      rw [hrew, lie_add_self, add_zero]
    rw [← map_add, hAB_fix, hC_fix]
  · -- ========================================================================
    -- CASE `b = 1`: `∑_{β ∈ K} n_β * m_β = 1`, unique `β ∈ K` with `γ - γ' = ε • β`!
    -- ========================================================================
    rw [hb1] at hnorm
    have hex1 : ∃ β ∈ d.cascade,
        Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) = 1 ∧
        ∀ β' ∈ d.cascade, β' ≠ β → Lattice.pair γ (d.coroot β') = 0 := by
      have hex_b : ∃ β ∈ d.cascade,
          Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) = 1 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) * Lattice.pair β (d.coroot γ) = 0 := by
          apply Finset.sum_eq_zero
          intro β hβK
          have hnn := hterm_nn β hβK
          have hle := Finset.single_le_sum (fun x hx => hterm_nn x hx) hβK
          have hne1 := hall β hβK
          omega
        omega
      obtain ⟨β, hβK, h1⟩ := hex_b
      refine ⟨β, hβK, h1, fun β' hβ'K hne' => ?_⟩
      have hzero_p : Lattice.pair γ (d.coroot β') * Lattice.pair β' (d.coroot γ) = 0 := by
        have hsub : ∑ x ∈ ({β, β'} : Finset F.P),
            Lattice.pair γ (d.coroot x) * Lattice.pair x (d.coroot γ) ≤
            ∑ x ∈ d.cascade, Lattice.pair γ (d.coroot x) * Lattice.pair x (d.coroot γ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
            (fun x hx _ => hterm_nn x hx)
        rw [Finset.sum_pair hne'.symm, h1, hnorm] at hsub
        have := hterm_nn β' hβ'K
        omega
      have hβ'r := d.recursion.subset hβ'K
      have h1' := d.metric_pair hβ'r γ
      have h2' := d.metric_pair hγ β'
      rw [d.metric_symm β' γ] at h2'
      have hβ'pos := d.metric_pos ((d.positive β').mp hβ'r).1
      rcases mul_eq_zero.mp hzero_p with h | h
      · exact h
      · rw [h, zero_mul] at h2'
        have : Lattice.pair γ (d.coroot β') * d.metric β' β' = 0 := by linarith only [h1', h2']
        exact (mul_eq_zero.mp this).resolve_right hβ'pos.ne'
    obtain ⟨β, hβK, hprod, hrest⟩ := hex1
    set ε := Lattice.pair γ (d.coroot β)
    have hε : (ε = 1 ∧ Lattice.pair β (d.coroot γ) = 1) ∨
        (ε = -1 ∧ Lattice.pair β (d.coroot γ) = -1) := by
      have habs : |ε| ≤ 1 := by
        have hm0 : Lattice.pair β (d.coroot γ) ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; omega
        have h1' : |ε| * |Lattice.pair β (d.coroot γ)| = 1 := by rw [← abs_mul, hprod]; decide
        have h2' : 1 ≤ |Lattice.pair β (d.coroot γ)| := Int.one_le_abs hm0
        nlinarith only [h1', h2', abs_nonneg ε]
      have h1 : ε = -1 ∨ ε = 0 ∨ ε = 1 := by
        have hlo := (abs_le.mp habs).1; have hhi := (abs_le.mp habs).2; omega
      rcases h1 with h | h | h <;> rw [h] at hprod <;> omega
    have hβr := d.recursion.subset hβK
    have hβpos : β ∈ posNegatedRoots d := cascade_mem_posNegatedRoots hex hw hβK
    have hβR : β ∈ negatedRoots d := posNegatedRoots_subset_negatedRoots hβpos
    have hβ_in_RS : β ∈ RStar d := cascade_mem_RStar hex hw hβK
    have hmet_β : d.metric β β = d.metric γ γ := by
      have h1 := d.metric_pair hβr γ
      have h2 := d.metric_pair hγ β
      rw [d.metric_symm β γ] at h2
      rcases hε with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rw [show Lattice.pair γ (d.coroot β) = _ from ha] at h1 <;> rw [hb] at h2 <;> omega
    have hdiff1 : γ - γ' = ε • β := by
      rw [hdiff_eq, Finset.sum_eq_single β (fun β' hβ' hne' => by rw [hrest β' hβ' hne', zero_smul])
        (fun hnot => (hnot hβK).elim)]
    have hdeg_odd : (d.degree γ : K) = 1 := by
      have hdeg_val : d.degree γ = ε := by
        rw [d.degree_sum, Finset.sum_eq_single β hrest (fun hnot => (hnot hβK).elim)]
      rw [hdeg_val]
      rcases hε with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, Int.cast_one]
      · rw [h, Int.cast_neg, Int.cast_one]
        exact (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero (1 : K))).symm
    have h2pair : ∀ {α : F.P}, α ∈ negatedRoots d →
        2 * Lattice.pair α (d.coroot γ) = ε * Lattice.pair α (d.coroot β) := by
      intro α hα
      have h1 := d.metric_pair hγ α
      have h2 := signedCoroot_metric_pair d hγ's α
      rw [hmet_γ', hpair_α_γ' hα] at h2
      have hsubm : 2 * Lattice.pair α (d.coroot γ) * d.metric γ γ = 2 * d.metric α (γ - γ') := by
        rw [metric_sub_right]; linarith
      rw [hdiff1, metric_smul_right] at hsubm
      have hb1' := d.metric_pair hβr α
      rw [hmet_β] at hb1'
      have hcomb : 2 * Lattice.pair α (d.coroot γ) * d.metric γ γ =
          (ε * Lattice.pair α (d.coroot β)) * d.metric γ γ := by
        calc 2 * Lattice.pair α (d.coroot γ) * d.metric γ γ
            = ε * (2 * d.metric α β) := by linarith only [hsubm]
          _ = ε * (Lattice.pair α (d.coroot β) * d.metric γ γ) := by rw [← hb1']
          _ = (ε * Lattice.pair α (d.coroot β)) * d.metric γ γ := by ring
      exact mul_right_cancel₀ hSpos.ne' hcomb
    -- Every `α ∈ R \ {β, -β}` is fixed by `qγ.u t * qγ'.u t`!
    have hother_fix : ∀ {α : F.P} (hα : α ∈ negatedRoots d), α ≠ β → α ≠ -β →
        ∀ t : K, localAd (qγ.u t * qγ'.u t) (fr.E α) = fr.E α := by
      intro α hα hneβ hnegβ t
      have hαs := ((mem_negatedRoots d).mp hα).1
      have hαw := ((mem_negatedRoots d).mp hα).2
      have hβs : β ∈ d.signedRoots := (d.mem_signedRoots β).mpr (Or.inl hβr)
      have h2p := h2pair hα
      have habs_β := pair_abs_le_three hs.support hnod hβs hαs hneβ hnegβ
      rw [signedCoroot_eq_pos hβr] at habs_β
      have hp0 : Lattice.pair α (d.coroot γ) = 0 := by
        by_contra hne0
        have hlo := (abs_le.mp habs_β).1; have hhi := (abs_le.mp habs_β).2
        have hαγ_pm : Lattice.pair α (d.coroot γ) = 1 ∨ Lattice.pair α (d.coroot γ) = -1 := by
          rcases hε with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h2p <;> omega
        have hαβ_eq : |Lattice.pair α (d.coroot β)| = 2 := by
          rcases hε with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases hαγ_pm with h' | h' <;>
            rw [h, h'] at h2p <;>
            (have : Lattice.pair α (d.coroot β) = 2 ∨ Lattice.pair α (d.coroot β) = -2 := by omega) <;>
            rcases this with hv | hv <;> rw [hv] <;> decide
        have hαγ_eq : |Lattice.pair α (d.coroot γ)| = 1 := by
          rcases hαγ_pm with h' | h' <;> rw [h'] <;> decide
        have hbd_β := pair_prod_le_three hs.support hnod hβs hαs hneβ hnegβ
        rw [signedCoroot_eq_pos hβr] at hbd_β
        have hβα_eq : |Lattice.pair β (signedCoroot d α)| = 1 := by
          have hmul3 : |Lattice.pair α (d.coroot β)| * |Lattice.pair β (signedCoroot d α)| ≤ 3 := by
            rw [← abs_mul, abs_of_nonneg hbd_β.1]; exact hbd_β.2
          have hne_ba : Lattice.pair β (signedCoroot d α) ≠ 0 := by
            have ha1 := d.metric_pair hβr α
            have ha2 := signedCoroot_metric_pair d hαs β
            rw [d.metric_symm β α] at ha2
            have hαpos := signedCoroot_metric_pos d hαs
            intro h0; rw [h0, zero_mul] at ha2; rw [hmet_β] at ha1
            have : Lattice.pair α (d.coroot β) = 0 :=
              (mul_eq_zero.mp (by linarith only [ha1, ha2])).resolve_right hSpos.ne'
            rw [this] at hαβ_eq; simp at hαβ_eq
          have hge1 := Int.one_le_abs hne_ba
          rw [hαβ_eq] at hmul3
          omega
        have hmetα : d.metric α α = 2 * d.metric γ γ := by
          have ha1 := d.metric_pair hβr α
          have ha2 := signedCoroot_metric_pair d hαs β
          rw [d.metric_symm β α] at ha2; rw [hmet_β] at ha1
          have h1 : |Lattice.pair α (d.coroot β)| * d.metric γ γ =
              |Lattice.pair β (signedCoroot d α)| * d.metric α α := by
            have := congrArg abs (show Lattice.pair α (d.coroot β) * d.metric γ γ =
              Lattice.pair β (signedCoroot d α) * d.metric α α by linarith)
            rw [abs_mul, abs_mul, abs_of_pos hSpos, abs_of_pos (signedCoroot_metric_pos d hαs)] at this
            exact this
          rw [hαβ_eq, hβα_eq] at h1; linarith
        -- Now `|⟨γ, α^∨⟩| * (2S) = |⟨α, γ^∨⟩| * S = S`, impossible since `2 ∤ 1`!
        have hg1 := d.metric_pair hγ α
        have hg2 := signedCoroot_metric_pair d hαs γ
        rw [d.metric_symm γ α, hmetα] at hg2
        have h2 : |Lattice.pair γ (signedCoroot d α)| * (2 * d.metric γ γ) =
            |Lattice.pair α (d.coroot γ)| * d.metric γ γ := by
          have := congrArg abs (show Lattice.pair γ (signedCoroot d α) * (2 * d.metric γ γ) =
            Lattice.pair α (d.coroot γ) * d.metric γ γ by linarith)
          rw [abs_mul, abs_mul (Lattice.pair α (d.coroot γ)),
            abs_of_pos (by omega : 0 < 2 * d.metric γ γ), abs_of_pos hSpos] at this
          exact this
        rw [hαγ_eq, one_mul] at h2
        have : 2 * |Lattice.pair γ (signedCoroot d α)| = 1 :=
          mul_right_cancel₀ hSpos.ne' (by linarith only [h2])
        omega
      have hnot_add : α + γ ∉ d.signedRoots := by
        intro hmem
        have hαγ0 : d.metric α γ = 0 := by
          have h1 := d.metric_pair hγ α; rw [hp0, zero_mul] at h1; omega
        have hmet_sum : d.metric (α + γ) (α + γ) = d.metric α α + d.metric γ γ := by
          rw [metric_add_left, metric_add_right, metric_add_right, d.metric_symm γ α, hαγ0]; omega
        have hmet_g : d.metric γ (α + γ) = d.metric γ γ := by
          rw [metric_add_right, d.metric_symm γ α, hαγ0]; omega
        have hp_g := signedCoroot_metric_pair d hmem γ
        rw [hmet_sum, hmet_g] at hp_g
        have hαpos := signedCoroot_metric_pos d hαs
        have hpair_1 : Lattice.pair γ (signedCoroot d (α + γ)) = 1 := by
          nlinarith only [hp_g, hSpos, hαpos]
        have hmetα : d.metric α α = d.metric γ γ := by rw [hpair_1, one_mul] at hp_g; omega
        have hwδ_mem := w0_mem_signedRoots p hs himp hmem
        have hwδ_eq : d.w₀ (α + γ) = -α + γ' := by rw [map_add, hαw]
        have hmet_αγ' : d.metric α γ' = 0 := by
          have h1' := signedCoroot_metric_pair d hγ's α
          have hp0' : Lattice.pair α (signedCoroot d γ') = 0 := by rw [hpair_α_γ' hα, hp0, neg_zero]
          change Lattice.pair α (signedCoroot d γ') * d.metric γ' γ' = 2 * d.metric α γ' at h1'
          rw [hp0', zero_mul] at h1'; omega
        have hmet_w : 2 * d.metric (α + γ) (d.w₀ (α + γ)) = -d.metric γ γ := by
          rw [hwδ_eq, metric_add_left, metric_add_right, metric_add_right, metric_neg_right,
            d.metric_symm γ (-α), d.metric_neg, hαγ0, hmet_αγ', hmetα]
          have hb1' : b = 1 := hb1
          rw [hb1', one_mul] at hmet_γγ'
          linarith only [hmet_γγ']
        have hp_w := signedCoroot_metric_pair d hwδ_mem (α + γ)
        rw [w0_metric_invariant p himp, hmet_sum, hmetα] at hp_w
        -- `⟨α+γ, w₀(α+γ)^∨⟩ * (2S) = -S`, impossible since `2 ∤ -1`!
        have : 2 * Lattice.pair (α + γ) (signedCoroot d (d.w₀ (α + γ))) = -1 :=
          mul_right_cancel₀ hSpos.ne' (by linarith only [hp_w, hmet_w])
        omega
      exact hfix_of_orth_and_not_add hα hp0 hnot_add t
    -- Show `localAd (fr.root β hβpos).n qγ.vector = qγ'.vector`!
    have hnβ_qγ : localAd (fr.root β hβpos).n qγ.vector = qγ'.vector := by
      set rβ := fr.root β hβpos
      set h := rβ.n * p.n
      have hcomm_n : Commute rβ.n p.n := by
        have hc := rootN_comm_n fr hstr hβR
        have hrn : rootN fr β hβR = rβ.n := by unfold rootN; rw [dite_eq_left hβpos]
        rwa [hrn] at hc
      have hh2 : h * h = 1 := by
        dsimp only [h]
        calc rβ.n * p.n * (rβ.n * p.n)
            = rβ.n * (p.n * rβ.n) * p.n := by simp only [mul_assoc]
          _ = rβ.n * (rβ.n * p.n) * p.n := by rw [hcomm_n.symm.eq]
          _ = (rβ.n * rβ.n) * (p.n * p.n) := by simp only [mul_assoc]
          _ = 1 := by rw [Root.n_sq, hn2, one_mul]
      have hh_wt : F.T.Weight γ (localAd h qγ.vector) := by
        dsimp only [h]
        rw [localAd_mul, hEγ'_eq]
        have hw1 := rβ.implements.adjoint qγ'.vector_weight
        have hpair_γ'_β : Lattice.pair γ' (d.coroot β) = -ε := by
          have h1 := signedCoroot_w0_pair p hs himp ((d.mem_signedRoots β).mpr (Or.inl hβr)) γ
          have hβw : d.w₀ β = -β := (mem_posNegatedRoots.mp hβpos).2
          rw [hβw, signedCoroot_neg hs.support ((d.mem_signedRoots β).mpr (Or.inl hβr)),
            signedCoroot_eq_pos hβr, pair_neg_right] at h1
          change -Lattice.pair γ' (d.coroot β) = ε at h1
          omega
        have href : d.rootReflection β γ' = γ := by
          rw [d.reflection_apply, hpair_γ'_β, neg_smul, sub_neg_eq_add, ← hdiff1]; abel
        change F.T.Weight (d.rootReflection β γ') _ at hw1
        rwa [href] at hw1
      obtain ⟨lam, hlam⟩ := hs.plus γ hγ _ hh_wt
      have hlam_sq : lam ^ 2 = 1 := by
        have h2 := congrArg (localAd h) hlam
        rw [← localAd_mul, hh2, localAd_one, map_smul, hlam, smul_smul, ← sq] at h2
        have h1 : (1 : K) • qγ.vector = lam ^ 2 • qγ.vector := by rw [one_smul]; exact h2
        exact (smul_left_injective K (hs.plus_nonzero hγ) h1).symm
      have hlam1 : lam = 1 := by
        apply frobenius_inj K 2
        change lam ^ 2 = 1 ^ 2
        rw [one_pow, hlam_sq]
      rw [hlam1, one_smul] at hlam
      have hfin := congrArg (localAd rβ.n) hlam
      dsimp only [h] at hfin
      rw [← localAd_mul, ← mul_assoc, Root.n_sq, one_mul, hEγ'_eq] at hfin
      exact hfin.symm
    have hnβ_qγ' : localAd (fr.root β hβpos).n qγ'.vector = qγ.vector := by
      rw [← hnβ_qγ, ← localAd_mul, Root.n_sq, localAd_one]
    -- Show `2γ - γ' ∉ Φ` and `2γ' - γ ∉ Φ` (via `⟨2γ' - γ, w₀(2γ' - γ)^∨⟩ = -1`!)
    have hnot_2γ'_γ : (2 : ℤ) • γ' - γ ∉ d.signedRoots := by
      intro hmem
      have hw_mem := w0_mem_signedRoots p hs himp hmem
      have hw_eq : d.w₀ ((2 : ℤ) • γ' - γ) = (2 : ℤ) • γ - γ' := by
        rw [map_sub, map_smul, show d.w₀ γ' = γ from hw γ]
      have hmet_δ : d.metric ((2 : ℤ) • γ' - γ) ((2 : ℤ) • γ' - γ) = 3 * d.metric γ γ := by
        simp only [d.metric_sub, metric_sub_right, d.metric_smul, metric_smul_right]
        rw [d.metric_symm γ' γ, hmet_γ']
        have hb1' : b = 1 := hb1
        rw [hb1', one_mul] at hmet_γγ'
        linarith only [hmet_γγ']
      have hmet_dw : 2 * d.metric ((2 : ℤ) • γ' - γ) (d.w₀ ((2 : ℤ) • γ' - γ)) = -3 * d.metric γ γ := by
        rw [hw_eq]
        simp only [d.metric_sub, metric_sub_right, d.metric_smul, metric_smul_right]
        rw [d.metric_symm γ' γ, hmet_γ']
        have hb1' : b = 1 := hb1
        rw [hb1', one_mul] at hmet_γγ'
        linarith only [hmet_γγ']
      have hp_w := signedCoroot_metric_pair d hw_mem ((2 : ℤ) • γ' - γ)
      rw [w0_metric_invariant p himp, hmet_δ] at hp_w
      have hpw_neg1 : Lattice.pair ((2 : ℤ) • γ' - γ) (signedCoroot d (d.w₀ ((2 : ℤ) • γ' - γ))) = -1 := by
        have h3 : 3 * Lattice.pair ((2 : ℤ) • γ' - γ) (signedCoroot d (d.w₀ ((2 : ℤ) • γ' - γ))) = -3 :=
          mul_right_cancel₀ hSpos.ne' (by linarith only [hp_w, hmet_dw])
        omega
      have hne1 : (2 : ℤ) • γ' - γ ≠ d.w₀ ((2 : ℤ) • γ' - γ) :=
        fun h => w0_no_fixed_root hs hrank hmem h.symm
      have hne2 : (2 : ℤ) • γ' - γ ≠ -(d.w₀ ((2 : ℤ) • γ' - γ)) := fun h => by
        rw [hw_eq] at h
        have : γ + γ' = 0 := by
          have := congrArg (· + ((2 : ℤ) • γ - γ')) h
          rw [neg_add_cancel] at this
          calc γ + γ' = (2 : ℤ) • γ' - γ + ((2 : ℤ) • γ - γ') := by rw [two_zsmul, two_zsmul]; abel
            _ = 0 := this
        exact hsum_ne0 this
      have hsum_in := add_mem_signedRoots_of_pair_neg p hs hnod hw_mem hmem hne1 hne2 (by omega)
      rw [hw_eq] at hsum_in
      have heq : (2 : ℤ) • γ' - γ + ((2 : ℤ) • γ - γ') = γ + γ' := by rw [two_zsmul, two_zsmul]; abel
      rw [heq] at hsum_in
      exact hsum_not hsum_in
    have hnot_2γ_γ' : (2 : ℤ) • γ - γ' ∉ d.signedRoots := by
      intro hmem
      have hw_mem := w0_mem_signedRoots p hs himp hmem
      rw [map_sub, map_smul, show d.w₀ γ' = γ from hw γ] at hw_mem
      exact hnot_2γ'_γ hw_mem
    -- Action on `β` and `-β` cancels `t • (qγ.vector + qγ'.vector)` from `dEta`!
    intro t
    have hpair_β_fix : localAd (qγ.u t * qγ'.u t) (fr.E β + fr.E (-β)) =
        fr.E β + fr.E (-β) + t • (qγ.vector + qγ'.vector) := by
      have hrootN_β : rootN fr β hβR = (fr.root β hβpos).n := by
        unfold rootN; rw [dite_eq_left hβpos]
      have hrootN_nβ : rootN fr (-β) (neg_mem_negatedRoots hβR) = (fr.root β hβpos).n := by
        have hnot : -β ∉ posNegatedRoots d := fun h =>
          hs.support.signed.asymmetric hβr (mem_posNegatedRoots.mp h).1
        unfold rootN; rw [dite_eq_right hnot]
        exact (fr.root_congr (neg_neg β) _ hβpos).2.2.1
      rw [map_add]
      rcases hε with ⟨hε1, hβγ1⟩ | ⟨hε1, hβγ1⟩
      · -- `ε = 1`: `β = γ - γ'`, `⟨β, γ^∨⟩ = 1`, `⟨-β, γ^∨⟩ = -1`
        have hβ_eq : β = γ - γ' := by rw [hdiff1, hε1, one_smul]
        have h1 := hact_pos1 hβR hβγ1 (by rw [signedCoroot_eq_pos hβr]; exact hε1)
          (by rw [hβ_eq]; have heq : γ - γ' + γ = (2 : ℤ) • γ - γ' := by rw [two_zsmul]; abel
              rw [heq]; exact hnot_2γ_γ')
          (by rw [hβ_eq]; have heq : γ - γ' - γ' = -((2 : ℤ) • γ' - γ) := by rw [two_zsmul]; abel
              rw [heq]; intro hm; exact hnot_2γ'_γ (by have h' := neg_mem_signedRoots hm; rwa [neg_neg] at h')) t
        have h2 := hact_neg1 (neg_mem_negatedRoots hβR)
          (by rw [neg_pair, hβγ1])
          (by rw [signedCoroot_neg hs.support ((d.mem_signedRoots β).mpr (Or.inl hβr)),
            signedCoroot_eq_pos hβr, pair_neg_right, show Lattice.pair γ (d.coroot β) = 1 from hε1])
          (by rw [hβ_eq]; have heq : -(γ - γ') - γ = -((2 : ℤ) • γ - γ') := by rw [two_zsmul]; abel
              rw [heq]; intro hm; exact hnot_2γ_γ' (by have h' := neg_mem_signedRoots hm; rwa [neg_neg] at h'))
          (by rw [hβ_eq]; have heq : -(γ - γ') + γ' = (2 : ℤ) • γ' - γ := by rw [two_zsmul]; abel
              rw [heq]; exact hnot_2γ'_γ) t
        rw [h1, h2, hrootN_β, hrootN_nβ, hnβ_qγ', hnβ_qγ, smul_add]; abel
      · -- `ε = -1`: `β = γ' - γ`, `⟨β, γ^∨⟩ = -1`, `⟨-β, γ^∨⟩ = 1`
        have hβ_eq : β = -(γ - γ') := by rw [hdiff1, hε1, neg_one_smul, neg_neg]
        have h1 := hact_neg1 hβR hβγ1 (by rw [signedCoroot_eq_pos hβr]; exact hε1)
          (by rw [hβ_eq]; have heq : -(γ - γ') - γ = -((2 : ℤ) • γ - γ') := by rw [two_zsmul]; abel
              rw [heq]; intro hm; exact hnot_2γ_γ' (by have h' := neg_mem_signedRoots hm; rwa [neg_neg] at h'))
          (by rw [hβ_eq]; have heq : -(γ - γ') + γ' = (2 : ℤ) • γ' - γ := by rw [two_zsmul]; abel
              rw [heq]; exact hnot_2γ'_γ) t
        have h2 := hact_pos1 (neg_mem_negatedRoots hβR)
          (by rw [neg_pair, hβγ1]; decide)
          (by rw [signedCoroot_neg hs.support ((d.mem_signedRoots β).mpr (Or.inl hβr)),
            signedCoroot_eq_pos hβr, pair_neg_right, show Lattice.pair γ (d.coroot β) = -1 from hε1]; decide)
          (by rw [hβ_eq, neg_neg]; have heq : γ - γ' + γ = (2 : ℤ) • γ - γ' := by rw [two_zsmul]; abel
              rw [heq]; exact hnot_2γ_γ')
          (by rw [hβ_eq, neg_neg]; have heq : γ - γ' - γ' = -((2 : ℤ) • γ' - γ) := by rw [two_zsmul]; abel
              rw [heq]; intro hm; exact hnot_2γ'_γ (by have h' := neg_mem_signedRoots hm; rwa [neg_neg] at h')) t
        rw [h1, h2, hrootN_β, hrootN_nβ, hnβ_qγ, hnβ_qγ', smul_add]; abel
    -- Combine `dEta` + `{β, -β}` + `RStar \ {β, -β}`!
    set Pβ : Finset F.P := {β, -β}
    set R_in := (RStar d).filter (fun α => α ∈ Pβ)
    set R_out := (RStar d).filter (fun α => α ∉ Pβ)
    have hne_β : β ≠ -β := fun h => hs.support.signed.asymmetric hβr (h ▸ hβr)
    have hRin : R_in = {β, -β} := by
      ext x
      simp only [R_in, Pβ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨hβ_in_RS, Or.inl rfl⟩; exact ⟨neg_mem_RStar hβ_in_RS, Or.inr rfl⟩⟩
    have hsplit : ∑ α ∈ RStar d, fr.E α = (fr.E β + fr.E (-β)) + ∑ α ∈ R_out, fr.E α := by
      rw [← Finset.sum_filter_add_sum_filter_not (RStar d) (fun α => α ∈ Pβ) fr.E,
        show (RStar d).filter (fun α => α ∈ Pβ) = R_in from rfl, hRin, Finset.sum_pair hne_β]
    have hRout_fix : localAd (qγ.u t * qγ'.u t) (∑ α ∈ R_out, fr.E α) = ∑ α ∈ R_out, fr.E α := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun α hαO => ?_
      obtain ⟨hαRS, hnotP⟩ := Finset.mem_filter.mp hαO
      simp only [Pβ, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotP
      exact hother_fix (mem_RStar.mp hαRS).1 hnotP.1 hnotP.2 t
    rw [SStar, hsplit, map_add, map_add, hdEta_act t, hdeg_odd, one_smul, hpair_β_fix, hRout_fix]
    set v := t • (qγ.vector + qγ'.vector)
    have hrew : (dEta p + v) + ((fr.E β + fr.E (-β) + v) + ∑ α ∈ R_out, fr.E α) =
        (dEta p + ((fr.E β + fr.E (-β)) + ∑ α ∈ R_out, fr.E α)) + (v + v) := by abel
    rw [hrew, lie_add_self, add_zero]

/-- **Main stabilizer containment `J_n ≤ J_{S_*}`**: every element `g ∈ G(K)` centralizing `p.n`
fixes `S_* = SStar fr` under `localAd`! Proved via `SubgroupDirections.translate` on `S_H * S_B`. -/
theorem stabilizer_n_le_stabilizer_SStar (red : G.Reductive) (hs : p.RootSpaces)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus) :
    ∀ g : G.Point K, g * p.n * g⁻¹ = p.n → localAd g (SStar fr) = SStar fr := by
  classical
  have hstr : p.Strong := hs.support.strong p
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  -- Define `J_n` and `H := J_n ∩ J_{S_*}` as subgroups of `G.Point K`
  let Jn : Subgroup (G.Point K) :=
    { carrier := {g | g * p.n * g⁻¹ = p.n}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change a * b * p.n * (a * b)⁻¹ = p.n
        calc a * b * p.n * (a * b)⁻¹
            = a * (b * p.n * b⁻¹) * a⁻¹ := by rw [mul_inv_rev]; simp only [mul_assoc]
          _ = a * p.n * a⁻¹ := by rw [hb]
          _ = p.n := ha
      inv_mem' := fun {a} ha => by
        change a⁻¹ * p.n * a⁻¹⁻¹ = p.n
        rw [inv_inv]
        have h1 := congrArg (fun x => a⁻¹ * x * a) ha
        simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h1.symm }
  let H : Subgroup (G.Point K) :=
    { carrier := {g | g ∈ Jn ∧ localAd g (SStar fr) = SStar fr}
      one_mem' := ⟨Jn.one_mem, localAd_one _⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨Jn.mul_mem ha.1 hb.1, by rw [localAd_mul, hb.2, ha.2]⟩
      inv_mem' := fun {a} ha =>
        ⟨Jn.inv_mem ha.1, by
          have h1 := congrArg (localAd a⁻¹) ha.2
          rw [← localAd_mul, inv_mul_cancel, localAd_one] at h1
          exact h1.symm⟩ }
  -- Step 1: `F.plus ∩ Jn ≤ H`
  have hB_inter : ∀ b : G.Point K, b ∈ F.plus → b ∈ Jn → b ∈ H := by
    intro b hbB hbJ
    have hconj_b : p.n⁻¹ * b * p.n = b := by
      have h1 : b * p.n = p.n * b := by
        have := congrArg (· * b) hbJ
        rwa [inv_mul_cancel_right] at this
      calc p.n⁻¹ * b * p.n = p.n⁻¹ * (p.n * b) := by rw [mul_assoc, ← h1]
        _ = b := inv_mul_cancel_left _ _
    have hb_minus : b ∈ F.minus := (hopp b).mp hbB |> fun hm => by rwa [hconj_b] at hm
    have hb_T : b ∈ F.T.τ.range := by rw [← F.opposite]; exact ⟨hbB, hb_minus⟩
    obtain ⟨t, rfl⟩ := hb_T
    refine ⟨hbJ, ?_⟩
    obtain ⟨u, hu, hch⟩ := himp t
    have hut : t = u := F.T.injective (hconj_b.symm.trans hu)
    subst hut
    have hchar1 : ∀ γ ∈ negatedRoots d, (character γ t : K) = 1 := by
      intro γ hγ
      have hγw := ((mem_negatedRoots d).mp hγ).2
      have hsq : (character γ t : K) ^ 2 = 1 := by
        have h1 : character γ t = (character γ t)⁻¹ := by
          have hchγ : character (d.w₀ γ) t = character γ t := hch γ
          rw [hγw, character_neg] at hchγ
          exact hchγ.symm
        calc (character γ t : K) ^ 2 = (character γ t : K) * (character γ t : K) := sq _
          _ = (character γ t : K) * (↑((character γ t)⁻¹) : K) := by nth_rw 2 [h1]
          _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      apply frobenius_inj K 2
      change (character γ t : K) ^ 2 = 1 ^ 2
      rw [one_pow, hsq]
    rw [SStar, map_add, dEta_weight_zero p t, character_zero, Units.val_one, one_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ hγRS => ?_
    have hγR := (mem_RStar.mp hγRS).1
    rw [fr.E_weight hγR t, hchar1 γ hγR, one_smul]
  -- Step 2: Parametric velocities inside `F.plus` cover all of `subgroupLie F.plus`
  have hvel_B : ∀ v ∈ subgroupLie F.plus, ParametricVelocity F.plus v := by
    intro v hv
    have hTB : F.T.τ.range ≤ F.plus := by rw [← F.opposite]; exact inf_le_left
    obtain ⟨S, w, hw_spec, hsum⟩ := F.T.ad_expansion_subgroup hTB hv
    have hterm : ∀ i ∈ S, ParametricVelocity F.plus (w i) := by
      intro i hi
      obtain ⟨hwt, hne, hmemB⟩ := hw_spec i hi
      by_cases hi0 : i = 0
      · subst hi0
        exact F.T.velocity hTB (hrank.central _ hwt)
      · have hi_pos : i ∈ d.roots := (d.positive i).mpr ⟨hi0, w i, hmemB, hne, hwt⟩
        obtain ⟨c, hc⟩ := hs.plus i hi_pos (w i) hwt
        rw [hc]
        exact (p.root i hi_pos).plus.velocity (fun x => ((p.root i hi_pos).positive x).1) c
    obtain ⟨U, hU_par, hU_sub, hU_along⟩ := ParametricVelocity.sum S hterm
    refine ⟨U, hU_par, hU_sub, fun c => ?_⟩
    rw [← hsum, Finset.smul_sum]
    exact hU_along (fun _ => c)
  -- Step 3: Parametric velocities inside `H` for `α ∈ R⁺` (`Root.q`) and `γ ∈ d.roots \ R⁺` (`qγ * qγ'`)
  have hvel_H_R : ∀ α (hα : α ∈ posNegatedRoots d),
      ParametricVelocity H (localAd ((fr.root α hα).plus.u 1) (fr.E (-α))) := by
    intro α hα
    set r := fr.root α hα
    have hαr := (mem_posNegatedRoots.mp hα).1
    have hEnα : fr.E (-α) = r.minus.vector := fr.E_neg_pos hs.support hα
    refine ⟨Set.range (Root.q r), ?_, ?_, fun c => ?_⟩
    · -- `Set.range (Root.q r)` is `Parametrized` via `base (r.plus.u 1) * r.minus.path * base (r.plus.u 1)`
      let qpath : G.Point K[X] :=
        base K[X] (r.plus.u 1) * r.minus.path * base K[X] (r.plus.u 1)
      refine ⟨K[X], inferInstance, inferInstance, inferInstance, qpath, fun g => ⟨?_, ?_⟩⟩
      · rintro ⟨t, rfl⟩
        refine ⟨Arc.atScalar K t, ?_⟩
        simp only [qpath, map_mul, extend_base]
        change base K (r.plus.u 1) * Point.specializeAt t r.minus.path *
          base K (r.plus.u 1) = Root.q r t
        have hbase : base K (r.plus.u 1) = r.plus.u 1 := by
          ext u; exact Algebra.algebraMap_self_apply _
        rw [hbase, r.minus.path_at]; rfl
      · rintro ⟨f, rfl⟩
        set t0 : K := f X
        have hf : f = Arc.atScalar K t0 := by
          apply Polynomial.algHom_ext
          rw [Arc.atScalar_eval, eval_X, Algebra.algebraMap_self_apply]
        refine ⟨t0, ?_⟩
        rw [hf]
        simp only [qpath, map_mul, extend_base]
        change Root.q r t0 = base K (r.plus.u 1) * Point.specializeAt t0 r.minus.path *
          base K (r.plus.u 1)
        have hbase : base K (r.plus.u 1) = r.plus.u 1 := by
          ext u; exact Algebra.algebraMap_self_apply _
        rw [hbase, r.minus.path_at]; rfl
    · rintro _ ⟨t, rfl⟩
      refine ⟨?_, localAd_q_SStar fr red hs hnod hrank hex hw hα t⟩
      change Root.q r t * p.n * (Root.q r t)⁻¹ = p.n
      have hcomm := (fr.compat α hα).q_comm hn2 hαr t
      have hinv := Root.q_inv r t
      rw [hinv]
      calc Root.q r t * p.n * Root.q r t
          = (p.n * p.n) * Root.q r t * p.n * Root.q r t := by rw [hn2, one_mul]
        _ = p.n * (p.n * Root.q r t * p.n) * Root.q r t := by simp only [mul_assoc]
        _ = p.n * (Root.q r t * Root.q r t) := by rw [hcomm, mul_assoc]
        _ = p.n := by nth_rw 1 [← hinv]; rw [inv_mul_cancel, mul_one]
    · -- Velocity of `t ↦ Root.q r (c * t)` is `c • localAd (r.plus.u 1) r.minus.vector`
      have hv1 := (HasVelocity.parameter r.minus c).conj (r.plus.u 1)
      rw [r.plus.involution, map_smul, ← hEnα] at hv1
      exact ⟨_, hv1, fun t => ⟨c * t, rfl⟩⟩
  have hvel_H_exch : ∀ γ (hγ : γ ∈ d.roots) (hnotR : d.w₀ γ ≠ -γ),
      let qγ := (p.root γ hγ).plus
      let qγ' := Parameter.conjBy qγ p.n d.w₀.toLinearMap himp hn2 rfl
      ParametricVelocity H (qγ.vector + qγ'.vector) := by
    intro γ hγ hnotR qγ qγ'
    have hex_res := localAd_exchanged_SStar fr hs hnod hrank hex hw himp hγ hnotR
    refine ⟨Set.range (fun t => qγ.u t * qγ'.u t), ?_, ?_, fun c => ?_⟩
    · refine ⟨K[X], inferInstance, inferInstance, inferInstance, qγ.path * qγ'.path, fun g => ⟨?_, ?_⟩⟩
      · rintro ⟨t, rfl⟩
        refine ⟨Arc.atScalar K t, ?_⟩
        rw [map_mul]
        change Point.specializeAt t qγ.path * Point.specializeAt t qγ'.path = _
        rw [qγ.path_at, qγ'.path_at]
      · rintro ⟨f, rfl⟩
        set t0 : K := f X
        have hf : f = Arc.atScalar K t0 := by
          apply Polynomial.algHom_ext
          rw [Arc.atScalar_eval, eval_X, Algebra.algebraMap_self_apply]
        refine ⟨t0, ?_⟩
        rw [hf, map_mul]
        change _ = Point.specializeAt t0 qγ.path * Point.specializeAt t0 qγ'.path
        rw [qγ.path_at, qγ'.path_at]
    · rintro _ ⟨t, rfl⟩
      refine ⟨?_, hex_res.2.2 t⟩
      change (qγ.u t * qγ'.u t) * p.n * (qγ.u t * qγ'.u t)⁻¹ = p.n
      have hinv : (qγ.u t * qγ'.u t)⁻¹ = qγ.u t * qγ'.u t := by
        rw [mul_inv_rev, qγ.involution, qγ'.involution, (hex_res.1 t t).symm.eq]
      rw [hinv]
      calc (qγ.u t * qγ'.u t) * p.n * (qγ.u t * qγ'.u t)
          = (p.n * p.n) * (qγ.u t * qγ'.u t) * p.n * (qγ.u t * qγ'.u t) := by rw [hn2, one_mul]
        _ = p.n * (p.n * (qγ.u t * qγ'.u t) * p.n) * (qγ.u t * qγ'.u t) := by simp only [mul_assoc]
        _ = p.n * ((qγ.u t * qγ'.u t) * (qγ.u t * qγ'.u t)) := by rw [hex_res.2.1 t, mul_assoc]
        _ = p.n := by nth_rw 1 [← hinv]; rw [inv_mul_cancel, mul_one]
    · have hv := (HasVelocity.parameter qγ c).mul (HasVelocity.parameter qγ' c)
      rw [← smul_add] at hv
      exact ⟨_, hv, fun t => ⟨c * t, rfl⟩⟩
  -- Step 4: Build `S_H ⊆ H` and `S_B ⊆ F.plus` so `S := S_H * S_B` satisfies `SubgroupDirections ⊤ S`!
  let := G.finite_lie
  let bB := Module.finBasis K (subgroupLie F.plus)
  obtain ⟨SB, hSB_par, hSB_sub, hSB_along⟩ :=
    ParametricVelocity.sum (v := fun i => (bB i).val) Finset.univ (fun i _ => hvel_B _ (bB i).property)
  -- Collect all `H`-velocities indexed by `d.roots.attach`!
  let vH (i : d.roots) : G.lie :=
    if h : i.val ∈ posNegatedRoots d then
      localAd ((fr.root i.val h).plus.u 1) (fr.E (-i.val))
    else
      let qγ := (p.root i.val i.property).plus
      let qγ' := Parameter.conjBy qγ p.n d.w₀.toLinearMap himp hn2 rfl
      qγ.vector + qγ'.vector
  have hvH_vel : ∀ i ∈ (Finset.univ : Finset d.roots), ParametricVelocity H (vH i) := by
    intro i _
    dsimp only [vH]
    split_ifs with h
    · exact hvel_H_R i.val h
    · have hnotR : d.w₀ i.val ≠ -i.val := fun hw' => h (mem_posNegatedRoots.mpr ⟨i.property, hw'⟩)
      exact hvel_H_exch i.val i.property hnotR
  obtain ⟨SH, hSH_par, hSH_sub, hSH_along⟩ := ParametricVelocity.sum Finset.univ hvH_vel
  -- Verify `SubgroupDirections ⊤ (SH * SB)`: every `x ∈ G.lie` lies in `Span(vH) + subgroupLie F.plus`!
  have hdir : SubgroupDirections ⊤ (SH * SB) := by
    refine ⟨fun _ _ => Subgroup.mem_top _, fun x _ => ?_⟩
    -- Prove every weight vector `w` lies in `M := Submodule.span K (Set.range vH) ⊔ subgroupLie F.plus`!
    have hT_sub_B : subgroupLie F.T.τ.range ≤ subgroupLie F.plus :=
      fun v hv a ha => hv a (fun g hg => ha g (by rw [← F.opposite] at hg; exact hg.1))
    let M : Submodule K G.lie := Submodule.span K (Set.range vH) ⊔ subgroupLie F.plus
    have hM_all : ∀ y : G.lie, y ∈ M := by
      intro y
      obtain ⟨S, w, hw_spec, hsum⟩ := F.T.ad_expansion y
      rw [← hsum]
      refine Submodule.sum_mem M fun a ha => ?_
      obtain ⟨hwt, hne⟩ := hw_spec a ha
      by_cases ha0 : a = 0
      · subst ha0
        exact Submodule.mem_sup_right (hT_sub_B (hrank.central _ hwt))
      · rcases hs.support a ha0 (w a) hne hwt with hap | han
        · obtain ⟨c, hc⟩ := hs.plus a hap (w a) hwt
          rw [hc]
          exact Submodule.mem_sup_right ((subgroupLie F.plus).smul_mem c
            ((p.root a hap).plus.vector_in fun t => ((p.root a hap).positive t).1))
        · -- `a = -α` with `α := -a ∈ d.roots`!
          set α := -a
          have ha_eq : a = -α := (neg_neg a).symm
          by_cases hαR : α ∈ posNegatedRoots d
          · -- `vH ⟨α, han⟩ = localAd (r.plus.u 1) r.minus.vector = r.minus.vector + r.corootTangent + r.plus.vector`!
            set r := fr.root α hαR
            have hvH_eq : vH ⟨α, han⟩ = localAd (r.plus.u 1) r.minus.vector := by
              dsimp only [vH]
              rw [dite_eq_left hαR, fr.E_neg_pos hs.support hαR]
            -- Express `localAd (r.plus.u 1) r.minus.vector - r.minus.vector ∈ subgroupLie F.plus`!
            have hdiff_in_B : localAd (r.plus.u 1) r.minus.vector + r.minus.vector ∈ subgroupLie F.plus := by
              have hhi : ∀ n : ℕ, 2 < n → r.plus.term r.minus.vector n = 0 := fun n hn => by
                have hwt' := r.plus.term_weight r.minus.vector_weight n
                have heq : -α + (n : ℤ) • α = ((n - 1 : ℕ) : ℤ) • α := by
                  have hsub : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
                  rw [← hsub, sub_smul, one_smul, sub_eq_add_neg, add_comm]
                rw [heq] at hwt'
                exact hs.support.multiple hnod han (n - 1) (by omega) _ hwt'
              rw [parameter_expansion_exact r.plus r.minus.vector 2 hhi 1,
                Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
                pow_zero, one_smul, pow_one, one_smul, one_pow, one_smul,
                r.plus.term_zero, r.plus.term_one, r.coroot_bracket han]
              have hcancel : r.minus.vector + r.corootTangent + r.plus.term r.minus.vector 2 +
                  r.minus.vector = r.corootTangent + r.plus.term r.minus.vector 2 := by
                have : r.minus.vector + r.corootTangent + r.plus.term r.minus.vector 2 +
                    r.minus.vector = (r.minus.vector + r.minus.vector) +
                    (r.corootTangent + r.plus.term r.minus.vector 2) := by abel
                rw [this, lie_add_self, zero_add]
              rw [hcancel]
              refine (subgroupLie F.plus).add_mem (hT_sub_B r.coroot_mem) ?_
              have hwt2 : F.T.Weight α (r.plus.term r.minus.vector 2) := by
                have h := r.plus.term_weight r.minus.vector_weight 2
                have heq : -α + ((2 : ℕ) : ℤ) • α = α := by rw [Nat.cast_ofNat, two_smul]; abel
                rwa [heq] at h
              obtain ⟨c', hc'⟩ := hs.plus α han _ hwt2
              rw [hc']
              exact (subgroupLie F.plus).smul_mem c'
                ((p.root α han).plus.vector_in fun t => ((p.root α han).positive t).1)
            have hrmin_in : r.minus.vector ∈ M := by
              have heq : r.minus.vector = vH ⟨α, han⟩ + (localAd (r.plus.u 1) r.minus.vector + r.minus.vector) := by
                rw [hvH_eq, ← add_assoc, lie_add_self, zero_add]
              rw [heq]
              exact M.add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨α, han⟩, rfl⟩))
                (Submodule.mem_sup_right hdiff_in_B)
            have hrm_ne : r.minus.vector ≠ 0 := r.minus_vector hs.support hnod han
            have hrm_wt : F.T.Weight a r.minus.vector := fun t => by
              rw [r.minus.vector_weight t]
              have hch : character (-α) t = character a t :=
                congrArg (fun x => character x t) ha_eq.symm
              change (character (-α) t : K) • r.minus.vector = (character a t : K) • r.minus.vector
              rw [hch]
            obtain ⟨c, hc⟩ := hrank.spans ha0 hrm_wt hrm_ne hwt
            rw [hc]
            exact M.smul_mem c hrmin_in
          · -- `α ∉ R⁺`: let `γ := -d.w₀ α ∈ d.roots \ R⁺`, then `d.w₀ γ = -α = a`!
            have hopp := w0_opposes hs hrank
            set γ := -d.w₀ α
            have hγ : γ ∈ d.roots := hopp α han
            have hγ_w0 : d.w₀ γ = a := by rw [show γ = -d.w₀ α from rfl, map_neg, hw α, ha_eq]
            have hγ_notR : γ ∉ posNegatedRoots d := fun h => by
              have h1 := (mem_posNegatedRoots.mp h).2
              rw [hγ_w0, show γ = -d.w₀ α from rfl, neg_neg] at h1
              exact hαR (mem_posNegatedRoots.mpr ⟨han, h1.symm.trans ha_eq⟩)
            let qγ := (p.root γ hγ).plus
            let qγ' := Parameter.conjBy qγ p.n d.w₀.toLinearMap himp hn2 rfl
            have hvH_eq : vH ⟨γ, hγ⟩ = qγ.vector + qγ'.vector := by
              dsimp only [vH]; rw [dite_eq_right hγ_notR]
            have hqγ_in_B : qγ.vector ∈ subgroupLie F.plus :=
              qγ.vector_in fun t => ((p.root γ hγ).positive t).1
            have hqγ'_in_M : qγ'.vector ∈ M := by
              have heq : qγ'.vector = vH ⟨γ, hγ⟩ + qγ.vector := by
                rw [hvH_eq, add_comm qγ.vector, add_assoc, lie_add_self, add_zero]
              rw [heq]
              exact M.add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩))
                (Submodule.mem_sup_right hqγ_in_B)
            have hqγ'_ne : qγ'.vector ≠ 0 := by
              have hconj : localAd p.n qγ.vector = qγ'.vector :=
                localAd_parameter_vector_inv hn2 (fun _ => rfl)
              rw [← hconj]
              exact (localAdEquiv p.n).map_ne_zero_iff.mpr (hs.plus_nonzero hγ)
            have hqγ'_wt : F.T.Weight a qγ'.vector := hγ_w0 ▸ qγ'.vector_weight
            obtain ⟨c, hc⟩ := hrank.spans ha0 hqγ'_wt hqγ'_ne hwt
            rw [hc]
            exact M.smul_mem c hqγ'_in_M
    -- Express `x ∈ M` as `u + w` with `u ∈ span(vH)` and `w ∈ subgroupLie F.plus`!
    obtain ⟨u, hu, w, hwB, rfl⟩ := Submodule.mem_sup.mp (hM_all x)
    have hu_along : Along SH u := by
      have hspan : Submodule.span K (Set.range vH) =
          Submodule.span K (vH '' ((Finset.univ : Finset d.roots) : Set d.roots)) := by
        congr 1; ext z; simp
      rw [hspan, Finsupp.mem_span_image_iff_linearCombination] at hu
      obtain ⟨c, _, rfl⟩ := hu
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_fintype c (fun i a => a • vH i) (fun _ => zero_smul _ _)]
      exact hSH_along (fun i => c i)
    have hw_along : Along SB w := by
      have he := congrArg (subgroupLie F.plus).subtype (bB.sum_repr ⟨w, hwB⟩)
      rw [map_sum] at he
      simp only [map_smul, Submodule.subtype_apply] at he
      rw [← he]
      exact hSB_along _
    obtain ⟨f, hf, hf'⟩ := hu_along
    obtain ⟨g, hg, hg'⟩ := hw_along
    exact ⟨_, hf.mul hg, fun t => ⟨_, hf' t, _, hg' t, rfl⟩⟩
  -- Step 5: Apply `SubgroupDirections.translate` on `⊤` (connected by `red.connected K`)!
  intro g hg
  have hgJn : g ∈ Jn := hg
  have hconn : G.Connected ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) := by
    simpa only [Subgroup.coe_top] using red.connected K
  obtain ⟨x, hx, y, hy, hxy⟩ := hdir.translate hconn (hSH_par.mul hSB_par) (Subgroup.mem_top g)
  obtain ⟨h₁, hh₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨h₂, hh₂, b₂, hb₂, rfl⟩ := hy
  have hh₁H : h₁ ∈ H := hSH_sub hh₁
  have hh₂H : h₂ ∈ H := hSH_sub hh₂
  have hb₁B : b₁ ∈ F.plus := hSB_sub hb₁
  have hb₂B : b₂ ∈ F.plus := hSB_sub hb₂
  -- `h₂⁻¹ * g⁻¹ * h₁ = b₂ * b₁⁻¹ ∈ F.plus ∩ Jn ≤ H`!
  have hkey : h₂⁻¹ * g⁻¹ * h₁ = b₂ * b₁⁻¹ := by
    have h1 := congrArg (fun u => h₂⁻¹ * g⁻¹ * u * b₁⁻¹) hxy
    simp only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] at h1
    simpa only [mul_assoc] using h1
  have hkey_H : h₂⁻¹ * g⁻¹ * h₁ ∈ H :=
    hB_inter _ (hkey ▸ F.plus.mul_mem hb₂B (F.plus.inv_mem hb₁B))
      (Jn.mul_mem (Jn.mul_mem (Jn.inv_mem hh₂H.1) (Jn.inv_mem hgJn)) hh₁H.1)
  have hginv_H : g⁻¹ ∈ H := by
    have heq : g⁻¹ = h₂ * (h₂⁻¹ * g⁻¹ * h₁) * h₁⁻¹ := by
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    rw [heq]
    exact H.mul_mem (H.mul_mem hh₂H hkey_H) (H.inv_mem hh₁H)
  have hgH : g ∈ H := by
    have h1 := H.inv_mem hginv_H
    rwa [inv_inv] at h1
  exact hgH.2

end ExchangedPairs

/-! ### Part 2: `localAd (p.upperProduct 1) (SStar fr) = X + X_4` (`eq:fixed-curve`) -/

section UpperAction

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {p : d.RootGroups} (fr : NCompatFrame p)

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- Conjugation by `p.upperProduct 1` carries `Root.q (p.member i) t` to `(p.member i).minus.u t`. -/
theorem upper_conj_q (hstr : p.Strong) (i : d.cascade) (t : K) :
    p.upperProduct 1 * Root.q (p.member i) t * (p.upperProduct 1)⁻¹ = (p.member i).minus.u t := by
  have hcomm_p : Commute (p.upperProduct 1) ((p.member i).plus.u 1) :=
    OrderedProduct.commute (fun j _ => by
      by_cases hij : j = i
      · subst hij; exact Commute.refl _
      · exact hstr.pp i j (Ne.symm hij) 1 1) |>.symm
  -- Write `u * (p.member i).plus.u 1` as commuting with `(p.member i).minus.u t`!
  have hcomm_rest : Commute (p.upperProduct 1 * (p.member i).plus.u 1) ((p.member i).minus.u t) := by
    have hsplit : ∀ (l : List d.cascade), l.Nodup → i ∈ l →
        (l.map fun j => (p.member j).plus.u 1).prod * (p.member i).plus.u 1 =
          ((l.erase i).map fun j => (p.member j).plus.u 1).prod := by
      intro l
      induction l with
      | nil => intro _ hi; exact (List.not_mem_nil hi).elim
      | cons j l ih =>
        intro hnd hi
        obtain ⟨hj_not, hl_nd⟩ := List.nodup_cons.mp hnd
        by_cases hji : j = i
        · subst hji
          rw [List.erase_cons_head, List.map_cons, List.prod_cons]
          have hcl : Commute ((p.member j).plus.u 1) ((l.map fun k => (p.member k).plus.u 1).prod) :=
            OrderedProduct.commute (fun k hk => hstr.pp j k (fun h => hj_not (h ▸ hk)) 1 1)
          have hsq : (p.member j).plus.u 1 * (p.member j).plus.u 1 = 1 := by
            rw [← (p.member j).plus.add, CharTwo.add_self_eq_zero, (p.member j).plus.zero]
          calc (p.member j).plus.u 1 * (l.map fun k => (p.member k).plus.u 1).prod * (p.member j).plus.u 1
              = (p.member j).plus.u 1 * ((p.member j).plus.u 1 * (l.map fun k => (p.member k).plus.u 1).prod) := by
                rw [mul_assoc, hcl.symm.eq]
            _ = (l.map fun k => (p.member k).plus.u 1).prod := by rw [← mul_assoc, hsq, one_mul]
        · have hi' : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
          rw [List.erase_cons_tail (by simp [hji]), List.map_cons, List.prod_cons,
            List.map_cons, List.prod_cons, mul_assoc, ih hl_nd hi']
    have hi_mem : i ∈ d.order := by
      have : i ∈ d.order.toFinset := by rw [d.order_finset]; exact Finset.mem_univ i
      exact List.mem_toFinset.mp this
    rw [RootGroups.upperProduct, hsplit d.order (d.ordered_nodup d.ordered) hi_mem]
    have hcomm_l : Commute ((p.member i).minus.u t) (((d.order.erase i).map fun j => (p.member j).plus.u 1).prod) :=
      OrderedProduct.commute (fun j hj => by
        have hne : j ≠ i := (List.Nodup.not_mem_erase (d.ordered_nodup d.ordered)) ∘ (· ▸ hj) |> fun f =>
          fun h => f h
        exact (hstr.pm j i hne 1 t).symm)
    exact hcomm_l.symm
  have hinv_u : (p.upperProduct 1)⁻¹ = p.upperProduct 1 := hstr.upper_inv 1
  have hsq_u : p.upperProduct 1 * p.upperProduct 1 = 1 := by
    nth_rw 1 [← hinv_u]; exact inv_mul_cancel _
  have hsq_i : (p.member i).plus.u 1 * (p.member i).plus.u 1 = 1 := by
    rw [← (p.member i).plus.add, CharTwo.add_self_eq_zero, (p.member i).plus.zero]
  rw [hinv_u, Root.q]
  calc p.upperProduct 1 * ((p.member i).plus.u 1 * (p.member i).minus.u t * (p.member i).plus.u 1) *
        p.upperProduct 1
      = (p.upperProduct 1 * (p.member i).plus.u 1) * (p.member i).minus.u t *
          ((p.member i).plus.u 1 * p.upperProduct 1) := by simp only [mul_assoc]
    _ = (p.member i).minus.u t * (p.upperProduct 1 * (p.member i).plus.u 1) *
          (p.upperProduct 1 * (p.member i).plus.u 1) := by rw [hcomm_rest.eq, hcomm_p.symm.eq]
    _ = (p.member i).minus.u t * ((p.upperProduct 1 * p.upperProduct 1) *
          ((p.member i).plus.u 1 * (p.member i).plus.u 1)) := by
        simp only [mul_assoc]
        rw [← mul_assoc ((p.member i).plus.u 1) (p.upperProduct 1), hcomm_p.symm.eq, mul_assoc]
    _ = (p.member i).minus.u t := by rw [hsq_u, hsq_i, mul_one, mul_one]

omit [Algebra.FiniteType K A] in
/-- Linearity and polynomial extraction helpers for `Parameter.term`. -/
theorem parameter_term_add {a : F.P} (q : F.Parameter a) (x y : G.lie) (n : ℕ) :
    q.term (x + y) n = q.term x n + q.term y n := by
  apply Subtype.ext; apply Dual.ext; intro u
  rw [q.term_apply]
  change (q.series (x + y) u).coeff n = (q.series x u).coeff n + (q.series y u).coeff n
  rw [← coeff_add]
  exact congrArg (fun poly : K[X] => poly.coeff n) (Polynomial.funext fun t => by
    rw [eval_add, q.series_eval, q.series_eval, q.series_eval, map_add]; rfl)

omit [Algebra.FiniteType K A] in
theorem parameter_term_smul {a : F.P} (q : F.Parameter a) (c : K) (x : G.lie) (n : ℕ) :
    q.term (c • x) n = c • q.term x n := by
  apply Subtype.ext; apply Dual.ext; intro u
  rw [q.term_apply]
  change (q.series (c • x) u).coeff n = c * (q.series x u).coeff n
  rw [← coeff_C_mul]
  exact congrArg (fun poly : K[X] => poly.coeff n) (Polynomial.funext fun t => by
    rw [eval_mul, eval_C, q.series_eval, q.series_eval, map_smul]; rfl)

omit [Algebra.FiniteType K A] in
theorem parameter_term_zero_vec {a : F.P} (q : F.Parameter a) (n : ℕ) :
    q.term 0 n = 0 := by
  have h := parameter_term_smul q (0 : K) 0 n
  simpa only [zero_smul] using h

omit [Algebra.FiniteType K A] in
theorem parameter_term_sum {ι : Type} {a : F.P} (q : F.Parameter a) (s : Finset ι)
    (f : ι → G.lie) (n : ℕ) :
    q.term (∑ i ∈ s, f i) n = ∑ i ∈ s, q.term (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, parameter_term_zero_vec]
  | @insert j s hj ih => simp only [Finset.sum_insert hj, parameter_term_add, ih]

omit [Algebra.FiniteType K A] in
theorem parameter_terms_zero_of_fixed {a : F.P} (q : F.Parameter a) {v : G.lie}
    (hfix : ∀ t : K, localAd (q.u t) v = v) {n : ℕ} (hn : 0 < n) :
    q.term v n = 0 := by
  apply Subtype.ext; apply Dual.ext; intro u
  rw [q.term_apply]
  have hpoly : q.series v u = C (v.val.lin u) := by
    apply Polynomial.funext; intro t
    rw [q.series_eval, eval_C, hfix t]
  rw [hpoly, coeff_C, ite_eq_right (Nat.ne_of_gt hn)]
  rfl

omit [Algebra.FiniteType K A] in
theorem parameter_term_of_poly3 {a : F.P} (q : F.Parameter a) {v c₀ c₁ c₂ c₃ : G.lie}
    (hexp : ∀ t : K, localAd (q.u t) v = c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃) :
    q.term v 1 = c₁ ∧ q.term v 2 = c₂ ∧ q.term v 3 = c₃ := by
  have hpoly : ∀ u : A, q.series v u =
      C (c₀.val.lin u) + C (c₁.val.lin u) * X + C (c₂.val.lin u) * X ^ 2 +
        C (c₃.val.lin u) * X ^ 3 := fun u => by
    apply Polynomial.funext; intro t
    rw [q.series_eval, hexp t]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    change c₀.val.lin u + t * c₁.val.lin u + t ^ 2 * c₂.val.lin u + t ^ 3 * c₃.val.lin u = _
    ring
  refine ⟨?_, ?_, ?_⟩ <;> (apply Subtype.ext; apply Dual.ext; intro u; rw [q.term_apply, hpoly u])
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]

theorem parameter_term_weightProj {a : F.P} (q : F.Parameter a) (c : F.P) (v : G.lie) (n : ℕ) :
    d.weightProj c (q.term v n) = q.term (d.weightProj (c - (n : ℤ) • a) v) n := by
  have hdecomp := d.adSplit.sum_proj v
  nth_rw 1 [← hdecomp]
  rw [parameter_term_sum, map_sum]
  set S := d.adSplit.support v
  have hterm : ∀ b ∈ S,
      d.weightProj c (q.term (d.adSplit.proj b v) n) =
        if b = c - (n : ℤ) • a then q.term (d.adSplit.proj b v) n else 0 := fun b _ => by
    have hwt := q.term_weight (d.adEig.mp (d.adSplit.weight_proj b v)) n
    by_cases hbc : b = c - (n : ℤ) • a
    · rw [ite_eq_left hbc]
      have hbc' : b + (n : ℤ) • a = c := by rw [hbc, sub_add_cancel]
      exact d.weightProj_same (hbc' ▸ hwt)
    · rw [ite_eq_right hbc]
      have hne : c ≠ b + (n : ℤ) • a := fun h => hbc (by rw [h, add_sub_cancel_right])
      exact d.weightProj_other hne hwt
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : c - (n : ℤ) • a ∈ S
  · rw [ite_eq_left hmem]; rfl
  · rw [ite_eq_right hmem]
    have hzero : d.weightProj (c - (n : ℤ) • a) v = 0 := by
      rw [← hdecomp, map_sum]
      refine Finset.sum_eq_zero fun b hb =>
        d.weightProj_other (fun h => hmem (h ▸ hb)) (d.adEig.mp (d.adSplit.weight_proj b v))
    rw [hzero, parameter_term_zero_vec]

omit [Algebra.FiniteType K A] in
theorem localAd_rootN_term {α : F.P} (r : d.Root α) (hα : α ∈ d.roots) (x : G.lie) (n : ℕ) :
    localAd r.n (r.plus.term x n) = r.minus.term (localAd r.n x) n := by
  apply Subtype.ext; apply Dual.ext; intro u
  change (r.plus.term x n).val.lin ((conjugate r.n⁻¹).pull u) = (r.minus.term (localAd r.n x) n).val.lin u
  rw [r.plus.term_apply, r.minus.term_apply]
  exact congrArg (fun poly : K[X] => poly.coeff n) (Polynomial.funext fun t => by
    rw [r.plus.series_eval, r.minus.series_eval]
    change (localAd r.n (localAd (r.plus.u t) x)).val.lin u = (localAd (r.minus.u t) (localAd r.n x)).val.lin u
    rw [← localAd_mul, ← localAd_mul]
    have hconj : r.n * r.plus.u t = r.minus.u t * r.n := by
      calc r.n * r.plus.u t = (r.n * r.plus.u t * r.n) * r.n := by rw [mul_assoc, Root.n_sq, mul_one]
        _ = r.minus.u t * r.n := by rw [Root.n_conj_plus r hα t]
    rw [hconj])

theorem root_plus_term_two_minus (hs : d.RootSupport) (hnod : d.NoDouble) (hrank : d.RootRank)
    {α : F.P} (r : d.Root α) (hα : α ∈ d.roots) :
    r.plus.term r.minus.vector 2 = r.plus.vector ∧
      r.minus.term r.plus.vector 2 = r.minus.vector := by
  have hhi : ∀ n : ℕ, 2 < n → r.plus.term r.minus.vector n = 0 := fun n hn => by
    have hwt := r.plus.term_weight r.minus.vector_weight n
    have heq : -α + (n : ℤ) • α = ((n - 1 : ℕ) : ℤ) • α := by
      have h1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
      rw [← h1, sub_smul, one_smul, sub_eq_add_neg, add_comm]
    rw [heq] at hwt
    exact hs.multiple hnod hα (n - 1) (by omega) _ hwt
  have hwt2 : F.T.Weight α (r.plus.term r.minus.vector 2) := by
    have h := r.plus.term_weight r.minus.vector_weight 2
    have heq : -α + ((2 : ℕ) : ℤ) • α = α := by rw [Nat.cast_ofNat, two_zsmul]; abel
    rwa [heq] at h
  obtain ⟨c, hc⟩ := hrank.spans ((d.positive α).mp hα).1 r.plus.vector_weight
    (r.plus_vector hs hnod hα) hwt2
  have hexp1 : localAd (r.plus.u 1) r.minus.vector =
      r.minus.vector + r.corootTangent + c • r.plus.vector := by
    rw [parameter_expansion_exact r.plus r.minus.vector 2 hhi 1,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, one_smul, pow_one, one_smul, one_pow, one_smul,
      r.plus.term_zero, r.plus.term_one, r.coroot_bracket hα, hc]
  -- Apply `localAd (r.minus.u 1)` and project to weight `α`!
  have hrm_rp : r.minus.u 1 * r.plus.u 1 = r.plus.u 1 * r.n := by
    rw [r.gauss_one]
    have hsq : r.plus.u 1 * r.plus.u 1 = 1 := by
      rw [← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]
    simp only [mul_assoc, hsq, mul_one]
  have hn_vec : localAd r.n r.minus.vector = r.plus.vector := by
    apply localAd_parameter_vector_inv (Root.n_sq r)
    intro t
    have h := Root.n_conj_plus r hα t
    calc r.n * r.minus.u t * r.n = r.n * (r.n * r.plus.u t * r.n) * r.n := by rw [h]
      _ = (r.n * r.n) * r.plus.u t * (r.n * r.n) := by simp only [mul_assoc]
      _ = r.plus.u t := by rw [Root.n_sq, one_mul, mul_one]
  have hlhs : localAd (r.minus.u 1) (localAd (r.plus.u 1) r.minus.vector) = r.plus.vector := by
    rw [← localAd_mul, hrm_rp, localAd_mul, hn_vec]
    apply r.plus.fixed_of_terms
    intro n hn
    have hwt := r.plus.term_weight r.plus.vector_weight n
    have heq : α + (n : ℤ) • α = ((n + 1 : ℕ) : ℤ) • α := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
    rw [heq] at hwt
    exact hs.multiple hnod hα (n + 1) (by omega) _ hwt
  have hproj_step : ∀ {b : F.P} {v : G.lie}, F.T.Weight b v →
      (∀ n : ℕ, b + (n : ℤ) • (-α) ≠ α) → d.weightProj α (localAd (r.minus.u 1) v) = 0 := by
    intro b v hv hne
    obtain ⟨N, _, he⟩ := r.minus.expansion v
    rw [he 1, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [one_pow, one_smul]
    exact d.weightProj_other (hne n).symm (r.minus.term_weight hv n)
  have hα_ne0 : α ≠ 0 := ((d.positive α).mp hα).1
  have hproj_min : d.weightProj α (localAd (r.minus.u 1) r.minus.vector) = 0 :=
    hproj_step r.minus.vector_weight fun n h => by
      have hp := congrArg (fun x => Lattice.pair x (d.coroot α)) h
      rw [add_pair, smul_pair, neg_pair, (d.reflection α hα).1] at hp; omega
  have hproj_cor : d.weightProj α (localAd (r.minus.u 1) r.corootTangent) = 0 :=
    hproj_step (F.T.tangent_weight_zero r.coroot_mem) fun n h => by
      have hp := congrArg (fun x => Lattice.pair x (d.coroot α)) h
      rw [add_pair, zero_pair, smul_pair, neg_pair, (d.reflection α hα).1] at hp; omega
  have hproj_plus : d.weightProj α (localAd (r.minus.u 1) r.plus.vector) = r.plus.vector := by
    obtain ⟨N, hN, he⟩ := r.minus.expansion r.plus.vector
    rw [he 1, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [one_pow, one_smul, r.minus.term_zero, d.weightProj_same r.plus.vector_weight]
    · intro n _ hn0
      rw [one_pow, one_smul]
      refine d.weightProj_other (fun h => ?_) (r.minus.term_weight r.plus.vector_weight n)
      have hp := congrArg (fun x => Lattice.pair x (d.coroot α)) h
      rw [add_pair, smul_pair, neg_pair, (d.reflection α hα).1] at hp; omega
  have hproj := congrArg (d.weightProj α) hlhs
  rw [hexp1, map_add, map_add, map_smul, map_add, map_add, map_smul,
    hproj_min, hproj_cor, hproj_plus, zero_add, zero_add, d.weightProj_same r.plus.vector_weight] at hproj
  have hc1 : c = 1 := smul_left_injective K (r.plus_vector hs hnod hα) (by
    change c • r.plus.vector = (1 : K) • r.plus.vector
    rw [one_smul]; exact hproj)
  rw [hc1, one_smul] at hc
  refine ⟨hc, ?_⟩
  have h2 := localAd_rootN_term r hα r.minus.vector 2
  rw [hc, hn_vec] at h2
  have hn_plus : localAd r.n r.plus.vector = r.minus.vector := by
    rw [← hn_vec, ← localAd_mul, Root.n_sq, localAd_one]
  rw [hn_plus] at h2
  exact h2.symm

include fr in
/-- If `v ∈ G.lie` is fixed by `(p.member i).minus.u t` for all `i : d.cascade, t : K`,
then `d.weightProj μ v = 0` for every `μ ∈ R` with `∃ β ∈ d.cascade, 0 < ⟨μ, β^∨⟩`! -/
theorem fixed_by_neg_cascade_proj_zero (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {v : G.lie} (hfix : ∀ (i : d.cascade) (t : K), localAd ((p.member i).minus.u t) v = v)
    {μ β : F.P} (hμ : μ ∈ negatedRoots d) (hβK : β ∈ d.cascade)
    (hpos_p : 0 < Lattice.pair μ (d.coroot β)) :
    d.weightProj μ v = 0 := by
  have hβpos : β ∈ posNegatedRoots d := cascade_mem_posNegatedRoots hex hw hβK
  have hβr : β ∈ d.roots := (mem_posNegatedRoots.mp hβpos).1
  have hβs : β ∈ d.signedRoots := (d.mem_signedRoots β).mpr (Or.inl hβr)
  have hμs : μ ∈ d.signedRoots := ((mem_negatedRoots d).mp hμ).1
  have hμw : d.w₀ μ = -μ := ((mem_negatedRoots d).mp hμ).2
  have hβw : d.w₀ β = -β := (mem_posNegatedRoots.mp hβpos).2
  set r := fr.root β hβpos
  have hr_eq : r = p.member ⟨β, hβK⟩ := fr.cascade_eq ⟨β, hβK⟩ hβpos
  have hterm0 : ∀ n : ℕ, 0 < n → r.minus.term (d.weightProj μ v) n = 0 := fun n hn => by
    have h1 := parameter_term_weightProj (d := d) r.minus (μ + (n : ℤ) • (-β)) v n
    rw [add_sub_cancel_right] at h1
    rw [← h1, hr_eq, parameter_terms_zero_of_fixed (p.member ⟨β, hβK⟩).minus (hfix ⟨β, hβK⟩) hn,
      map_zero]
  obtain ⟨c, hc⟩ := fr.E_spans hs.support hnod hrank hμ (d.adEig.mp (d.adSplit.weight_proj μ v))
  change d.weightProj μ v = c • fr.E μ at hc
  rw [hc]
  suffices hc0 : c = 0 by rw [hc0, zero_smul]
  by_contra hc_ne
  -- Show there exists `n > 0` with `r.minus.term (fr.E μ) n ≠ 0`!
  have hex_nz : ∃ n : ℕ, 0 < n ∧ r.minus.term (fr.E μ) n ≠ 0 := by
    by_cases hμβ : μ = β
    · subst hμβ
      refine ⟨2, by decide, ?_⟩
      rw [fr.E_pos hβpos, (root_plus_term_two_minus hs.support hnod hrank r hβr).2]
      exact r.minus_vector hs.support hnod hβr
    have hμnegβ : μ ≠ -β := fun h => by
      rw [h, neg_pair, (d.reflection β hβr).1] at hpos_p; omega
    -- Reflect `μ` by `s_β`: let `δ := d.rootReflection β μ = μ - ⟨μ, β^∨⟩ • β ∈ R` with `⟨δ, β^∨⟩ < 0`.
    -- Even better: find the bottom `γ₀ = μ - k • β` of the `β`-string through `μ`!
    have hμ_sub : μ - β ∈ d.signedRoots :=
      sub_mem_signedRoots_of_pair_pos p hs hnod hβs hμs hμβ hμnegβ
        (by rwa [signedCoroot_eq_pos hβr])
    -- Determine `k ∈ {1, 2, 3}` such that `γ₀ := μ - k • β ∈ Φ` and `γ₀ - β ∉ Φ`!
    have hex_bot : ∃ (k : ℕ), 1 ≤ k ∧ k ≤ 3 ∧ μ - (k : ℤ) • β ∈ negatedRoots d ∧
        μ - (k : ℤ) • β - β ∉ d.signedRoots := by
      have hneg_w : ∀ j : ℕ, d.w₀ (μ - (j : ℤ) • β) = -(μ - (j : ℤ) • β) := fun j => by
        rw [map_sub, map_smul, hμw, hβw, smul_neg]; abel
      by_cases h2 : μ - (2 : ℤ) • β ∈ d.signedRoots
      · by_cases h3 : μ - (3 : ℤ) • β ∈ d.signedRoots
        · refine ⟨3, by decide, by decide, (mem_negatedRoots d).mpr ⟨h3, hneg_w 3⟩, fun h4 => ?_⟩
          have hp4 : Lattice.pair (μ - ((3 : ℕ) : ℤ) • β - β) (signedCoroot d β) ≤ -4 := by
            have habs := pair_abs_le_three hs.support hnod hβs hμs hμβ hμnegβ
            rw [signedCoroot_eq_pos hβr] at habs
            have hhi := (abs_le.mp habs).2
            rw [signedCoroot_eq_pos hβr, sub_pair, sub_pair, smul_pair, (d.reflection β hβr).1]; omega
          have hne1 : μ - ((3 : ℕ) : ℤ) • β - β ≠ β := fun h => by
            rw [h, signedCoroot_eq_pos hβr, (d.reflection β hβr).1] at hp4; omega
          have hne2 : μ - ((3 : ℕ) : ℤ) • β - β ≠ -β := fun h => by
            rw [h, signedCoroot_eq_pos hβr, neg_pair, (d.reflection β hβr).1] at hp4; omega
          have habs4 := pair_abs_le_three hs.support hnod hβs h4 hne1 hne2
          have hlo := (abs_le.mp habs4).1; omega
        · exact ⟨2, by decide, by decide, (mem_negatedRoots d).mpr ⟨h2, hneg_w 2⟩, by
            have : μ - ((2 : ℕ) : ℤ) • β - β = μ - (3 : ℤ) • β := by
              rw [Nat.cast_ofNat, show (3 : ℤ) = 2 + 1 by rfl, add_smul, one_smul]; abel
            rwa [this]⟩
      · exact ⟨1, by decide, by decide, (mem_negatedRoots d).mpr ⟨by simpa using hμ_sub, hneg_w 1⟩, by
          have : μ - ((1 : ℕ) : ℤ) • β - β = μ - (2 : ℤ) • β := by
            rw [Nat.cast_one, one_smul, two_zsmul]; abel
          rwa [this]⟩
    obtain ⟨k, hk1, hk3, hγ₀R, hbot⟩ := hex_bot
    set γ₀ := μ - (k : ℤ) • β
    have hγ₀s := ((mem_negatedRoots d).mp hγ₀R).1
    have hμ_eq : μ = γ₀ + (k : ℤ) • β := by simp only [γ₀, sub_add_cancel]
    have hγ₀_ne1 : γ₀ ≠ β := fun h => by
      have hsub : μ - ((k - 1 : ℕ) : ℤ) • β = (2 : ℤ) • β := by
        have hk_eq : (k : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 := by omega
        calc μ - ((k - 1 : ℕ) : ℤ) • β = γ₀ + (k : ℤ) • β - ((k - 1 : ℕ) : ℤ) • β := by rw [hμ_eq]
          _ = β + (((k - 1 : ℕ) : ℤ) + 1) • β - ((k - 1 : ℕ) : ℤ) • β := by rw [h, ← hk_eq]
          _ = (2 : ℤ) • β := by rw [add_smul, one_smul, two_zsmul]; abel
      have h2m : (2 : ℤ) • β = μ - ((k - 1 : ℕ) : ℤ) • β := hsub.symm
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
      · have h2 : μ = ((2 : ℕ) : ℤ) • β := by simpa using h2m.symm
        exact fr.E_ne_zero hs.support hnod hμ
          (hs.support.multiple hnod hβr 2 (by decide) (fr.E μ) (h2 ▸ fr.E_weight hμ))
      · have : μ - β = (2 : ℤ) • β := by simpa using h2m.symm
        have h3 : μ = ((3 : ℕ) : ℤ) • β := by
          calc μ = (μ - β) + β := by abel
            _ = (2 : ℤ) • β + β := by rw [this]
            _ = ((3 : ℕ) : ℤ) • β := by rw [Nat.cast_ofNat, show (3 : ℤ) = 2 + 1 by rfl, add_smul, one_smul]
        exact fr.E_ne_zero hs.support hnod hμ
          (hs.support.multiple hnod hβr 3 (by decide) (fr.E μ) (h3 ▸ fr.E_weight hμ))
      · have h4 : μ = ((4 : ℕ) : ℤ) • β := by
          calc μ = γ₀ + (3 : ℤ) • β := hμ_eq
            _ = β + (3 : ℤ) • β := by rw [h]
            _ = ((4 : ℕ) : ℤ) • β := by rw [Nat.cast_ofNat, show (4 : ℤ) = 1 + 3 by rfl, add_smul, one_smul]
        exact fr.E_ne_zero hs.support hnod hμ
          (hs.support.multiple hnod hβr 4 (by decide) (fr.E μ) (h4 ▸ fr.E_weight hμ))
    have hγ₀_ne2 : γ₀ ≠ -β := fun h => by
      have h1 : μ = ((k - 1 : ℕ) : ℤ) • β := by
        have hk_eq : (k : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 := by omega
        calc μ = γ₀ + (k : ℤ) • β := hμ_eq
          _ = -β + (((k - 1 : ℕ) : ℤ) + 1) • β := by rw [h, ← hk_eq]
          _ = ((k - 1 : ℕ) : ℤ) • β := by rw [add_smul, one_smul]; abel
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
      · exact d.signedRoot_ne ⟨μ, hμs⟩ (by simpa using h1)
      · exact hμβ (by simpa using h1)
      · exact fr.E_ne_zero hs.support hnod hμ
          (hs.support.multiple hnod hβr 2 (by decide) (fr.E μ) (h1 ▸ fr.E_weight hμ))
    have hst := alpha_string_structure p hs hnod hβs hγ₀s hγ₀_ne1 hγ₀_ne2 hbot
    rw [signedCoroot_eq_pos hβr] at hst
    set m := -Lattice.pair γ₀ (d.coroot β)
    have hm_le3 : m ≤ 3 := hst.1.2
    have hμ_pair : Lattice.pair μ (d.coroot β) = 2 * (k : ℤ) - m := by
      rw [hμ_eq, add_pair, smul_pair, (d.reflection β hβr).1]; omega
    have hk_le_m : (k : ℤ) ≤ m := by
      by_contra hgt
      have hnot := hst.2.2.1 k (by omega)
      exact hnot.1 (hμ_eq ▸ hμs)
    have hm_cases : (m = 1 ∧ k = 1) ∨ (m = 2 ∧ k = 2) ∨ (m = 3 ∧ k = 3) ∨ (m = 3 ∧ k = 2) := by
      omega
    rcases hm_cases with ⟨hm1, rfl⟩ | ⟨hm2, rfl⟩ | ⟨hm3, rfl⟩ | ⟨hm3, rfl⟩
    · -- `m = 1, k = 1`: `r.minus.term (fr.E (γ₀ + β)) 1 = fr.E γ₀ ≠ 0`
      refine ⟨1, by decide, ?_⟩
      have hm1' : Lattice.pair γ₀ (d.coroot β) = -1 := by omega
      have htop : localAd r.n (fr.E γ₀) = fr.E μ := by
        rw [fr.localAd_rootN_E hs hnod hrank hβpos hγ₀R, d.reflection_apply, hm1',
          neg_one_smul, sub_neg_eq_add, hμ_eq, Nat.cast_one, one_smul]
      have h1 := localAd_rootN_term r hβr (fr.E γ₀) 1
      rw [htop, r.plus.term_one, ← fr.E_pos hβpos,
        ad_E_m1 fr hs hnod hrank (posNegatedRoots_subset_negatedRoots hβpos) hγ₀R hbot
          (by rw [signedCoroot_eq_pos hβr]; exact hm1'),
        fr.localAd_rootN_E hs hnod hrank hβpos
          ((mem_negatedRoots d).mpr ⟨by simpa [hμ_eq] using hμs, by simpa [hμ_eq] using hμw⟩)] at h1
      have href : d.rootReflection β (γ₀ + β) = γ₀ := by
        rw [d.reflection_apply, add_pair, hm1', (d.reflection β hβr).1]; simp
      rw [href] at h1
      rw [← h1]
      exact fr.E_ne_zero hs.support hnod hγ₀R
    · -- `m = 2, k = 2`: `r.minus.term (fr.E (γ₀ + 2β)) 2 = fr.E γ₀ ≠ 0`
      refine ⟨2, by decide, ?_⟩
      have hm2' : Lattice.pair γ₀ (d.coroot β) = -2 := by omega
      have h2p := string_m2_properties fr hs hnod hrank hβpos hγ₀R hγ₀_ne1 hγ₀_ne2 hbot hm2'
      have hterms := parameter_term_of_poly3 r.plus (v := fr.E γ₀) (c₀ := fr.E γ₀)
        (c₁ := fr.E (γ₀ + β)) (c₂ := fr.E (γ₀ + (2 : ℤ) • β)) (c₃ := 0) (fun t => by
        rw [smul_zero, add_zero]; exact h2p.2.2.2.2.2.2 t)
      have htop : localAd r.n (fr.E γ₀) = fr.E μ := by
        rw [fr.localAd_rootN_E hs hnod hrank hβpos hγ₀R, d.reflection_apply, hm2',
          neg_smul, sub_neg_eq_add, hμ_eq, Nat.cast_ofNat]
      have hμ2 : γ₀ + (2 : ℤ) • β = μ := by rw [hμ_eq, Nat.cast_ofNat]
      have h1' := localAd_rootN_term r hβr (fr.E γ₀) 2
      rw [htop, hterms.2.1, hμ2] at h1'
      have h2' : localAd r.n (fr.E μ) = fr.E γ₀ := by
        rw [← htop, ← localAd_mul, Root.n_sq, localAd_one]
      rw [h2'] at h1'
      rw [← h1']
      exact fr.E_ne_zero hs.support hnod hγ₀R
    · -- `m = 3, k = 3`: `r.minus.term (fr.E (γ₀ + 3β)) 3 = fr.E γ₀ ≠ 0`
      refine ⟨3, by decide, ?_⟩
      have hm3' : Lattice.pair γ₀ (d.coroot β) = -3 := by omega
      have h3p := string_m3_properties fr hs hnod hrank hβpos hγ₀R hγ₀_ne1 hγ₀_ne2 hbot hm3'
      have hterms := parameter_term_of_poly3 r.plus h3p.1
      have htop : localAd r.n (fr.E γ₀) = fr.E μ := by
        rw [fr.localAd_rootN_E hs hnod hrank hβpos hγ₀R, d.reflection_apply, hm3',
          neg_smul, sub_neg_eq_add, hμ_eq, Nat.cast_ofNat]
      have hμ3 : γ₀ + (3 : ℤ) • β = μ := by rw [hμ_eq, Nat.cast_ofNat]
      have h1 := localAd_rootN_term r hβr (fr.E γ₀) 3
      rw [htop, hterms.2.2, hμ3] at h1
      have h2' : localAd r.n (fr.E μ) = fr.E γ₀ := by
        rw [← htop, ← localAd_mul, Root.n_sq, localAd_one]
      rw [h2'] at h1
      rw [← h1]
      exact fr.E_ne_zero hs.support hnod hγ₀R
    · -- `m = 3, k = 2`: `r.minus.term (fr.E (γ₀ + 2β)) 2 = fr.E γ₀ ≠ 0`!
      refine ⟨2, by decide, ?_⟩
      have hm3' : Lattice.pair γ₀ (d.coroot β) = -3 := by omega
      have h3p := string_m3_properties fr hs hnod hrank hβpos hγ₀R hγ₀_ne1 hγ₀_ne2 hbot hm3'
      have hterms1 := parameter_term_of_poly3 r.plus (v := fr.E (γ₀ + β))
        (c₀ := fr.E (γ₀ + β)) (c₁ := 0) (c₂ := fr.E (γ₀ + (3 : ℤ) • β)) (c₃ := 0) (fun t => by
        rw [smul_zero, add_zero, smul_zero, add_zero]; exact h3p.2.1 t)
      have hγ₁s : γ₀ + β ∈ d.signedRoots := by
        have h := hst.2.1 1 (by omega)
        rwa [Nat.cast_one, one_smul] at h
      have hγ₁R : γ₀ + β ∈ negatedRoots d := (mem_negatedRoots d).mpr
        ⟨hγ₁s, by rw [map_add, ((mem_negatedRoots d).mp hγ₀R).2, hβw, neg_add]⟩
      have hn_e1 : localAd r.n (fr.E (γ₀ + β)) = fr.E μ := by
        rw [fr.localAd_rootN_E hs hnod hrank hβpos hγ₁R, d.reflection_apply, add_pair, hm3',
          (d.reflection β hβr).1]
        have heq : γ₀ + β - (-3 + 2 : ℤ) • β = μ := by
          rw [hμ_eq, Nat.cast_ofNat, two_zsmul]; norm_num; abel
        rw [heq]
      have htop : localAd r.n (fr.E γ₀) = fr.E (γ₀ + (3 : ℤ) • β) := by
        rw [fr.localAd_rootN_E hs hnod hrank hβpos hγ₀R, d.reflection_apply, hm3',
          neg_smul, sub_neg_eq_add]
      have h1 := localAd_rootN_term r hβr (fr.E (γ₀ + β)) 2
      rw [hn_e1, hterms1.2.1] at h1
      have h2' : localAd r.n (fr.E (γ₀ + (3 : ℤ) • β)) = fr.E γ₀ := by
        rw [← htop, ← localAd_mul, Root.n_sq, localAd_one]
      rw [h2'] at h1
      rw [← h1]
      exact fr.E_ne_zero hs.support hnod hγ₀R
  obtain ⟨n, hn, hnz⟩ := hex_nz
  have h0 := hterm0 n hn
  rw [hc, parameter_term_smul] at h0
  exact hnz ((smul_eq_zero.mp h0).resolve_left hc_ne)

/-! #### Root-length dichotomy and `{2, 2}` component closure (`GoodK`) -/

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem root_length_ratios (hs : d.RootSupport) (hnod : d.NoDouble)
    {x y : F.P} (hx : x ∈ d.signedRoots) (hy : y ∈ d.signedRoots) (hmet : d.metric x y ≠ 0) :
    d.metric x x = d.metric y y ∨ d.metric x x = 2 * d.metric y y ∨ d.metric x x = 3 * d.metric y y ∨
      d.metric y y = 2 * d.metric x x ∨ d.metric y y = 3 * d.metric x x := by
  by_cases h1 : x = y
  · left; rw [h1]
  by_cases h2 : x = -y
  · left; rw [h2, d.metric_neg, metric_neg_right, neg_neg]
  have hbd := pair_prod_le_three hs hnod hy hx h1 h2
  have hpx := signedCoroot_metric_pair d hx y
  have hpy := signedCoroot_metric_pair d hy x
  rw [d.metric_symm y x] at hpx
  have hxpos := signedCoroot_metric_pos d hx
  have hypos := signedCoroot_metric_pos d hy
  set a := Lattice.pair x (signedCoroot d y)
  set b := Lattice.pair y (signedCoroot d x)
  have ha0 : a ≠ 0 := fun h => hmet (by rw [h, zero_mul] at hpy; omega)
  have hb0 : b ≠ 0 := fun h => hmet (by rw [h, zero_mul] at hpx; omega)
  have hab_pos : 0 < a * b := by
    have h1' : (a * b) * (d.metric y y * d.metric x x) = 4 * (d.metric x y) ^ 2 := by
      calc (a * b) * (d.metric y y * d.metric x x)
          = (a * d.metric y y) * (b * d.metric x x) := by ring
        _ = (2 * d.metric x y) * (2 * d.metric x y) := by rw [hpy, hpx]
        _ = 4 * (d.metric x y) ^ 2 := by ring
    have hsq_pos : 0 < (d.metric x y) ^ 2 := sq_pos_of_ne_zero hmet
    have hprod_pos : 0 < d.metric y y * d.metric x x := mul_pos hypos hxpos
    nlinarith only [h1', hsq_pos, hprod_pos]
  have hab_cases : (|a| = 1 ∧ |b| = 1) ∨ (|a| = 2 ∧ |b| = 1) ∨ (|a| = 3 ∧ |b| = 1) ∨
      (|a| = 1 ∧ |b| = 2) ∨ (|a| = 1 ∧ |b| = 3) := by
    have h1' : |a| * |b| ≤ 3 := by rw [← abs_mul, abs_of_pos hab_pos]; exact hbd.2
    have ha1 := Int.one_le_abs ha0
    have hb1 := Int.one_le_abs hb0
    have ha3 : |a| ≤ 3 := by nlinarith only [h1', hb1]
    have hb3 : |b| ≤ 3 := by nlinarith only [h1', ha1]
    have ha_c : |a| = 1 ∨ |a| = 2 ∨ |a| = 3 := by omega
    have hb_c : |b| = 1 ∨ |b| = 2 ∨ |b| = 3 := by omega
    rcases ha_c with ha' | ha' | ha' <;> rcases hb_c with hb' | hb' | hb' <;>
      rw [ha', hb'] at h1' <;> simp_all
  have hrel : |a| * d.metric y y = |b| * d.metric x x := by
    have := congrArg abs (show a * d.metric y y = b * d.metric x x by linarith only [hpx, hpy])
    rwa [abs_mul, abs_mul, abs_of_pos hypos, abs_of_pos hxpos] at this
  rcases hab_cases with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
    rw [ha', hb'] at hrel <;> omega

omit [Algebra.FiniteType K A] in
theorem no_three_lengths_chain (hs : p.RootSpaces) (hnod : d.NoDouble)
    {u w v : F.P} (hu : u ∈ d.signedRoots) (hw_r : w ∈ d.signedRoots) (hv : v ∈ d.signedRoots)
    (h1 : d.metric u w ≠ 0) (h2 : d.metric w v ≠ 0)
    (hne1 : d.metric u u ≠ d.metric w w) (hne2 : d.metric v v ≠ d.metric w w) :
    d.metric u u = d.metric v v := by
  by_contra hne3
  have r1 := root_length_ratios hs.support hnod hu hw_r h1
  have r2 := root_length_ratios hs.support hnod hw_r hv h2
  have hup := signedCoroot_metric_pos d hu
  have hwp := signedCoroot_metric_pos d hw_r
  have hvp := signedCoroot_metric_pos d hv
  have hno_ratio : ¬(d.metric u u = d.metric v v ∨ d.metric u u = 2 * d.metric v v ∨
      d.metric u u = 3 * d.metric v v ∨ d.metric v v = 2 * d.metric u u ∨
      d.metric v v = 3 * d.metric u u) := by
    rcases r1 with h | h | h | h | h <;> rcases r2 with h' | h' | h' | h' | h' <;> omega
  have huv0 : d.metric u v = 0 := by
    by_contra hne
    exact hno_ratio (root_length_ratios hs.support hnod hu hv hne)
  -- Reflect `u` across `w`: `u' := signedReflection d w u ∈ Φ` has `metric u' = metric u`,
  -- yet `metric u' v = -⟨u, w^∨⟩ metric w v ≠ 0`!
  set u' := signedReflection d w u
  have hu' : u' ∈ d.signedRoots := by
    classical
    unfold u' signedReflection
    rcases (d.mem_signedRoots w).mp hw_r with hwp' | hwn'
    · rw [signedCoroot_eq_pos hwp', ← d.reflection_apply]
      exact rootReflection_mem_signedRoots p hs hwp' hu
    · rw [signedCoroot_eq_neg hs.support hwn', pair_neg_right, neg_smul, sub_neg_eq_add]
      have heq : u + Lattice.pair u (d.coroot (-w)) • w = d.rootReflection (-w) u := by
        rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
      rw [heq]
      exact rootReflection_mem_signedRoots p hs hwn' hu
  have hmet_u' : d.metric u' u' = d.metric u u := by
    classical
    unfold u' signedReflection
    rcases (d.mem_signedRoots w).mp hw_r with hwp' | hwn'
    · rw [signedCoroot_eq_pos hwp', ← d.reflection_apply, d.metric_invariant hwp']
    · rw [signedCoroot_eq_neg hs.support hwn', pair_neg_right, neg_smul, sub_neg_eq_add]
      have heq : u + Lattice.pair u (d.coroot (-w)) • w = d.rootReflection (-w) u := by
        rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
      rw [heq, d.metric_invariant hwn']
  have hpair_uw_ne : Lattice.pair u (signedCoroot d w) ≠ 0 := fun h0 => h1 (by
    have h' := signedCoroot_metric_pair d hw_r u; rw [h0, zero_mul] at h'; omega)
  have hu'v_ne : d.metric u' v ≠ 0 := by
    simp only [u', signedReflection, d.metric_sub, d.metric_smul, huv0, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hpair_uw_ne h2)
  have r3 := root_length_ratios hs.support hnod hu' hv hu'v_ne
  rw [hmet_u'] at r3
  exact hno_ratio r3

omit [Algebra.FiniteType K A] in
/-- If `b, b₁ ∈ R` are non-orthogonal with `metric b₁ = 2 * metric b`, then EVERY root in `b`'s
component of `R` has `metric ∈ {metric b, 2 * metric b}`! -/
theorem component_two_lengths (hs : p.RootSpaces) (hnod : d.NoDouble)
    {b b₁ : F.P} (hb : b ∈ negatedRoots d) (hb₁ : b₁ ∈ negatedRoots d)
    (hbb₁ : d.metric b b₁ ≠ 0) (hmet2 : d.metric b₁ b₁ = 2 * d.metric b b) :
    ∀ x ∈ negatedRoots d, SameComponent d b x →
      d.metric x x = d.metric b b ∨ d.metric x x = 2 * d.metric b b := by
  set S := d.metric b b
  have hSpos : 0 < S := signedCoroot_metric_pos d ((mem_negatedRoots d).mp hb).1
  -- Strong induction on path length `n`: no path `x₀, x₁, ..., x_n` in `R` with `{metric x₀, metric x₁} = {S, 2S}`
  -- can end at `x_n` with `metric x_n ∉ {S, 2S}`!
  have hpath : ∀ n : ℕ, ∀ (f : Fin (n + 2) → F.P),
      (∀ i, f i ∈ negatedRoots d) →
      (∀ i : Fin (n + 1), d.metric (f i.castSucc) (f i.succ) ≠ 0) →
      ((d.metric (f 0) (f 0) = S ∧ d.metric (f 1) (f 1) = 2 * S) ∨
       (d.metric (f 0) (f 0) = 2 * S ∧ d.metric (f 1) (f 1) = S)) →
      d.metric (f (Fin.last (n + 1))) (f (Fin.last (n + 1))) = S ∨
        d.metric (f (Fin.last (n + 1))) (f (Fin.last (n + 1))) = 2 * S := by
    intro n
    induction n with
    | zero =>
      intro f _ _ h01
      rcases h01 with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h
      · exact Or.inl h
    | succ m ih =>
      intro f hf hadj h01
      have hne01 : d.metric (f 0) (f 0) ≠ d.metric (f 1) (f 1) := by
        rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      -- Check `f 2` first!
      have hf2_in : d.metric (f 2) (f 2) = S ∨ d.metric (f 2) (f 2) = 2 * S := by
        by_cases heq12 : d.metric (f 2) (f 2) = d.metric (f 1) (f 1)
        · rcases h01 with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact Or.inr (heq12.trans h1)
          · exact Or.inl (heq12.trans h1)
        · have heq02 := no_three_lengths_chain hs hnod
            ((mem_negatedRoots d).mp (hf 0)).1 ((mem_negatedRoots d).mp (hf 1)).1
            ((mem_negatedRoots d).mp (hf 2)).1
            (hadj 0) (hadj 1) hne01 heq12
          rcases h01 with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact Or.inl (heq02.symm.trans h0)
          · exact Or.inr (heq02.symm.trans h0)
      by_cases heq12 : d.metric (f 2) (f 2) = d.metric (f 1) (f 1)
      · -- `metric(f 2) = metric(f 1)`, so `{metric(f 0), metric(f 2)} = {S, 2S}`!
        -- Either `metric(f 0, f 2) ≠ 0`, or reflect `f 0` across `f 1` to get `y` with `metric(y, f 2) ≠ 0`!
        have hex_y : ∃ y ∈ negatedRoots d, d.metric y y = d.metric (f 0) (f 0) ∧
            d.metric y (f 2) ≠ 0 := by
          by_cases h02 : d.metric (f 0) (f 2) ≠ 0
          · exact ⟨f 0, hf 0, rfl, h02⟩
          · push Not at h02
            set y := signedReflection d (f 1) (f 0)
            have hf1s := ((mem_negatedRoots d).mp (hf 1)).1
            have hf0s := ((mem_negatedRoots d).mp (hf 0)).1
            have hyR : y ∈ negatedRoots d := by
              refine (mem_negatedRoots d).mpr ⟨?_, ?_⟩
              · unfold y signedReflection
                rcases (d.mem_signedRoots (f 1)).mp hf1s with hpos | hneg
                · rw [signedCoroot_eq_pos hpos, ← d.reflection_apply]
                  exact rootReflection_mem_signedRoots p hs hpos hf0s
                · rw [signedCoroot_eq_neg hs.support hneg, pair_neg_right, neg_smul, sub_neg_eq_add]
                  have heq : f 0 + Lattice.pair (f 0) (d.coroot (-f 1)) • f 1 = d.rootReflection (-f 1) (f 0) := by
                    rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
                  rw [heq]; exact rootReflection_mem_signedRoots p hs hneg hf0s
              · unfold y signedReflection
                rw [map_sub, map_smul, ((mem_negatedRoots d).mp (hf 0)).2,
                  ((mem_negatedRoots d).mp (hf 1)).2, smul_neg]; abel
            have hmet_y : d.metric y y = d.metric (f 0) (f 0) := by
              unfold y signedReflection
              rcases (d.mem_signedRoots (f 1)).mp hf1s with hpos | hneg
              · rw [signedCoroot_eq_pos hpos, ← d.reflection_apply, d.metric_invariant hpos]
              · rw [signedCoroot_eq_neg hs.support hneg, pair_neg_right, neg_smul, sub_neg_eq_add]
                have heq : f 0 + Lattice.pair (f 0) (d.coroot (-f 1)) • f 1 = d.rootReflection (-f 1) (f 0) := by
                  rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
                rw [heq, d.metric_invariant hneg]
            have hp01 : Lattice.pair (f 0) (signedCoroot d (f 1)) ≠ 0 := fun h0 => hadj 0 (by
              have h' := signedCoroot_metric_pair d hf1s (f 0)
              rw [h0, zero_mul] at h'
              change d.metric (f 0) (f 1) = 0; omega)
            have hy2 : d.metric y (f 2) ≠ 0 := by
              simp only [y, signedReflection, d.metric_sub, d.metric_smul, h02, zero_sub]
              exact neg_ne_zero.mpr (mul_ne_zero hp01 (hadj 1))
            exact ⟨y, hyR, hmet_y, hy2⟩
        obtain ⟨y, hyR, hmet_y, hy2⟩ := hex_y
        let g : Fin (m + 2) → F.P := fun i => if i = 0 then y else f i.succ
        have hg_last : g (Fin.last (m + 1)) = f (Fin.last (m + 2)) := by
          dsimp only [g]
          rw [ite_eq_right (Fin.last_pos.ne' : Fin.last (m + 1) ≠ 0)]
          rfl
        rw [← hg_last]
        refine ih g (fun i => by dsimp only [g]; split_ifs; exact hyR; exact hf _) (fun i => ?_) ?_
        · dsimp only [g]
          by_cases hi0 : i = 0
          · subst hi0
            rw [Fin.castSucc_zero, ite_eq_left rfl, ite_eq_right (Fin.succ_ne_zero _)]
            exact hy2
          · have hcs : i.castSucc ≠ 0 := fun h => hi0 (Fin.ext (by simpa using congrArg Fin.val h))
            rw [ite_eq_right hcs, ite_eq_right (Fin.succ_ne_zero _)]
            exact hadj i.succ
        · dsimp only [g]
          have h1ne0 : (1 : Fin (m + 2)) ≠ 0 := fun h => by
            have := congrArg Fin.val h; simp at this
          rw [ite_eq_left rfl, ite_eq_right h1ne0, hmet_y]
          change (d.metric (f 0) (f 0) = S ∧ d.metric (f 2) (f 2) = 2 * S) ∨
            (d.metric (f 0) (f 0) = 2 * S ∧ d.metric (f 2) (f 2) = S)
          rw [heq12]; exact h01
      · -- `metric(f 2) ≠ metric(f 1)`, so `{metric(f 1), metric(f 2)} = {S, 2S}`: drop `f 0`!
        let g : Fin (m + 2) → F.P := fun i => f i.succ
        exact ih g (fun i => hf i.succ) (fun i => hadj i.succ) (by
          dsimp only [g]
          rcases h01 with ⟨_, h1⟩ | ⟨_, h1⟩
          · rcases hf2_in with h2 | h2
            · exact Or.inr ⟨h1, h2⟩
            · omega
          · rcases hf2_in with h2 | h2
            · omega
            · exact Or.inl ⟨h1, h2⟩)
  -- Convert `SameComponent d b x` into a finite path starting `(b₁, b, ..., x)`!
  intro x hx hsc
  clear hx
  have hex_path : ∃ (n : ℕ) (f : Fin (n + 2) → F.P),
      (∀ i, f i ∈ negatedRoots d) ∧
      (∀ i : Fin (n + 1), d.metric (f i.castSucc) (f i.succ) ≠ 0) ∧
      f 0 = b₁ ∧ f 1 = b ∧ f (Fin.last (n + 1)) = x := by
    induction hsc with
    | refl =>
      refine ⟨0, ![b₁, b], fun i => by fin_cases i <;> assumption, fun i => by
        fin_cases i; rw [d.metric_symm]; exact hbb₁, rfl, rfl, rfl⟩
    | @tail y z _ hstep ih =>
      obtain ⟨n, f, hf, hadj, hf0, hf1, hflast⟩ := ih
      let g : Fin (n + 1 + 2) → F.P := fun i => if h : i.val < n + 2 then f ⟨i.val, h⟩ else z
      refine ⟨n + 1, g, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
      · dsimp only [g]; split_ifs with h; exact hf _; exact hstep.2.1
      · dsimp only [g]
        have h1 : i.castSucc.val < n + 2 := by simp
        rw [dite_eq_left h1]
        by_cases h2 : i.succ.val < n + 2
        · rw [dite_eq_left h2]
          have hi' : i.val < n + 1 := by simp at h2; omega
          exact hadj ⟨i.val, hi'⟩
        · rw [dite_eq_right h2]
          have hlast : (⟨i.castSucc.val, h1⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
            apply Fin.ext; simp at h2 ⊢; omega
          rw [hlast, hflast]; exact hstep.2.2
      · dsimp only [g]; rw [dite_eq_left (by simp : (0 : Fin (n + 1 + 2)).val < n + 2)]; exact hf0
      · dsimp only [g]; rw [dite_eq_left (by simp : (1 : Fin (n + 1 + 2)).val < n + 2)]; exact hf1
      · dsimp only [g]; rw [dite_eq_right (by simp : ¬(Fin.last (n + 1 + 1)).val < n + 2)]
  obtain ⟨n, f, hf, hadj, hf0, hf1, hflast⟩ := hex_path
  rw [← hflast]
  exact hpath n f hf hadj (Or.inr ⟨by rw [hf0]; exact hmet2, by rw [hf1]⟩)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem negatedRoots_twice_eq (d : F.Data) (hex : d.Expansion) {w : F.P} (hwR : w ∈ negatedRoots d) :
    (2 : ℤ) • w = ∑ β ∈ d.cascade, Lattice.pair w (d.coroot β) • β := by
  rw [two_zsmul]
  exact hex.twice ((mem_negatedRoots_iff_mem_Γ d).mp hwR).2

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Bilinear cascade metric formula: for all `u, v ∈ R`,
`4 * d.metric u v = ∑ β ∈ d.cascade, ⟨u, β^∨⟩ * ⟨v, β^∨⟩ * d.metric β β`. -/
theorem negatedRoots_metric_bilinear (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {u v : F.P} (hu : u ∈ negatedRoots d) (hv : v ∈ negatedRoots d) :
    4 * d.metric u v =
      ∑ β ∈ d.cascade, Lattice.pair u (d.coroot β) * Lattice.pair v (d.coroot β) * d.metric β β := by
  have hu2 := negatedRoots_twice_eq d hex hu
  have hv2 := negatedRoots_twice_eq d hex hv
  have h1 : d.metric ((2 : ℤ) • u) ((2 : ℤ) • v) = 4 * d.metric u v := by
    rw [d.metric_smul, metric_smul_right]; ring
  rw [← h1, hu2, hv2]
  have hsum_left : ∀ (s : Finset F.P) (f : F.P → F.P) (y : F.P),
      d.metric (∑ x ∈ s, f x) y = ∑ x ∈ s, d.metric (f x) y := by
    intro s f y
    classical
    induction s using Finset.induction_on with
    | empty => simp [metric_zero_left]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, metric_add_left, ih]
  have hsum_right : ∀ (s : Finset F.P) (f : F.P → F.P) (y : F.P),
      d.metric y (∑ x ∈ s, f x) = ∑ x ∈ s, d.metric y (f x) := by
    intro s f y
    rw [d.metric_symm, hsum_left]
    exact Finset.sum_congr rfl fun x _ => d.metric_symm _ _
  rw [hsum_left]
  refine Finset.sum_congr rfl fun β hβK => ?_
  rw [hsum_right, Finset.sum_eq_single β]
  · rw [d.metric_smul, metric_smul_right]; ring
  · intro β' hβ'K hne
    rw [d.metric_smul, metric_smul_right]
    have horth := hex.orthogonal hw hβK hβ'K hne.symm
    have hβ'r := d.recursion.subset hβ'K
    have hm := d.metric_pair hβ'r β
    rw [horth, zero_mul] at hm
    have hm0 : d.metric β β' = 0 := by omega
    rw [hm0, mul_zero, mul_zero]
  · intro hnot; exact (hnot hβK).elim

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem negatedRoots_metric_sum (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {w : F.P} (hwR : w ∈ negatedRoots d) :
    4 * d.metric w w =
      ∑ β ∈ d.cascade, (Lattice.pair w (d.coroot β)) ^ 2 * d.metric β β := by
  rw [negatedRoots_metric_bilinear hex hw hwR hwR]
  exact Finset.sum_congr rfl fun β _ => by ring

include fr in
omit [Algebra.FiniteType K A] in
/-- **The `{2, 2}` component theorem**: if `b ∈ R` satisfies `2 • b = -b₁ - b₂` with distinct
`b₁, b₂ ∈ d.cascade` of length `2 * metric b`, and `ComponentHasShortCascade d b`, then there exists
a short cascade root `β ∈ d.cascade` with `b - β ∈ d.signedRoots`! -/
theorem short_cascade_component_sum_mem (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {b b₁ b₂ : F.P} (hb : b ∈ negatedRoots d) (hb₁K : b₁ ∈ d.cascade) (hb₂K : b₂ ∈ d.cascade)
    (hne12 : b₁ ≠ b₂) (h2b : (2 : ℤ) • b = -b₁ - b₂)
    (hmet1 : d.metric b₁ b₁ = 2 * d.metric b b) (hmet2 : d.metric b₂ b₂ = 2 * d.metric b b)
    (hshort : ComponentHasShortCascade d b) :
    ∃ β ∈ d.cascade, b - β ∈ d.signedRoots := by
  set S := d.metric b b
  have hb_s := ((mem_negatedRoots d).mp hb).1
  have hSpos : 0 < S := signedCoroot_metric_pos d hb_s
  have hb₁r := d.recursion.subset hb₁K
  have hb₂r := d.recursion.subset hb₂K
  have hb₁R := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hb₁K)
  have hb₂R := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hb₂K)
  have hmet_b_b1 : d.metric b b₁ = -S := by
    have h1 := d.metric_smul (2 : ℤ) b b₁
    rw [h2b, d.metric_sub, d.metric_neg] at h1
    have horth := hex.orthogonal hw hb₂K hb₁K hne12.symm
    have hm := d.metric_pair hb₁r b₂
    rw [horth, zero_mul] at hm
    have hm0 : d.metric b₂ b₁ = 0 := by omega
    rw [hm0, sub_zero, hmet1] at h1; omega
  have htwo := component_two_lengths hs hnod hb hb₁R (by omega) hmet1
  -- Define `GoodK`: short cascade roots of length `S` plus long cascade roots of length `2S`
  -- witnessed by a root `y ∈ R` (`metric y = 2S`) with `⟨y, βs^∨⟩ = 2` and `⟨y, L^∨⟩ ≠ 0`.
  let GoodK : F.P → Prop := fun L =>
    L ∈ d.cascade ∧
      (d.metric L L = S ∨
        (d.metric L L = 2 * S ∧
          ∃ βs ∈ d.cascade, d.metric βs βs = S ∧
          ∃ y ∈ negatedRoots d, d.metric y y = 2 * S ∧
            Lattice.pair y (d.coroot βs) = 2 ∧ Lattice.pair y (d.coroot L) ≠ 0))
  -- Helper: any `β ∈ d.cascade` with `⟨w, β^∨⟩ ≠ 0` lies in `w`'s component!
  have hsupp_comp : ∀ {w β : F.P}, w ∈ negatedRoots d → β ∈ d.cascade →
      Lattice.pair w (d.coroot β) ≠ 0 → SameComponent d w β := by
    intro w β hwR hβK hne
    have hβr := d.recursion.subset hβK
    have hβR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβK)
    have hβpos := d.metric_pos ((d.positive β).mp hβr).1
    have hm := d.metric_pair hβr w
    have hmet_ne : d.metric w β ≠ 0 := fun h0 => hne (by
      rw [h0, mul_zero] at hm; exact (mul_eq_zero.mp hm).resolve_right hβpos.ne')
    exact SameComponent.step hwR hβR hmet_ne
  -- Helper: reflection of `w ∈ R` by `β ∈ d.cascade` preserves `R`, `metric`, and negates ONLY `⟨w, β^∨⟩`!
  have href_cascade : ∀ {w β : F.P}, w ∈ negatedRoots d → β ∈ d.cascade →
      d.rootReflection β w ∈ negatedRoots d ∧
      d.metric (d.rootReflection β w) (d.rootReflection β w) = d.metric w w ∧
      Lattice.pair (d.rootReflection β w) (d.coroot β) = -Lattice.pair w (d.coroot β) ∧
      ∀ β' ∈ d.cascade, β' ≠ β →
        Lattice.pair (d.rootReflection β w) (d.coroot β') = Lattice.pair w (d.coroot β') := by
    intro w β hwR hβK
    have hβr := d.recursion.subset hβK
    have hβw := (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hβK)).2
    refine ⟨(mem_negatedRoots d).mpr ⟨rootReflection_mem_signedRoots p hs hβr ((mem_negatedRoots d).mp hwR).1, ?_⟩,
      d.metric_invariant hβr w w, ?_, fun β' hβ'K hne => ?_⟩
    · rw [d.reflection_apply, map_sub, map_smul, ((mem_negatedRoots d).mp hwR).2, hβw, smul_neg]; abel
    · rw [d.reflection_apply, sub_pair, smul_pair, (d.reflection β hβr).1]; ring
    · rw [d.reflection_apply, sub_pair, smul_pair, hex.orthogonal hw hβK hβ'K hne.symm, mul_zero, sub_zero]
  -- Helper: `GoodK L` with `metric L = 2S` yields exact `βs` and `L' ≠ L` (`metric L' = 2S`) with
  -- ALL FOUR sign choices `2 • y = 2 • βs + ε₁ • L + ε₂ • L'` in `R`!
  have hgood_witness : ∀ {L : F.P}, SameComponent d b L → GoodK L → d.metric L L = 2 * S →
      ∃ βs ∈ d.cascade, d.metric βs βs = S ∧
      ∃ L' ∈ d.cascade, L' ≠ L ∧ d.metric L' L' = 2 * S ∧
        ∀ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
          ∃ y ∈ negatedRoots d, d.metric y y = 2 * S ∧
            (2 : ℤ) • y = (2 : ℤ) • βs + ε₁ • L + ε₂ • L' ∧
            Lattice.pair y (d.coroot βs) = 2 ∧
            Lattice.pair y (d.coroot L) = ε₁ ∧
            Lattice.pair y (d.coroot L') = ε₂ ∧
            ∀ β' ∈ d.cascade, β' ≠ βs → β' ≠ L → β' ≠ L' → Lattice.pair y (d.coroot β') = 0 := by
    intro L hscL hGL hmetL
    obtain ⟨hLK, hLcases⟩ := hGL
    rcases hLcases with hS_eq | ⟨_, βs, hβsK, hmet_βs, y, hyR, hmet_y, hy_βs, hy_L⟩
    · omega
    have hne_βs_L : βs ≠ L := fun h => by rw [h, hmetL] at hmet_βs; omega
    have hys := ((mem_negatedRoots d).mp hyR).1
    have hβsr := d.recursion.subset hβsK
    have hβsR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβsK)
    have hβss : βs ∈ d.signedRoots := (d.mem_signedRoots βs).mpr (Or.inl hβsr)
    have hsc_y : SameComponent d b y := hscL.trans (hsupp_comp hyR hLK hy_L).symm
    -- `x := y - βs ∈ R` with `metric x = S`!
    have hpair_βs_y : Lattice.pair βs (signedCoroot d y) = 1 := by
      have h1 := d.metric_pair hβsr y
      have h2 := signedCoroot_metric_pair d hys βs
      rw [hy_βs, hmet_βs] at h1
      rw [hmet_y, d.metric_symm βs y] at h2
      exact mul_right_cancel₀ hSpos.ne' (by linarith only [h1, h2])
    set x := y - βs
    have hxR : x ∈ negatedRoots d := by
      refine (mem_negatedRoots d).mpr ⟨?_, ?_⟩
      · have hsr : signedReflection d y βs ∈ d.signedRoots := by
          unfold signedReflection
          rcases (d.mem_signedRoots y).mp hys with hyp | hyn
          · rw [signedCoroot_eq_pos hyp, ← d.reflection_apply]
            exact rootReflection_mem_signedRoots p hs hyp hβss
          · rw [signedCoroot_eq_neg hs.support hyn, pair_neg_right, neg_smul, sub_neg_eq_add]
            have heq : βs + Lattice.pair βs (d.coroot (-y)) • y = d.rootReflection (-y) βs := by
              rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
            rw [heq]; exact rootReflection_mem_signedRoots p hs hyn hβss
        rw [signedReflection, hpair_βs_y, one_smul] at hsr
        have hneg := neg_mem_signedRoots hsr
        rwa [neg_sub] at hneg
      · simp only [x, map_sub, ((mem_negatedRoots d).mp hyR).2,
          (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hβsK)).2]; abel
    have hmet_x : d.metric x x = S := by
      have h1 := d.metric_pair hβsr y
      rw [hy_βs, hmet_βs] at h1
      simp only [x, d.metric_sub, metric_sub_right, d.metric_symm βs y, hmet_y, hmet_βs]
      linarith only [h1]
    have hx_L : Lattice.pair x (d.coroot L) = Lattice.pair y (d.coroot L) := by
      simp only [x, sub_pair, hex.orthogonal hw hβsK hLK hne_βs_L, sub_zero]
    have hx_L_ne : Lattice.pair x (d.coroot L) ≠ 0 := by rwa [hx_L]
    have hsc_x : SameComponent d b x := hscL.trans (hsupp_comp hxR hLK hx_L_ne).symm
    -- Apply `4 * S = ∑_{β ∈ K} ⟨x, β^∨⟩^2 * metric β`!
    have hsum_x := negatedRoots_metric_sum hex hw hxR
    rw [hmet_x] at hsum_x
    have hterm_nn : ∀ β ∈ d.cascade, 0 ≤ (Lattice.pair x (d.coroot β)) ^ 2 * d.metric β β := fun β hβK =>
      mul_nonneg (sq_nonneg _) (d.metric_nonneg β)
    have hx_L_sq : (Lattice.pair x (d.coroot L)) ^ 2 = 1 := by
      have hle := Finset.single_le_sum (fun β hβK => hterm_nn β hβK) hLK
      rw [← hsum_x, hmetL] at hle
      by_contra hne1
      have habs2 : 2 ≤ |Lattice.pair x (d.coroot L)| := by
        have := Int.one_le_abs hx_L_ne
        by_contra hlt
        have h1 : |Lattice.pair x (d.coroot L)| = 1 := by omega
        exact hne1 (by rw [← sq_abs, h1]; norm_num)
      have hsq4 : 4 ≤ (Lattice.pair x (d.coroot L)) ^ 2 := by
        have hsq : |Lattice.pair x (d.coroot L)| ^ 2 = (Lattice.pair x (d.coroot L)) ^ 2 := sq_abs _
        nlinarith only [habs2, hsq]
      nlinarith only [hle, hsq4, hSpos]
    have hx_L_pm : Lattice.pair x (d.coroot L) = 1 ∨ Lattice.pair x (d.coroot L) = -1 := by
      have h := sq_eq_one_iff.mp hx_L_sq; exact h
    have hrem_sum : ∑ β ∈ d.cascade.erase L, (Lattice.pair x (d.coroot β)) ^ 2 * d.metric β β = 2 * S := by
      have h := Finset.add_sum_erase d.cascade
        (fun β => (Lattice.pair x (d.coroot β)) ^ 2 * d.metric β β) hLK
      rw [hx_L_sq, one_mul, hmetL, ← hsum_x] at h; omega
    -- Every `β ∈ d.cascade` with `⟨x, β^∨⟩ ≠ 0` has `metric β ∈ {S, 2S}` and `⟨x, β^∨⟩^2 * metric β ∈ {S, 2S}`!
    have hsupp_met : ∀ β ∈ d.cascade.erase L, Lattice.pair x (d.coroot β) ≠ 0 →
        (d.metric β β = S ∨ d.metric β β = 2 * S) ∧ (Lattice.pair x (d.coroot β)) ^ 2 = 1 := by
      intro β hβe hne
      have hβK := Finset.mem_of_mem_erase hβe
      have hβR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβK)
      have h2l := htwo β hβR (hsc_x.trans (hsupp_comp hxR hβK hne))
      have hle := Finset.single_le_sum (fun z hz => hterm_nn z (Finset.mem_of_mem_erase hz)) hβe
      rw [hrem_sum] at hle
      have hge1 : 1 ≤ (Lattice.pair x (d.coroot β)) ^ 2 := by
        have := Int.one_le_abs hne
        have hsq : |Lattice.pair x (d.coroot β)| ^ 2 = (Lattice.pair x (d.coroot β)) ^ 2 := sq_abs _
        nlinarith only [this, hsq]
      have hsq1 : (Lattice.pair x (d.coroot β)) ^ 2 = 1 := by
        by_contra hne1
        have habs_ge2 : 2 ≤ |Lattice.pair x (d.coroot β)| := by
          have := Int.one_le_abs hne
          by_contra hlt
          have h1 : |Lattice.pair x (d.coroot β)| = 1 := by omega
          have hsq : (Lattice.pair x (d.coroot β)) ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
          exact hne1 hsq
        have hsq_ge4 : 4 ≤ (Lattice.pair x (d.coroot β)) ^ 2 := by
          have hsq : |Lattice.pair x (d.coroot β)| ^ 2 = (Lattice.pair x (d.coroot β)) ^ 2 := sq_abs _
          nlinarith only [habs_ge2, hsq]
        rcases h2l with h | h <;> rw [h] at hle <;> nlinarith only [hle, hsq_ge4, hSpos]
      exact ⟨h2l, hsq1⟩
    -- Find `L' ∈ d.cascade.erase L` with `⟨x, L'^∨⟩ ≠ 0`!
    have hex_nz : ∃ L' ∈ d.cascade.erase L, Lattice.pair x (d.coroot L') ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ β ∈ d.cascade.erase L, (Lattice.pair x (d.coroot β)) ^ 2 * d.metric β β = 0 :=
        Finset.sum_eq_zero fun β hβe => by rw [hall β hβe]; ring
      omega
    obtain ⟨L', hL'e, hx_L'_ne⟩ := hex_nz
    have hL'K := Finset.mem_of_mem_erase hL'e
    have hne_L'_L : L' ≠ L := Finset.ne_of_mem_erase hL'e
    obtain ⟨hL'met, hx_L'_sq⟩ := hsupp_met L' hL'e hx_L'_ne
    -- Rule out `d.metric L' L' = S` (would force a second `b₂` with `metric = S`, giving `s_x(L) = ±L' ± b₂ ∈ Φ`, contradicts `no_mix`!)
    have hmet_L' : d.metric L' L' = 2 * S := by
      rcases hL'met with hshort' | hlong'
      · exfalso
        have hrem2 : ∑ β ∈ (d.cascade.erase L).erase L', (Lattice.pair x (d.coroot β)) ^ 2 * d.metric β β = S := by
          have h := Finset.add_sum_erase (d.cascade.erase L)
            (fun β => (Lattice.pair x (d.coroot β)) ^ 2 * d.metric β β) hL'e
          rw [hx_L'_sq, one_mul, hshort', hrem_sum] at h; omega
        have hex_b2 : ∃ b₂' ∈ (d.cascade.erase L).erase L', Lattice.pair x (d.coroot b₂') ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : ∑ β ∈ (d.cascade.erase L).erase L', (Lattice.pair x (d.coroot β)) ^ 2 * d.metric β β = 0 :=
            Finset.sum_eq_zero fun β hβe => by rw [hall β hβe]; ring
          omega
        obtain ⟨b₂', hb₂'e, hx_b2_ne⟩ := hex_b2
        have hb₂'e1 := Finset.mem_of_mem_erase hb₂'e
        have hb₂'K := Finset.mem_of_mem_erase hb₂'e1
        have hne_b2_L' : b₂' ≠ L' := Finset.ne_of_mem_erase hb₂'e
        have hne_b2_L : b₂' ≠ L := Finset.ne_of_mem_erase hb₂'e1
        obtain ⟨hb2_met, hx_b2_sq⟩ := hsupp_met b₂' hb₂'e1 hx_b2_ne
        have hmet_b2 : d.metric b₂' b₂' = S := by
          have hle := Finset.single_le_sum
            (fun z hz => hterm_nn z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))) hb₂'e
          rw [hrem2, hx_b2_sq, one_mul] at hle
          rcases hb2_met with h | h <;> omega
        have hrest0 : ∀ β ∈ d.cascade, β ≠ L → β ≠ L' → β ≠ b₂' → Lattice.pair x (d.coroot β) = 0 := by
          intro β hβK h1 h2 h3
          have hβe : β ∈ ((d.cascade.erase L).erase L').erase b₂' :=
            Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hβK⟩⟩⟩
          have hsum0 : ∑ z ∈ ((d.cascade.erase L).erase L').erase b₂',
              (Lattice.pair x (d.coroot z)) ^ 2 * d.metric z z = 0 := by
            have h := Finset.add_sum_erase ((d.cascade.erase L).erase L')
              (fun z => (Lattice.pair x (d.coroot z)) ^ 2 * d.metric z z) hb₂'e
            rw [hx_b2_sq, one_mul, hmet_b2, hrem2] at h; omega
          have hle := Finset.single_le_sum
            (fun z hz => hterm_nn z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))) hβe
          rw [hsum0] at hle
          have hnn := hterm_nn β hβK
          have h0 : (Lattice.pair x (d.coroot β)) ^ 2 * d.metric β β = 0 := by omega
          have hβpos := d.metric_pos ((d.positive β).mp (d.recursion.subset hβK)).1
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hβpos.ne')
        have h2x : (2 : ℤ) • x = Lattice.pair x (d.coroot L) • L +
            Lattice.pair x (d.coroot L') • L' + Lattice.pair x (d.coroot b₂') • b₂' := by
          rw [negatedRoots_twice_eq d hex hxR]
          have hsub : {L, L', b₂'} ⊆ d.cascade := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub (fun z hz hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hrest0 z hz hnot.1 hnot.2.1 hnot.2.2, zero_smul])]
          rw [Finset.sum_insert (by simp [hne_L'_L.symm, hne_b2_L.symm]),
            Finset.sum_pair hne_b2_L'.symm, add_assoc]
        -- Reflect `L` across `x`: `⟨L, x^∨⟩ = 2 * ⟨x, L^∨⟩`, so `s_x(L) = -cL*cL' • L' - cL*cb2 • b₂' ∈ Φ`!
        have hpair_Lx : Lattice.pair L (signedCoroot d x) = 2 * Lattice.pair x (d.coroot L) := by
          have h1 := d.metric_pair (d.recursion.subset hLK) x
          have h2 := signedCoroot_metric_pair d ((mem_negatedRoots d).mp hxR).1 L
          rw [hmetL] at h1; rw [hmet_x, d.metric_symm L x] at h2
          exact mul_right_cancel₀ hSpos.ne' (by linarith only [h1, h2])
        have hsr : signedReflection d x L ∈ d.signedRoots := by
          unfold signedReflection
          have hLs : L ∈ d.signedRoots := (d.mem_signedRoots L).mpr (Or.inl (d.recursion.subset hLK))
          rcases (d.mem_signedRoots x).mp ((mem_negatedRoots d).mp hxR).1 with hxp | hxn
          · rw [signedCoroot_eq_pos hxp, ← d.reflection_apply]
            exact rootReflection_mem_signedRoots p hs hxp hLs
          · rw [signedCoroot_eq_neg hs.support hxn, pair_neg_right, neg_smul, sub_neg_eq_add]
            have heq : L + Lattice.pair L (d.coroot (-x)) • x = d.rootReflection (-x) L := by
              rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
            rw [heq]; exact rootReflection_mem_signedRoots p hs hxn hLs
        have hsr_eq : signedReflection d x L =
            (-(Lattice.pair x (d.coroot L) * Lattice.pair x (d.coroot L'))) • L' +
            (-(Lattice.pair x (d.coroot L) * Lattice.pair x (d.coroot b₂'))) • b₂' := by
          rw [signedReflection, hpair_Lx, mul_comm (2 : ℤ), mul_smul, h2x, smul_add, smul_add,
            smul_smul, smul_smul, smul_smul, show Lattice.pair x (d.coroot L) * Lattice.pair x (d.coroot L) = 1 by
              simpa [sq] using hx_L_sq, one_smul]
          simp only [neg_smul]; abel
        have hsrR : signedReflection d x L ∈ negatedRoots d := (mem_negatedRoots d).mpr ⟨hsr, by
          rw [hsr_eq, map_add, map_smul, map_smul,
            (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hL'K)).2,
            (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hb₂'K)).2,
            smul_neg, smul_neg, neg_add]⟩
        exact fr.E_ne_zero hs.support hnod hsrR
          (hs.support.no_mix hL'K hb₂'K hne_b2_L'.symm
            (neg_ne_zero.mpr (mul_ne_zero hx_L_ne hx_L'_ne))
            (neg_ne_zero.mpr (mul_ne_zero hx_L_ne hx_b2_ne))
            (hsr_eq ▸ fr.E_weight hsrR))
      · exact hlong'
    -- So `L'` has `metric L' = 2S`, and ALL other `β ∈ K \ {L, L'}` have `⟨x, β^∨⟩ = 0`!
    have hrest_x0 : ∀ β ∈ d.cascade, β ≠ L → β ≠ L' → Lattice.pair x (d.coroot β) = 0 := by
      intro β hβK h1 h2
      have hβe : β ∈ (d.cascade.erase L).erase L' :=
        Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hβK⟩⟩
      have hsum0 : ∑ z ∈ (d.cascade.erase L).erase L',
          (Lattice.pair x (d.coroot z)) ^ 2 * d.metric z z = 0 := by
        have h := Finset.add_sum_erase (d.cascade.erase L)
          (fun z => (Lattice.pair x (d.coroot z)) ^ 2 * d.metric z z) hL'e
        rw [hx_L'_sq, one_mul, hmet_L', hrem_sum] at h; omega
      have hle := Finset.single_le_sum
        (fun z hz => hterm_nn z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))) hβe
      rw [hsum0] at hle
      have hnn := hterm_nn β hβK
      have h0 : (Lattice.pair x (d.coroot β)) ^ 2 * d.metric β β = 0 := by omega
      have hβpos := d.metric_pos ((d.positive β).mp (d.recursion.subset hβK)).1
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hβpos.ne')
    have hne_βs_L' : βs ≠ L' := fun h => by rw [h, hmet_L'] at hmet_βs; omega
    have hy_rest0 : ∀ β ∈ d.cascade, β ≠ βs → β ≠ L → β ≠ L' → Lattice.pair y (d.coroot β) = 0 := by
      intro β hβK h1 h2 h3
      have h := hrest_x0 β hβK h2 h3
      simp only [x, sub_pair, hex.orthogonal hw hβsK hβK h1.symm, sub_zero] at h
      exact h
    have hy_L'_pm : Lattice.pair y (d.coroot L') = 1 ∨ Lattice.pair y (d.coroot L') = -1 := by
      have h : Lattice.pair x (d.coroot L') = Lattice.pair y (d.coroot L') := by
        simp only [x, sub_pair, hex.orthogonal hw hβsK hL'K hne_βs_L', sub_zero]
      rw [← h]; exact sq_eq_one_iff.mp hx_L'_sq
    have hy_L_pm : Lattice.pair y (d.coroot L) = 1 ∨ Lattice.pair y (d.coroot L) = -1 := by
      rwa [← hx_L]
    -- Now produce ANY sign choice `(ε₁, ε₂)` by reflecting `y` across `L` and/or `L'`!
    refine ⟨βs, hβsK, hmet_βs, L', hL'K, hne_L'_L, hmet_L', fun ε₁ ε₂ hε₁ hε₂ => ?_⟩
    set y1 := if Lattice.pair y (d.coroot L) = ε₁ then y else d.rootReflection L y
    have hy1_props : y1 ∈ negatedRoots d ∧ d.metric y1 y1 = 2 * S ∧
        Lattice.pair y1 (d.coroot βs) = 2 ∧ Lattice.pair y1 (d.coroot L) = ε₁ ∧
        (Lattice.pair y1 (d.coroot L') = 1 ∨ Lattice.pair y1 (d.coroot L') = -1) ∧
        ∀ β ∈ d.cascade, β ≠ βs → β ≠ L → β ≠ L' → Lattice.pair y1 (d.coroot β) = 0 := by
      dsimp only [y1]
      split_ifs with heq1
      · exact ⟨hyR, hmet_y, hy_βs, heq1, hy_L'_pm, hy_rest0⟩
      · have hr := href_cascade hyR hLK
        refine ⟨hr.1, hr.2.1.trans hmet_y, (hr.2.2.2 βs hβsK hne_βs_L).trans hy_βs, ?_, ?_,
          fun β hβK h1 h2 h3 => (hr.2.2.2 β hβK h2).trans (hy_rest0 β hβK h1 h2 h3)⟩
        · rw [hr.2.2.1]
          rcases hy_L_pm with h | h <;> rcases hε₁ with h' | h' <;> omega
        · rw [hr.2.2.2 L' hL'K hne_L'_L]; exact hy_L'_pm
    set y2 := if Lattice.pair y1 (d.coroot L') = ε₂ then y1 else d.rootReflection L' y1
    have hy2_props : y2 ∈ negatedRoots d ∧ d.metric y2 y2 = 2 * S ∧
        Lattice.pair y2 (d.coroot βs) = 2 ∧ Lattice.pair y2 (d.coroot L) = ε₁ ∧
        Lattice.pair y2 (d.coroot L') = ε₂ ∧
        ∀ β ∈ d.cascade, β ≠ βs → β ≠ L → β ≠ L' → Lattice.pair y2 (d.coroot β) = 0 := by
      dsimp only [y2]
      split_ifs with heq2
      · exact ⟨hy1_props.1, hy1_props.2.1, hy1_props.2.2.1, hy1_props.2.2.2.1, heq2,
          hy1_props.2.2.2.2.2⟩
      · have hr := href_cascade hy1_props.1 hL'K
        refine ⟨hr.1, hr.2.1.trans hy1_props.2.1,
          (hr.2.2.2 βs hβsK hne_βs_L').trans hy1_props.2.2.1,
          (hr.2.2.2 L hLK hne_L'_L.symm).trans hy1_props.2.2.2.1, ?_,
          fun β hβK h1 h2 h3 => (hr.2.2.2 β hβK h3).trans (hy1_props.2.2.2.2.2 β hβK h1 h2 h3)⟩
        rw [hr.2.2.1]
        rcases hy1_props.2.2.2.2.1 with h | h <;> rcases hε₂ with h' | h' <;> omega
    have h2y2 : (2 : ℤ) • y2 = (2 : ℤ) • βs + ε₁ • L + ε₂ • L' := by
      rw [negatedRoots_twice_eq d hex hy2_props.1]
      have hsub : {βs, L, L'} ⊆ d.cascade := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub (fun z hz hnot => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hy2_props.2.2.2.2.2 z hz hnot.1 hnot.2.1 hnot.2.2, zero_smul])]
      rw [Finset.sum_insert (by simp [hne_βs_L, hne_βs_L']), Finset.sum_pair hne_L'_L.symm,
        hy2_props.2.2.1, hy2_props.2.2.2.1, hy2_props.2.2.2.2.1, add_assoc]
    exact ⟨y2, hy2_props.1, hy2_props.2.1, h2y2, hy2_props.2.2.1, hy2_props.2.2.2.1,
      hy2_props.2.2.2.2.1, hy2_props.2.2.2.2.2⟩
  -- Key closure lemma: for ANY `w ∈ R` in `b`'s component, if SOME `L₁ ∈ supp(w)` satisfies `GoodK L₁`,
  -- then EVERY `L₂ ∈ supp(w)` satisfies `GoodK L₂`!
  have hgood_supp : ∀ {w L₁ L₂ : F.P}, w ∈ negatedRoots d → SameComponent d b w →
      L₁ ∈ d.cascade → L₂ ∈ d.cascade →
      Lattice.pair w (d.coroot L₁) ≠ 0 → Lattice.pair w (d.coroot L₂) ≠ 0 →
      GoodK L₁ → GoodK L₂ := by
    intro w L₁ L₂ hwR hscw hL₁K hL₂K hw1 hw2 hGL₁
    by_cases h12 : L₁ = L₂
    · rwa [← h12]
    have hL₁R := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hL₁K)
    have hL₂R := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hL₂K)
    have hscL₁ := hscw.trans (hsupp_comp hwR hL₁K hw1)
    have hscL₂ := hscw.trans (hsupp_comp hwR hL₂K hw2)
    have hmetL₂_c := htwo L₂ hL₂R hscL₂
    rcases hmetL₂_c with hL₂S | hL₂2S
    · exact ⟨hL₂K, Or.inl hL₂S⟩
    -- Now `metric L₂ = 2S`! Check `metric w ∈ {S, 2S}`!
    have hmetw_c := htwo w hwR hscw
    have hsum_w := negatedRoots_metric_sum hex hw hwR
    have hterm_nn : ∀ β ∈ d.cascade, 0 ≤ (Lattice.pair w (d.coroot β)) ^ 2 * d.metric β β := fun β hβK =>
      mul_nonneg (sq_nonneg _) (d.metric_nonneg β)
    rcases hmetw_c with hmetwS | hmetw2S
    · -- Case A: `metric w = S`, `4S = ∑ c_β^2 metric β` with `L₂ ∈ supp(w)` of length `2S`!
      rw [hmetwS] at hsum_w
      have hwL₂_sq : (Lattice.pair w (d.coroot L₂)) ^ 2 = 1 := by
        have hle := Finset.single_le_sum (fun β hβK => hterm_nn β hβK) hL₂K
        rw [← hsum_w, hL₂2S] at hle
        by_contra hne1
        have habs2 : 2 ≤ |Lattice.pair w (d.coroot L₂)| := by
          have := Int.one_le_abs hw2
          by_contra hlt
          have h1 : |Lattice.pair w (d.coroot L₂)| = 1 := by omega
          exact hne1 (by rw [← sq_abs, h1]; norm_num)
        have hsq4 : 4 ≤ (Lattice.pair w (d.coroot L₂)) ^ 2 := by
          have hsq : |Lattice.pair w (d.coroot L₂)| ^ 2 = (Lattice.pair w (d.coroot L₂)) ^ 2 := sq_abs _
          nlinarith only [habs2, hsq]
        nlinarith only [hle, hsq4, hSpos]
      -- `L₁` cannot be short (else `L₁` and a third short root give `no_mix`!), Wait: just check `metric L₁`:
      have hmetL₁_2S : d.metric L₁ L₁ = 2 * S := by
        have hmetL₁_c := htwo L₁ hL₁R hscL₁
        rcases hmetL₁_c with hL₁S | hL₁2S
        · exfalso
          -- Same `no_mix` check: `2w = ±L₂ ± L₁ ± b₃` (`metric L₂ = 2S, metric L₁ = metric b₃ = S`)!
          have hrem : ∑ β ∈ d.cascade.erase L₂, (Lattice.pair w (d.coroot β)) ^ 2 * d.metric β β = 2 * S := by
            have h := Finset.add_sum_erase d.cascade
              (fun β => (Lattice.pair w (d.coroot β)) ^ 2 * d.metric β β) hL₂K
            rw [hwL₂_sq, one_mul, hL₂2S, ← hsum_w] at h; omega
          have hL₁e : L₁ ∈ d.cascade.erase L₂ := Finset.mem_erase.mpr ⟨h12, hL₁K⟩
          have hwL₁_sq : (Lattice.pair w (d.coroot L₁)) ^ 2 = 1 := by
            have hle := Finset.single_le_sum (fun z hz => hterm_nn z (Finset.mem_of_mem_erase hz)) hL₁e
            rw [hrem, hL₁S] at hle
            by_contra hne1
            have habs2 : 2 ≤ |Lattice.pair w (d.coroot L₁)| := by
              have := Int.one_le_abs hw1
              by_contra hlt
              have h1 : |Lattice.pair w (d.coroot L₁)| = 1 := by omega
              exact hne1 (by rw [← sq_abs, h1]; norm_num)
            have hsq4 : 4 ≤ (Lattice.pair w (d.coroot L₁)) ^ 2 := by
              have hsq : |Lattice.pair w (d.coroot L₁)| ^ 2 = (Lattice.pair w (d.coroot L₁)) ^ 2 := sq_abs _
              nlinarith only [habs2, hsq]
            nlinarith only [hle, hsq4, hSpos]
          have hrem2 : ∑ β ∈ (d.cascade.erase L₂).erase L₁,
              (Lattice.pair w (d.coroot β)) ^ 2 * d.metric β β = S := by
            have h := Finset.add_sum_erase (d.cascade.erase L₂)
              (fun β => (Lattice.pair w (d.coroot β)) ^ 2 * d.metric β β) hL₁e
            rw [hwL₁_sq, one_mul, hL₁S, hrem] at h; omega
          have hex_b3 : ∃ b₃ ∈ (d.cascade.erase L₂).erase L₁, Lattice.pair w (d.coroot b₃) ≠ 0 := by
            by_contra hall; push Not at hall
            have h0 : ∑ β ∈ (d.cascade.erase L₂).erase L₁,
                (Lattice.pair w (d.coroot β)) ^ 2 * d.metric β β = 0 :=
              Finset.sum_eq_zero fun β hβe => by rw [hall β hβe]; ring
            omega
          obtain ⟨b₃, hb₃e, hwb3⟩ := hex_b3
          have hb₃e1 := Finset.mem_of_mem_erase hb₃e
          have hb₃K := Finset.mem_of_mem_erase hb₃e1
          have hne_b3_L₁ : b₃ ≠ L₁ := Finset.ne_of_mem_erase hb₃e
          have hne_b3_L₂ : b₃ ≠ L₂ := Finset.ne_of_mem_erase hb₃e1
          have hb₃R := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hb₃K)
          have hle3 := Finset.single_le_sum
            (fun z hz => hterm_nn z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))) hb₃e
          rw [hrem2] at hle3
          have hmet3_c := htwo b₃ hb₃R (hscw.trans (hsupp_comp hwR hb₃K hwb3))
          have hge1 : 1 ≤ (Lattice.pair w (d.coroot b₃)) ^ 2 := by
            have := Int.one_le_abs hwb3
            have hsq : |Lattice.pair w (d.coroot b₃)| ^ 2 = (Lattice.pair w (d.coroot b₃)) ^ 2 := sq_abs _
            nlinarith only [this, hsq]
          have hmet_b3 : d.metric b₃ b₃ = S := by rcases hmet3_c with h | h <;> nlinarith only [hle3, hge1, h, hSpos]
          have hwb3_sq : (Lattice.pair w (d.coroot b₃)) ^ 2 = 1 := by nlinarith only [hle3, hge1, hmet_b3, hSpos]
          have hrest0 : ∀ β ∈ d.cascade, β ≠ L₂ → β ≠ L₁ → β ≠ b₃ → Lattice.pair w (d.coroot β) = 0 := by
            intro β hβK h1 h2 h3
            have hβe : β ∈ ((d.cascade.erase L₂).erase L₁).erase b₃ :=
              Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hβK⟩⟩⟩
            have hsum0 : ∑ z ∈ ((d.cascade.erase L₂).erase L₁).erase b₃,
                (Lattice.pair w (d.coroot z)) ^ 2 * d.metric z z = 0 := by
              have h := Finset.add_sum_erase ((d.cascade.erase L₂).erase L₁)
                (fun z => (Lattice.pair w (d.coroot z)) ^ 2 * d.metric z z) hb₃e
              rw [hwb3_sq, one_mul, hmet_b3, hrem2] at h; omega
            have hle := Finset.single_le_sum
              (fun z hz => hterm_nn z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))) hβe
            rw [hsum0] at hle
            have h0 : (Lattice.pair w (d.coroot β)) ^ 2 * d.metric β β = 0 := by
              have := hterm_nn β hβK; omega
            have hβpos := d.metric_pos ((d.positive β).mp (d.recursion.subset hβK)).1
            exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hβpos.ne')
          have h2w : (2 : ℤ) • w = Lattice.pair w (d.coroot L₂) • L₂ +
              Lattice.pair w (d.coroot L₁) • L₁ + Lattice.pair w (d.coroot b₃) • b₃ := by
            rw [negatedRoots_twice_eq d hex hwR]
            have hsub : {L₂, L₁, b₃} ⊆ d.cascade := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            rw [← Finset.sum_subset hsub (fun z hz hnot => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              rw [hrest0 z hz hnot.1 hnot.2.1 hnot.2.2, zero_smul])]
            rw [Finset.sum_insert (by simp [Ne.symm h12, hne_b3_L₂.symm]), Finset.sum_pair hne_b3_L₁.symm, add_assoc]
          have hpair_L2w : Lattice.pair L₂ (signedCoroot d w) = 2 * Lattice.pair w (d.coroot L₂) := by
            have h1 := d.metric_pair (d.recursion.subset hL₂K) w
            have h2 := signedCoroot_metric_pair d ((mem_negatedRoots d).mp hwR).1 L₂
            rw [hL₂2S] at h1; rw [hmetwS, d.metric_symm L₂ w] at h2
            exact mul_right_cancel₀ hSpos.ne' (by linarith only [h1, h2])
          have hsr : signedReflection d w L₂ ∈ d.signedRoots := by
            unfold signedReflection
            have hLs : L₂ ∈ d.signedRoots := (d.mem_signedRoots L₂).mpr (Or.inl (d.recursion.subset hL₂K))
            rcases (d.mem_signedRoots w).mp ((mem_negatedRoots d).mp hwR).1 with hwp | hwn
            · rw [signedCoroot_eq_pos hwp, ← d.reflection_apply]
              exact rootReflection_mem_signedRoots p hs hwp hLs
            · rw [signedCoroot_eq_neg hs.support hwn, pair_neg_right, neg_smul, sub_neg_eq_add]
              have heq : L₂ + Lattice.pair L₂ (d.coroot (-w)) • w = d.rootReflection (-w) L₂ := by
                rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
              rw [heq]; exact rootReflection_mem_signedRoots p hs hwn hLs
          have hsr_eq : signedReflection d w L₂ =
              (-(Lattice.pair w (d.coroot L₂) * Lattice.pair w (d.coroot L₁))) • L₁ +
              (-(Lattice.pair w (d.coroot L₂) * Lattice.pair w (d.coroot b₃))) • b₃ := by
            rw [signedReflection, hpair_L2w, mul_comm (2 : ℤ), mul_smul, h2w, smul_add, smul_add,
              smul_smul, smul_smul, smul_smul, show Lattice.pair w (d.coroot L₂) * Lattice.pair w (d.coroot L₂) = 1 by
                simpa [sq] using hwL₂_sq, one_smul]
            simp only [neg_smul]; abel
          have hsrR : signedReflection d w L₂ ∈ negatedRoots d := (mem_negatedRoots d).mpr ⟨hsr, by
            rw [hsr_eq, map_add, map_smul, map_smul,
              (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hL₁K)).2,
              (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hb₃K)).2,
              smul_neg, smul_neg, neg_add]⟩
          exact fr.E_ne_zero hs.support hnod hsrR
            (hs.support.no_mix hL₁K hb₃K hne_b3_L₁.symm
              (neg_ne_zero.mpr (mul_ne_zero hw2 hw1)) (neg_ne_zero.mpr (mul_ne_zero hw2 hwb3))
              (hsr_eq ▸ fr.E_weight hsrR))
        · exact hL₁2S
      -- Now `2w = c₁ L₁ + c₂ L₂` (both `2S`) and `L₁ ∈ GoodK`!
      have hwL₁_sq : (Lattice.pair w (d.coroot L₁)) ^ 2 = 1 := by
        have hle := Finset.single_le_sum (fun β hβK => hterm_nn β hβK) hL₁K
        rw [← hsum_w, hmetL₁_2S] at hle
        by_contra hne1
        have habs2 : 2 ≤ |Lattice.pair w (d.coroot L₁)| := by
          have := Int.one_le_abs hw1
          by_contra hlt
          have h1 : |Lattice.pair w (d.coroot L₁)| = 1 := by omega
          exact hne1 (by rw [← sq_abs, h1]; norm_num)
        have hsq4 : 4 ≤ (Lattice.pair w (d.coroot L₁)) ^ 2 := by
          have hsq : |Lattice.pair w (d.coroot L₁)| ^ 2 = (Lattice.pair w (d.coroot L₁)) ^ 2 := sq_abs _
          nlinarith only [habs2, hsq]
        nlinarith only [hle, hsq4, hSpos]
      have hrest_w0 : ∀ β ∈ d.cascade, β ≠ L₁ → β ≠ L₂ → Lattice.pair w (d.coroot β) = 0 := by
        intro β hβK h1 h2
        have hsub : {L₁, L₂} ⊆ d.cascade := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have hsum_pair : ∑ z ∈ ({L₁, L₂} : Finset F.P), (Lattice.pair w (d.coroot z)) ^ 2 * d.metric z z = 4 * S := by
          rw [Finset.sum_pair h12, hwL₁_sq, hwL₂_sq, one_mul, one_mul, hmetL₁_2S, hL₂2S]; ring
        have hβ_not : β ∉ ({L₁, L₂} : Finset F.P) := by simp [h1, h2]
        have hsub3 : insert β {L₁, L₂} ⊆ d.cascade := Finset.insert_subset hβK hsub
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun z hz _ => hterm_nn z hz)
        rw [Finset.sum_insert hβ_not, hsum_pair, ← hsum_w] at hle
        have hnn := hterm_nn β hβK
        have h0 : (Lattice.pair w (d.coroot β)) ^ 2 * d.metric β β = 0 := by omega
        have hβpos := d.metric_pos ((d.positive β).mp (d.recursion.subset hβK)).1
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hβpos.ne')
      obtain ⟨βs, hβsK, hmet_βs, L', hL'K, hne_L'_L1, hmet_L', hsigns⟩ :=
        hgood_witness hscL₁ hGL₁ hmetL₁_2S
      obtain ⟨y, hyR, hmet_y, _, hy_βs, hy_L1, hy_L', hy_rest0⟩ :=
        hsigns 1 1 (Or.inl rfl) (Or.inl rfl)
      -- Check `L' = L₂` by `2 ∤ ±1` on `⟨w, y^∨⟩`!
      have hL'_eq_L2 : L' = L₂ := by
        by_contra hne_L'2
        have hbil := negatedRoots_metric_bilinear hex hw hwR hyR
        have hsub : {L₁} ⊆ d.cascade := Finset.singleton_subset_iff.mpr hL₁K
        rw [← Finset.sum_subset hsub (fun z hz hnot => by
          have hz1 : z ≠ L₁ := Finset.notMem_singleton.mp hnot
          by_cases hz2 : z = L₂
          · subst z
            have hne_βs_L2 : L₂ ≠ βs := fun h => by rw [h, hmet_βs] at hL₂2S; omega
            rw [hy_rest0 L₂ hL₂K hne_βs_L2 (Ne.symm h12) (Ne.symm hne_L'2), mul_zero, zero_mul]
          · rw [hrest_w0 z hz hz1 hz2, zero_mul, zero_mul]),
          Finset.sum_singleton, hy_L1, mul_one, hmetL₁_2S] at hbil
        have hpy := signedCoroot_metric_pair d ((mem_negatedRoots d).mp hyR).1 w
        rw [hmet_y] at hpy
        have hdiv : 2 * Lattice.pair w (signedCoroot d y) = Lattice.pair w (d.coroot L₁) :=
          mul_right_cancel₀ hSpos.ne' (by linarith only [hbil, hpy])
        rcases sq_eq_one_iff.mp hwL₁_sq with h | h <;> omega
      subst hL'_eq_L2
      exact ⟨hL'K, Or.inr ⟨hmet_L', βs, hβsK, hmet_βs, y, hyR, hmet_y, hy_βs, by rw [hy_L']; decide⟩⟩
    · -- Case B: `metric w = 2S`, `8S = ∑ c_β^2 metric β`!
      rw [hmetw2S] at hsum_w
      -- Subcase B-short: if there exists ANY short `βs ∈ supp(w)` (`metric βs = S`), then `⟨w, βs^∨⟩ = ±2`
      -- and `w` (or `-w`) DIRECTLY witnesses `GoodK L₂`!
      by_cases hex_short : ∃ βs ∈ d.cascade, Lattice.pair w (d.coroot βs) ≠ 0 ∧ d.metric βs βs = S
      · obtain ⟨βs, hβsK, hw_βs, hmet_βs⟩ := hex_short
        have hβsr := d.recursion.subset hβsK
        have hβss : βs ∈ d.signedRoots := (d.mem_signedRoots βs).mpr (Or.inl hβsr)
        have hne_w_βs : w ≠ βs := fun h => by rw [h, hmet_βs] at hmetw2S; omega
        have hne_w_nβs : w ≠ -βs := fun h => by
          rw [h, d.metric_neg, metric_neg_right, neg_neg, hmet_βs] at hmetw2S; omega
        have hbd := pair_prod_le_three hs.support hnod hβss ((mem_negatedRoots d).mp hwR).1 hne_w_βs hne_w_nβs
        rw [signedCoroot_eq_pos hβsr] at hbd
        have h1 := d.metric_pair hβsr w
        have h2 := signedCoroot_metric_pair d ((mem_negatedRoots d).mp hwR).1 βs
        rw [hmet_βs] at h1; rw [hmetw2S, d.metric_symm βs w] at h2
        have hrel : Lattice.pair w (d.coroot βs) = 2 * Lattice.pair βs (signedCoroot d w) :=
          mul_right_cancel₀ hSpos.ne' (by linarith only [h1, h2])
        have hpm2 : Lattice.pair w (d.coroot βs) = 2 ∨ Lattice.pair w (d.coroot βs) = -2 := by
          have hb_ne : Lattice.pair βs (signedCoroot d w) ≠ 0 := fun h0 => hw_βs (by rw [hrel, h0]; ring)
          have h1' : 2 * (Lattice.pair βs (signedCoroot d w)) ^ 2 ≤ 3 := by
            have := hbd.2; rw [hrel] at this; linarith only [this]
          have hge1 : 1 ≤ (Lattice.pair βs (signedCoroot d w)) ^ 2 := by
            have := Int.one_le_abs hb_ne
            have hsq : |Lattice.pair βs (signedCoroot d w)| ^ 2 = (Lattice.pair βs (signedCoroot d w)) ^ 2 := sq_abs _
            nlinarith only [this, hsq]
          have hsq1 : (Lattice.pair βs (signedCoroot d w)) ^ 2 = 1 := by omega
          rcases sq_eq_one_iff.mp hsq1 with h | h <;> rw [h] at hrel <;> [left; right] <;> omega
        rcases hpm2 with hp2 | hm2
        · exact ⟨hL₂K, Or.inr ⟨hL₂2S, βs, hβsK, hmet_βs, w, hwR, hmetw2S, hp2, hw2⟩⟩
        · exact ⟨hL₂K, Or.inr ⟨hL₂2S, βs, hβsK, hmet_βs, -w, neg_mem_negatedRoots hwR,
            by rw [d.metric_neg, metric_neg_right, neg_neg, hmetw2S],
            by rw [neg_pair, hm2]; decide, by rw [neg_pair]; exact neg_ne_zero.mpr hw2⟩⟩
      · -- Subcase B4: EVERY `β ∈ supp(w)` has `metric β = 2S` (hence `|⟨w, β^∨⟩| = 1`, 4 roots)!
        push Not at hex_short
        have hmetL₁_2S : d.metric L₁ L₁ = 2 * S := by
          rcases htwo L₁ hL₁R hscL₁ with h | h
          · exact (hex_short L₁ hL₁K hw1 h).elim
          · exact h
        have hall_long : ∀ β ∈ d.cascade, Lattice.pair w (d.coroot β) ≠ 0 →
            d.metric β β = 2 * S ∧ (Lattice.pair w (d.coroot β)) ^ 2 = 1 := by
          intro β hβK hne
          have hβR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβK)
          have hmet_β : d.metric β β = 2 * S := by
            rcases htwo β hβR (hscw.trans (hsupp_comp hwR hβK hne)) with h | h
            · exact (hex_short β hβK hne h).elim
            · exact h
          refine ⟨hmet_β, ?_⟩
          have hw_ne_pm : ∀ β' ∈ d.cascade, w ≠ β' ∧ w ≠ -β' := fun β' hβ'K => by
            constructor
            · intro hw'
              rw [hw'] at hw1 hw2
              by_cases h1' : β' = L₁
              · rw [h1'] at hw2; exact hw2 (hex.orthogonal hw hL₁K hL₂K h12)
              · exact hw1 (hex.orthogonal hw hβ'K hL₁K h1')
            · intro hw'
              rw [hw', neg_pair] at hw1 hw2
              by_cases h1' : β' = L₁
              · rw [h1'] at hw2; exact hw2 (by rw [hex.orthogonal hw hL₁K hL₂K h12, neg_zero])
              · exact hw1 (by rw [hex.orthogonal hw hβ'K hL₁K h1', neg_zero])
          have hβr := d.recursion.subset hβK
          have hβs : β ∈ d.signedRoots := (d.mem_signedRoots β).mpr (Or.inl hβr)
          have hbd := pair_prod_le_three hs.support hnod hβs ((mem_negatedRoots d).mp hwR).1
            (hw_ne_pm β hβK).1 (hw_ne_pm β hβK).2
          rw [signedCoroot_eq_pos hβr] at hbd
          have h1 := d.metric_pair hβr w
          have h2 := signedCoroot_metric_pair d ((mem_negatedRoots d).mp hwR).1 β
          rw [hmet_β] at h1; rw [hmetw2S, d.metric_symm β w] at h2
          have heq : Lattice.pair β (signedCoroot d w) = Lattice.pair w (d.coroot β) :=
            mul_right_cancel₀ (by omega : 2 * S ≠ 0) (by linarith only [h1, h2])
          rw [heq] at hbd
          have hge1 : 1 ≤ (Lattice.pair w (d.coroot β)) ^ 2 := by
            have := Int.one_le_abs hne
            have hsq : |Lattice.pair w (d.coroot β)| ^ 2 = (Lattice.pair w (d.coroot β)) ^ 2 := sq_abs _
            nlinarith only [this, hsq]
          have hle3 : (Lattice.pair w (d.coroot β)) ^ 2 ≤ 3 := by simpa [sq] using hbd.2
          have hsq1 : (Lattice.pair w (d.coroot β)) ^ 2 = 1 := by
            by_contra hne1
            have habs2 : 2 ≤ |Lattice.pair w (d.coroot β)| := by
              have := Int.one_le_abs hne
              by_contra hlt
              have h1' : |Lattice.pair w (d.coroot β)| = 1 := by omega
              exact hne1 (by rw [← sq_abs, h1']; norm_num)
            have hsq4 : 4 ≤ (Lattice.pair w (d.coroot β)) ^ 2 := by
              have hsq : |Lattice.pair w (d.coroot β)| ^ 2 = (Lattice.pair w (d.coroot β)) ^ 2 := sq_abs _
              nlinarith only [habs2, hsq]
            omega
          exact hsq1
        obtain ⟨βs, hβsK, hmet_βs, L', hL'K, hne_L'_L1, hmet_L', hsigns⟩ :=
          hgood_witness hscL₁ hGL₁ hmetL₁_2S
        -- First check `L' ∈ supp(w)` by `2 ∤ ±1` on `⟨w, y^∨⟩`!
        have hw_L' : Lattice.pair w (d.coroot L') ≠ 0 := by
          intro hwL'0
          obtain ⟨y, hyR, hmet_y, _, _, hy_L1, hy_L', hy_rest0⟩ :=
            hsigns 1 1 (Or.inl rfl) (Or.inl rfl)
          have hbil := negatedRoots_metric_bilinear hex hw hwR hyR
          have hsub : {L₁} ⊆ d.cascade := Finset.singleton_subset_iff.mpr hL₁K
          rw [← Finset.sum_subset hsub (fun z hz hnot => by
            have hz1 : z ≠ L₁ := Finset.notMem_singleton.mp hnot
            by_cases hzs : z = βs
            · subst z
              have hw0 : Lattice.pair w (d.coroot βs) = 0 := by
                by_contra hne; exact hex_short βs hβsK hne hmet_βs
              rw [hw0, zero_mul, zero_mul]
            · by_cases hz' : z = L'
              · subst z; rw [hwL'0, zero_mul, zero_mul]
              · rw [hy_rest0 z hz hzs hz1 hz', mul_zero, zero_mul]),
            Finset.sum_singleton, hy_L1, mul_one, hmetL₁_2S] at hbil
          have hpy := signedCoroot_metric_pair d ((mem_negatedRoots d).mp hyR).1 w
          rw [hmet_y] at hpy
          have hdiv : 2 * Lattice.pair w (signedCoroot d y) = Lattice.pair w (d.coroot L₁) :=
            mul_right_cancel₀ hSpos.ne' (by linarith only [hbil, hpy])
          rcases sq_eq_one_iff.mp (hall_long L₁ hL₁K hw1).2 with h | h <;> omega
        by_cases hL'2 : L' = L₂
        · subst hL'2
          obtain ⟨y, hyR, hmet_y, _, hy_βs, _, hy_L', _⟩ := hsigns 1 1 (Or.inl rfl) (Or.inl rfl)
          exact ⟨hL'K, Or.inr ⟨hmet_L', βs, hβsK, hmet_βs, y, hyR, hmet_y, hy_βs, by rw [hy_L']; decide⟩⟩
        -- Choose `y` with signs matching `w` on `L₁` and `L'` so `⟨y, w^∨⟩ = 1` and `y' := y - w ∈ R` witnesses `GoodK L₂`!
        have hw1_pm := sq_eq_one_iff.mp (hall_long L₁ hL₁K hw1).2
        have hw'_pm := sq_eq_one_iff.mp (hall_long L' hL'K hw_L').2
        obtain ⟨y, hyR, hmet_y, _, hy_βs, hy_L1, hy_L', hy_rest0⟩ :=
          hsigns (Lattice.pair w (d.coroot L₁)) (Lattice.pair w (d.coroot L')) hw1_pm hw'_pm
        have hbil := negatedRoots_metric_bilinear hex hw hwR hyR
        have hsub : {L₁, L'} ⊆ d.cascade := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub (fun z hz hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hzs : z = βs
          · subst z
            have hw0 : Lattice.pair w (d.coroot βs) = 0 := by
              by_contra hne; exact hex_short βs hβsK hne hmet_βs
            rw [hw0, zero_mul, zero_mul]
          · rw [hy_rest0 z hz hzs hnot.1 hnot.2, mul_zero, zero_mul]),
          Finset.sum_pair hne_L'_L1.symm, hy_L1, hy_L', hmetL₁_2S, hmet_L'] at hbil
        have hsq1 : Lattice.pair w (d.coroot L₁) * Lattice.pair w (d.coroot L₁) = 1 := by
          simpa [sq] using (hall_long L₁ hL₁K hw1).2
        have hsq' : Lattice.pair w (d.coroot L') * Lattice.pair w (d.coroot L') = 1 := by
          simpa [sq] using (hall_long L' hL'K hw_L').2
        have hbil4 : 4 * d.metric w y = 4 * S := by
          rw [hbil]
          have h1 : Lattice.pair w (d.coroot L₁) * Lattice.pair w (d.coroot L₁) * (2 * S) = 2 * S := by
            rw [hsq1, one_mul]
          have h2 : Lattice.pair w (d.coroot L') * Lattice.pair w (d.coroot L') * (2 * S) = 2 * S := by
            rw [hsq', one_mul]
          linarith only [h1, h2]
        have hpair_yw : Lattice.pair y (signedCoroot d w) = 1 := by
          have hp := signedCoroot_metric_pair d ((mem_negatedRoots d).mp hwR).1 y
          rw [hmetw2S, d.metric_symm y w] at hp
          exact mul_right_cancel₀ hSpos.ne' (by linarith only [hbil4, hp])
        set y' := signedReflection d w y
        have hy's : y' ∈ d.signedRoots := by
          unfold y' signedReflection
          rcases (d.mem_signedRoots w).mp ((mem_negatedRoots d).mp hwR).1 with hwp | hwn
          · rw [signedCoroot_eq_pos hwp, ← d.reflection_apply]
            exact rootReflection_mem_signedRoots p hs hwp ((mem_negatedRoots d).mp hyR).1
          · rw [signedCoroot_eq_neg hs.support hwn, pair_neg_right, neg_smul, sub_neg_eq_add]
            have heq : y + Lattice.pair y (d.coroot (-w)) • w = d.rootReflection (-w) y := by
              rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
            rw [heq]; exact rootReflection_mem_signedRoots p hs hwn ((mem_negatedRoots d).mp hyR).1
        have hy'_eq : y' = y - w := by rw [show y' = signedReflection d w y from rfl, signedReflection, hpair_yw, one_smul]
        have hy'R : y' ∈ negatedRoots d := (mem_negatedRoots d).mpr ⟨hy's, by
          rw [hy'_eq, map_sub, ((mem_negatedRoots d).mp hyR).2, ((mem_negatedRoots d).mp hwR).2]; abel⟩
        have hmet_y' : d.metric y' y' = 2 * S := by
          unfold y' signedReflection
          rcases (d.mem_signedRoots w).mp ((mem_negatedRoots d).mp hwR).1 with hwp | hwn
          · rw [signedCoroot_eq_pos hwp, ← d.reflection_apply, d.metric_invariant hwp, hmet_y]
          · rw [signedCoroot_eq_neg hs.support hwn, pair_neg_right, neg_smul, sub_neg_eq_add]
            have heq : y + Lattice.pair y (d.coroot (-w)) • w = d.rootReflection (-w) y := by
              rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
            rw [heq, d.metric_invariant hwn, hmet_y]
        have hy'_βs : Lattice.pair y' (d.coroot βs) = 2 := by
          have hw_βs0 : Lattice.pair w (d.coroot βs) = 0 := by
            by_contra hne; exact hex_short βs hβsK hne hmet_βs
          rw [hy'_eq, sub_pair, hy_βs, hw_βs0, sub_zero]
        have hy'_L2 : Lattice.pair y' (d.coroot L₂) ≠ 0 := by
          have hne_βs_L2 : L₂ ≠ βs := fun h => by rw [h, hmet_βs] at hL₂2S; omega
          rw [hy'_eq, sub_pair, hy_rest0 L₂ hL₂K hne_βs_L2 (Ne.symm h12) (Ne.symm hL'2), zero_sub]
          exact neg_ne_zero.mpr hw2
        exact ⟨hL₂K, Or.inr ⟨hL₂2S, βs, hβsK, hmet_βs, y', hy'R, hmet_y', hy'_βs, hy'_L2⟩⟩
  -- Propagate `∃ L ∈ supp(u), GoodK L` along `SameComponent d` from `β₀` to `b`!
  obtain ⟨β₀, hβ₀K, hsc_b_β₀, hβ₀_notlong⟩ := hshort
  have hβ₀R := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβ₀K)
  have hmet_β₀ : d.metric β₀ β₀ = S := by
    rcases htwo β₀ hβ₀R hsc_b_β₀ with hS | h2S
    · exact hS
    · exfalso; apply hβ₀_notlong
      intro δ hδR hδsc
      rcases htwo δ hδR (hsc_b_β₀.trans hδsc) with h | h <;> omega
  have hprop : ∀ {u : F.P}, SameComponent d β₀ u →
      ∀ L ∈ d.cascade, Lattice.pair u (d.coroot L) ≠ 0 → GoodK L := by
    intro u hsc_u
    induction hsc_u with
    | refl =>
      intro L hLK hne
      have hL_eq : L = β₀ := by
        by_contra hne'
        exact hne (hex.orthogonal hw hβ₀K hLK (Ne.symm hne'))
      subst hL_eq
      exact ⟨hβ₀K, Or.inl hmet_β₀⟩
    | @tail x y hsc_x hstep ih =>
      -- `metric x y ≠ 0` ⇒ `∃ L₁ ∈ d.cascade` in BOTH `supp(x)` and `supp(y)`!
      have hbil := negatedRoots_metric_bilinear hex hw hstep.1 hstep.2.1
      have hex_common : ∃ L₁ ∈ d.cascade,
          Lattice.pair x (d.coroot L₁) ≠ 0 ∧ Lattice.pair y (d.coroot L₁) ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : ∑ β ∈ d.cascade, Lattice.pair x (d.coroot β) * Lattice.pair y (d.coroot β) * d.metric β β = 0 :=
          Finset.sum_eq_zero fun β hβK => by
            by_cases hx0 : Lattice.pair x (d.coroot β) = 0
            · rw [hx0, zero_mul, zero_mul]
            · rw [hall β hβK hx0, mul_zero, zero_mul]
        rw [h0] at hbil
        exact hstep.2.2 (by omega)
      obtain ⟨L₁, hL₁K, hx1, hy1⟩ := hex_common
      have hGL₁ : GoodK L₁ := ih L₁ hL₁K hx1
      have hscy : SameComponent d b y := hsc_b_β₀.trans (hsc_x.trans (SameComponent.step hstep.1 hstep.2.1 hstep.2.2))
      intro L₂ hL₂K hy2
      exact hgood_supp hstep.2.1 hscy hL₁K hL₂K hy1 hy2 hGL₁
  -- Apply `hprop` to `b` and `b₁`!
  have hb_b1_ne : Lattice.pair b (d.coroot b₁) ≠ 0 := by
    have hm := d.metric_pair hb₁r b
    rw [hmet_b_b1, hmet1] at hm
    have : Lattice.pair b (d.coroot b₁) = -1 := mul_right_cancel₀ hSpos.ne' (by linarith only [hm])
    omega
  have hGb₁ : GoodK b₁ := hprop hsc_b_β₀.symm b₁ hb₁K hb_b1_ne
  obtain ⟨βs, hβsK, hmet_βs, L', hL'K, hne_L'_b1, hmet_L', hsigns⟩ :=
    hgood_witness (SameComponent.step hb hb₁R (by omega)) hGb₁ hmet1
  -- Show `L' = b₂` by `2 ∤ -1` on `⟨b, y^∨⟩`, then produce `y = b + βs` and reflect by `s_{βs}` to get `b - βs ∈ Φ`!
  have hb_b1 : Lattice.pair b (d.coroot b₁) = -1 := by
    have hm := d.metric_pair hb₁r b; rw [hmet_b_b1, hmet1] at hm
    exact mul_right_cancel₀ hSpos.ne' (by linarith only [hm])
  have hb_b2 : Lattice.pair b (d.coroot b₂) = -1 := by
    have h1 := d.metric_smul (2 : ℤ) b b₂
    rw [h2b, d.metric_sub, d.metric_neg] at h1
    have horth := hex.orthogonal hw hb₁K hb₂K hne12
    have hm0' := d.metric_pair hb₂r b₁; rw [horth, zero_mul] at hm0'
    have hm0 : d.metric b₁ b₂ = 0 := by omega
    rw [hm0, neg_zero, zero_sub, hmet2] at h1
    have hm := d.metric_pair hb₂r b; rw [hmet2] at hm
    exact mul_right_cancel₀ hSpos.ne' (by linarith only [h1, hm])
  have hb_rest0 : ∀ β ∈ d.cascade, β ≠ b₁ → β ≠ b₂ → Lattice.pair b (d.coroot β) = 0 := by
    intro β hβK h1 h2
    have h1' := d.metric_smul (2 : ℤ) b β
    rw [h2b, d.metric_sub, d.metric_neg] at h1'
    have hβr := d.recursion.subset hβK
    have hm1 := d.metric_pair hβr b₁; rw [hex.orthogonal hw hb₁K hβK h1.symm, zero_mul] at hm1
    have hm2 := d.metric_pair hβr b₂; rw [hex.orthogonal hw hb₂K hβK h2.symm, zero_mul] at hm2
    have hmb := d.metric_pair hβr b
    have hβpos := d.metric_pos ((d.positive β).mp hβr).1
    have h0 : Lattice.pair b (d.coroot β) * d.metric β β = 0 := by omega
    exact (mul_eq_zero.mp h0).resolve_right hβpos.ne'
  have hL'_eq_b2 : L' = b₂ := by
    by_contra hne_L'2
    obtain ⟨y, hyR, hmet_y, _, _, hy_b1, _, hy_rest0⟩ := hsigns 1 1 (Or.inl rfl) (Or.inl rfl)
    have hbil := negatedRoots_metric_bilinear hex hw hb hyR
    have hsub : {b₁} ⊆ d.cascade := Finset.singleton_subset_iff.mpr hb₁K
    rw [← Finset.sum_subset hsub (fun z hz hnot => by
      have hz1 : z ≠ b₁ := Finset.notMem_singleton.mp hnot
      by_cases hz2 : z = b₂
      · subst z
        have hne_βs_b2 : b₂ ≠ βs := fun h => by rw [h, hmet_βs] at hmet2; omega
        rw [hy_rest0 b₂ hb₂K hne_βs_b2 hne12.symm (Ne.symm hne_L'2), mul_zero, zero_mul]
      · rw [hb_rest0 z hz hz1 hz2, zero_mul, zero_mul]),
      Finset.sum_singleton, hb_b1, hy_b1, hmet1] at hbil
    have hpy := signedCoroot_metric_pair d ((mem_negatedRoots d).mp hyR).1 b
    rw [hmet_y] at hpy
    have hdiv : 2 * Lattice.pair b (signedCoroot d y) = -1 :=
      mul_right_cancel₀ hSpos.ne' (by linarith only [hbil, hpy])
    omega
  subst hL'_eq_b2
  obtain ⟨y, hyR, _, h2y, hy_βs, _, _, _⟩ := hsigns (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hy_eq : y = b + βs := by
    have h2eq : (2 : ℤ) • y = (2 : ℤ) • (b + βs) := by
      rw [h2y, smul_add, h2b, neg_one_smul, neg_one_smul]; abel
    have h0 : (2 : ℤ) • (y - (b + βs)) = 0 := by rw [smul_sub, h2eq, sub_self]
    have hmet0 : d.metric (y - (b + βs)) (y - (b + βs)) = 0 := by
      have hm := d.metric_smul (2 : ℤ) (y - (b + βs)) (y - (b + βs))
      rw [h0, metric_zero_left] at hm; omega
    have hd0 : y - (b + βs) = 0 := by
      by_contra hnz; have := d.metric_pos hnz; omega
    exact sub_eq_zero.mp hd0
  have hsr := rootReflection_mem_signedRoots p hs (d.recursion.subset hβsK) ((mem_negatedRoots d).mp hyR).1
  rw [d.reflection_apply, hy_βs, hy_eq] at hsr
  have heq : b + βs - (2 : ℤ) • βs = b - βs := by rw [two_zsmul]; abel
  rw [heq] at hsr
  exact ⟨βs, hβsK, hsr⟩

/-! #### Ordered upper-product weight projection lemma & `localAd_upper_SStar` -/

/-- Action of a partial upper cascade product `u_l := ∏_{i ∈ l} (p.member i).plus.u 1` on a weight
vector `x` of weight `a`:
1. Every nonzero weight component has weight `a + ∑_{i ∈ d.cascade} n_i • i` (`n_i : ℕ`).
2. `d.weightProj a (localAd u_l x) = x`.
3. For any `b` with `d.degree b = d.degree a + 2` (when `l.Nodup`):
   `d.weightProj b (localAd u_l x) = ∑ i ∈ l.toFinset, if b = a + i.val then G.model.ad x (p.member i).plus.vector else 0`. -/
theorem localAd_upperList_props (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (l : List d.cascade) (hnd : l.Nodup) {a : F.P} {x : G.lie} (hx : F.T.Weight a x) :
    let u := (l.map fun i => (p.member i).plus.u 1).prod
    (∀ c : F.P, d.weightProj c (localAd u x) ≠ 0 →
      ∃ f : d.cascade → ℕ, c = a + ∑ i : d.cascade, (f i : ℤ) • i.val) ∧
    d.weightProj a (localAd u x) = x ∧
    (∀ b : F.P, d.degree b = d.degree a + 2 →
      d.weightProj b (localAd u x) =
        ∑ i ∈ l.toFinset, if b = a + i.val then G.model.ad x (p.member i).plus.vector else 0) := by
  classical
  have hdeg_i : ∀ i : d.cascade, d.degree i.val = 2 := fun i => hex.degree_root hw i.val i.property
  have hdeg_shift : ∀ (f : d.cascade → ℕ),
      d.degree (a + ∑ i : d.cascade, (f i : ℤ) • i.val) =
        d.degree a + 2 * (∑ i : d.cascade, (f i : ℤ)) := by
    intro f
    rw [d.degree_add]
    congr 1
    rw [Data.degree, sum_pair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pair]; change (f i : ℤ) * d.degree i.val = _; rw [hdeg_i i]; ring
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, localAd_one, List.toFinset_nil, Finset.sum_empty]
    refine ⟨fun c hc => ?_, d.weightProj_same hx, fun b hb => ?_⟩
    · have hca : c = a := by
        by_contra hne; exact hc (d.weightProj_other hne hx)
      exact ⟨0, by simp [hca]⟩
    · exact d.weightProj_other (fun h => by rw [h] at hb; omega) hx
  | @cons j l ih =>
    obtain ⟨hj_not, hl_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih_supp, ih_a, ih_step⟩ := ih hl_nd
    set ul := (l.map fun i => (p.member i).plus.u 1).prod
    set q := (p.member j).plus
    set y := localAd ul x
    have hu_eq : localAd (((j :: l).map fun i => (p.member i).plus.u 1).prod) x =
        localAd (q.u 1) y := by
      rw [List.map_cons, List.prod_cons, localAd_mul]
    dsimp only
    rw [hu_eq]
    -- Helper: for any `c`, `d.weightProj c (localAd (q.u 1) y) = ∑ n < N, q.term (d.weightProj (c - n • j) y) n`
    obtain ⟨N, hN2, hexp⟩ := q.expansion y
    have hproj_y : ∀ c : F.P, d.weightProj c (localAd (q.u 1) y) =
        ∑ n ∈ Finset.range N, q.term (d.weightProj (c - (n : ℤ) • j.val) y) n := fun c => by
      rw [hexp 1, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [one_pow, one_smul, parameter_term_weightProj]
    have hdeg_ge : ∀ c : F.P, d.weightProj c y ≠ 0 → d.degree a ≤ d.degree c := fun c hc => by
      obtain ⟨f, rfl⟩ := ih_supp c hc
      rw [hdeg_shift f]
      have hnn : 0 ≤ ∑ i : d.cascade, (f i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
      omega
    refine ⟨?_, ?_, ?_⟩
    · -- Part 1: support
      intro c hc
      rw [hproj_y c] at hc
      have hex_n : ∃ n ∈ Finset.range N, q.term (d.weightProj (c - (n : ℤ) • j.val) y) n ≠ 0 := by
        by_contra hall; push Not at hall
        exact hc (Finset.sum_eq_zero hall)
      obtain ⟨n, _, hnz⟩ := hex_n
      have hy_nz : d.weightProj (c - (n : ℤ) • j.val) y ≠ 0 := fun h0 =>
        hnz (by rw [h0, parameter_term_zero_vec])
      obtain ⟨f, hf⟩ := ih_supp _ hy_nz
      refine ⟨Function.update f j (f j + n), ?_⟩
      have hsum_upd : ∑ i : d.cascade, ((Function.update f j (f j + n) i : ℕ) : ℤ) • i.val =
          (∑ i : d.cascade, (f i : ℤ) • i.val) + (n : ℤ) • j.val := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ (fun i : d.cascade => (f i : ℤ) • i.val) (Finset.mem_univ j)]
        have hrest : ∑ i ∈ Finset.univ.erase j, ((Function.update f j (f j + n) i : ℕ) : ℤ) • i.val =
            ∑ i ∈ Finset.univ.erase j, (f i : ℤ) • i.val :=
          Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest, Function.update_self, Nat.cast_add, add_smul]; abel
      rw [hsum_upd, ← add_assoc, ← hf, sub_add_cancel]
    · -- Part 2: weight `a`
      rw [hproj_y a, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · rw [Nat.cast_zero, zero_smul, sub_zero, q.term_zero, ih_a]
      · intro n _ hn0
        have hzero : d.weightProj (a - (n : ℤ) • j.val) y = 0 := by
          by_contra hnz
          have hge := hdeg_ge _ hnz
          have hdeg_sub : d.degree (a - (n : ℤ) • j.val) = d.degree a - 2 * (n : ℤ) := by
            rw [Data.degree, sub_pair, smul_pair]
            change d.degree a - (n : ℤ) * d.degree j.val = _
            rw [hdeg_i j]; ring
          omega
        rw [hzero, parameter_term_zero_vec]
    · -- Part 3: weight `b` with `d.degree b = d.degree a + 2`
      intro b hb
      rw [hproj_y b]
      have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have h1_mem : 1 ∈ (Finset.range N).erase 0 :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem]
      have hrest0 : ∑ n ∈ ((Finset.range N).erase 0).erase 1,
          q.term (d.weightProj (b - (n : ℤ) • j.val) y) n = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn1 : n ≠ 1 := Finset.ne_of_mem_erase hn
        have hn0 : n ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hn)
        have hzero : d.weightProj (b - (n : ℤ) • j.val) y = 0 := by
          by_contra hnz
          have hge := hdeg_ge _ hnz
          have hdeg_sub : d.degree (b - (n : ℤ) • j.val) = d.degree b - 2 * (n : ℤ) := by
            rw [Data.degree, sub_pair, smul_pair]
            change d.degree b - (n : ℤ) * d.degree j.val = _
            rw [hdeg_i j]; ring
          omega
        rw [hzero, parameter_term_zero_vec]
      rw [hrest0, add_zero, Nat.cast_zero, zero_smul, sub_zero, q.term_zero, ih_step b hb,
        Nat.cast_one, one_smul, q.term_one, List.toFinset_cons,
        Finset.sum_insert (fun h => hj_not (List.mem_toFinset.mp h)), add_comm]
      congr 1
      by_cases hbj : b = a + j.val
      · rw [ite_eq_left hbj, hbj, add_sub_cancel_right, ih_a]
      · rw [ite_eq_right hbj]
        have hzero : d.weightProj (b - j.val) y = 0 := by
          by_contra hnz
          obtain ⟨f, hf⟩ := ih_supp _ hnz
          have hdeg_eq := hdeg_shift f
          rw [← hf] at hdeg_eq
          have hdeg_sub : d.degree (b - j.val) = d.degree a := by
            rw [Data.degree, sub_pair]; change d.degree b - d.degree j.val = _; rw [hdeg_i j]; omega
          have hsum0 : ∑ i : d.cascade, (f i : ℤ) = 0 := by omega
          have hf0 : ∀ i : d.cascade, f i = 0 := fun i => by
            have hle := Finset.single_le_sum (f := fun k : d.cascade => (f k : ℤ))
              (fun k _ => Int.natCast_nonneg _) (Finset.mem_univ i)
            omega
          have heq_a : b - j.val = a := by simp [hf, hf0]
          exact hbj (sub_eq_iff_eq_add.mp heq_a)
        rw [hzero, ad_comm, map_zero]

/-- **Equation `eq:fixed-curve` (`baseline/cohomology.tex` L1220)**:
`localAd (p.upperProduct 1) (SStar fr) = (p.curve hstr).tangent + ∑ α ∈ weightNeg4 d, fr.E α`! -/
theorem localAd_upper_SStar (red : G.Reductive) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest) :
    localAd (p.upperProduct 1) (SStar fr) =
      (p.curve (hs.support.strong p)).tangent + ∑ α ∈ weightNeg4 d, fr.E α := by
  classical
  have hstr : p.Strong := hs.support.strong p
  set u := p.upperProduct 1
  set w := localAd u (SStar fr)
  set X := (p.curve hstr).tangent
  set X4 := ∑ α ∈ weightNeg4 d, fr.E α
  -- Show `X = ∑ β ∈ d.cascade, fr.E (-β)`!
  have hX_eq : X = ∑ β ∈ d.cascade, fr.E (-β) := by
    rw [show X = (p.curve hstr).tangent from rfl, ← p.tangent_sum hstr]
    refine Finset.sum_congr rfl fun β hβK => ?_
    have hβpos := cascade_mem_posNegatedRoots hex hw hβK
    rw [p.vectors_eq (d.recursion.subset hβK), fr.E_neg_pos hs.support hβpos,
      fr.cascade_eq ⟨β, hβK⟩ hβpos]
  -- Show `w` is fixed by `(p.member i).minus.u t` for ALL `i : d.cascade, t : K`!
  have hw_fix : ∀ (i : d.cascade) (t : K), localAd ((p.member i).minus.u t) w = w := fun i t => by
    dsimp only [w, u]
    rw [← localAd_mul, ← upper_conj_q hstr i t, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
      localAd_mul]
    congr 1
    have hβpos := cascade_mem_posNegatedRoots hex hw i.property
    rw [← fr.cascade_eq i hβpos]
    exact localAd_q_SStar fr red hs hnod hrank hex hw hβpos t
  -- Helper: `u` applied to `SStar fr` via `localAd_upperList_props` on `d.order`!
  have horder_nd : d.order.Nodup := d.ordered_nodup d.ordered
  have horder_fin : d.order.toFinset = Finset.univ := d.order_finset
  have hu_props := fun {a : F.P} {x : G.lie} (hx : F.T.Weight a x) =>
    localAd_upperList_props (p := p) hex hw d.order horder_nd hx
  have hdeg_i : ∀ i : d.cascade, d.degree i.val = 2 := fun i => hex.degree_root hw i.val i.property
  have hdeg_sum : ∀ (a : F.P) (f : d.cascade → ℕ),
      d.degree (a + ∑ i : d.cascade, (f i : ℤ) • i.val) =
        d.degree a + 2 * (∑ i : d.cascade, (f i : ℤ)) := fun a f => by
    rw [d.degree_add]
    congr 1
    rw [Data.degree, sum_pair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pair]; change (f i : ℤ) * d.degree i.val = _; rw [hdeg_i i]; ring
  -- Helper: `localAd u (dEta p)` has weight `0` component `dEta p`, and every other nonzero component has `d.degree ≥ 2`!
  have hdEta_props := hu_props (dEta_weight_zero p)
  -- Helper: `d.weightProj b (X + X4)` for any `b`!
  have hrhs_proj : ∀ b : F.P, d.weightProj b (X + X4) =
      (if -b ∈ d.cascade then fr.E b else 0) + (if b ∈ weightNeg4 d then fr.E b else 0) := by
    intro b
    rw [map_add, hX_eq, map_sum, map_sum]
    congr 1
    · have h1 : ∀ β ∈ d.cascade, d.weightProj b (fr.E (-β)) = if b = -β then fr.E b else 0 := fun β hβK => by
        have hβR := neg_mem_negatedRoots (posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβK))
        by_cases h : b = -β
        · rw [ite_eq_left h, h, d.weightProj_same (fr.E_weight hβR)]
        · rw [ite_eq_right h, d.weightProj_other h (fr.E_weight hβR)]
      rw [Finset.sum_congr rfl h1]
      by_cases hmb : -b ∈ d.cascade
      · rw [ite_eq_left hmb, Finset.sum_eq_single (-b)]
        · rw [ite_eq_left (neg_neg b).symm]
        · intro β _ hne; rw [ite_eq_right (fun h => hne (by rw [h, neg_neg]))]
        · intro hnot; exact (hnot hmb).elim
      · rw [ite_eq_right hmb]
        refine Finset.sum_eq_zero fun β hβK => ?_
        rw [ite_eq_right (fun h => hmb (by rw [h, neg_neg]; exact hβK))]
    · have h1 : ∀ α ∈ weightNeg4 d, d.weightProj b (fr.E α) = if b = α then fr.E b else 0 := fun α hα => by
        have hαR := (Finset.mem_filter.mp hα).1
        by_cases h : b = α
        · rw [ite_eq_left h, h, d.weightProj_same (fr.E_weight hαR)]
        · rw [ite_eq_right h, d.weightProj_other h (fr.E_weight hαR)]
      rw [Finset.sum_congr rfl h1]
      by_cases hb4 : b ∈ weightNeg4 d
      · rw [ite_eq_left hb4, Finset.sum_eq_single b]
        · rw [ite_eq_left rfl]
        · intro α _ hne; rw [ite_eq_right hne.symm]
        · intro hnot; exact (hnot hb4).elim
      · rw [ite_eq_right hb4]
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [ite_eq_right (fun h => hb4 (by rwa [h]))]
  -- Prove `d.weightProj b (w + (X + X4)) = 0` for EVERY `b : F.P`!
  suffices hall : ∀ b : F.P, d.weightProj b w = d.weightProj b (X + X4) by
    have hsum0 : w + (X + X4) = 0 := by
      rw [← d.adSplit.sum_proj (w + (X + X4))]
      refine Finset.sum_eq_zero fun b _ => ?_
      change d.weightProj b (w + (X + X4)) = 0
      rw [map_add, hall b, lie_add_self]
    have h := congrArg (· + (X + X4)) hsum0
    rwa [zero_add, add_assoc, lie_add_self, add_zero] at h
  intro b
  -- First handle `b = 0`!
  by_cases hb0 : b = 0
  · subst hb0
    have hrhs0 : d.weightProj 0 (X + X4) = 0 := by
      rw [hrhs_proj]
      have h1 : -(0 : F.P) ∉ d.cascade := fun h => ((d.positive 0).mp (d.recursion.subset (by simpa using h))).1 rfl
      have h2 : (0 : F.P) ∉ weightNeg4 d := fun h => d.signedRoot_ne ⟨0, ((mem_weightNeg4 d).mp h).1⟩ rfl
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    rw [hrhs0]
    dsimp only [w, u]
    rw [SStar, map_add, map_add, map_sum, map_sum]
    have hd0 : d.weightProj 0 (localAd (p.upperProduct 1) (dEta p)) = dEta p := hdEta_props.2.1
    rw [hd0]
    -- Show `∑ α ∈ RStar d, d.weightProj 0 (localAd u (fr.E α)) = dEta p`!
    have hsum_R : ∑ α ∈ RStar d, d.weightProj 0 (localAd (p.upperProduct 1) (fr.E α)) = dEta p := by
      have hterm : ∀ α ∈ RStar d, d.weightProj 0 (localAd (p.upperProduct 1) (fr.E α)) =
          if -α ∈ d.cascade then G.model.ad (fr.E α) (fr.E (-α)) else 0 := by
        intro α hαRS
        have hαR := (mem_RStar.mp hαRS).1
        have hα_props := hu_props (fr.E_weight hαR)
        have hbd := negatedRoots_degree_bounds d hex hαR
        have hev := negatedRoots_degree_even d red hαR
        have hdeg_cases : d.degree α = -4 ∨ d.degree α = -2 ∨ 0 ≤ d.degree α := by
          obtain ⟨k, hk⟩ := hev; omega
        rcases hdeg_cases with hd4 | hd2 | hd0
        · -- `d.degree α = -4`: cannot reach `0` (would give `α = -2β` or `α = -β₁ - β₂`)!
          have hnotK : -α ∉ d.cascade := fun h => by
            have := hex.degree_root hw (-α) h
            rw [Data.degree, neg_pair] at this; change -d.degree α = 2 at this; omega
          rw [ite_eq_right hnotK]
          by_contra hnz
          obtain ⟨f, hf⟩ := hα_props.1 0 hnz
          have hds := hdeg_sum α f
          rw [← hf, show d.degree (0 : F.P) = 0 from zero_pair d.η, hd4] at hds
          have hsumf : ∑ i : d.cascade, (f i : ℤ) = 2 := by omega
          have hα_eq : -α = ∑ i : d.cascade, (f i : ℤ) • i.val :=
            (eq_neg_of_add_eq_zero_right hf.symm).symm
          by_cases hex2 : ∃ i : d.cascade, f i = 2
          · obtain ⟨i, hi2⟩ := hex2
            have hrest0 : ∀ j : d.cascade, j ≠ i → f j = 0 := fun j hne => by
              have hle : ∑ k ∈ ({i, j} : Finset d.cascade), (f k : ℤ) ≤ ∑ k : d.cascade, (f k : ℤ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _)
                  (fun k _ _ => Int.natCast_nonneg (f k))
              rw [Finset.sum_pair hne.symm, hi2, hsumf] at hle; omega
            rw [Finset.sum_eq_single i (fun j _ hne => by rw [hrest0 j hne, Nat.cast_zero, zero_smul])
              (fun h => (h (Finset.mem_univ i)).elim), hi2] at hα_eq
            have h2i : -α = ((2 : ℕ) : ℤ) • i.val := hα_eq
            exact fr.E_ne_zero hs.support hnod (neg_mem_negatedRoots hαR)
              (hs.support.multiple hnod (d.recursion.subset i.property) 2 (by decide) _
                (h2i ▸ fr.E_weight (neg_mem_negatedRoots hαR)))
          · push Not at hex2
            have hle1 : ∀ i : d.cascade, f i ≤ 1 := fun i => by
              have hle := Finset.single_le_sum (f := fun k : d.cascade => (f k : ℤ))
                (fun k _ => Int.natCast_nonneg _) (Finset.mem_univ i)
              have hne2 := hex2 i; omega
            have hex1 : ∃ i : d.cascade, f i = 1 := by
              by_contra hall; push Not at hall
              have h0 : ∑ i : d.cascade, (f i : ℤ) = 0 := Finset.sum_eq_zero fun i _ => by
                have := hle1 i; have := hall i; omega
              omega
            obtain ⟨i, hi1⟩ := hex1
            have hex2' : ∃ j : d.cascade, j ≠ i ∧ f j = 1 := by
              by_contra hall; push Not at hall
              have h1 : ∑ k : d.cascade, (f k : ℤ) = 1 := by
                rw [Finset.sum_eq_single i (fun k _ hne => by
                  have := hle1 k; have := hall k hne; omega) (fun h => (h (Finset.mem_univ i)).elim), hi1]
                rfl
              omega
            obtain ⟨j, hji, hj1⟩ := hex2'
            have hrest0 : ∀ k : d.cascade, k ≠ i → k ≠ j → f k = 0 := fun k hki hkj => by
              have hsub : {i, j, k} ⊆ (Finset.univ : Finset d.cascade) := fun _ _ => Finset.mem_univ _
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => Int.natCast_nonneg (f z))
              rw [Finset.sum_insert (by simp [hji.symm, hki.symm]), Finset.sum_pair hkj.symm,
                hi1, hj1, hsumf] at hle; omega
            have hsub : {i, j} ⊆ (Finset.univ : Finset d.cascade) := fun _ _ => Finset.mem_univ _
            rw [← Finset.sum_subset hsub (fun k _ hnot => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              rw [hrest0 k hnot.1 hnot.2, Nat.cast_zero, zero_smul]),
              Finset.sum_pair hji.symm, hi1, hj1, Nat.cast_one] at hα_eq
            exact fr.E_ne_zero hs.support hnod (neg_mem_negatedRoots hαR)
              (hs.support.no_mix i.property j.property (fun h => hji (Subtype.ext h.symm))
                one_ne_zero one_ne_zero (hα_eq ▸ fr.E_weight (neg_mem_negatedRoots hαR)))
        · -- `d.degree α = -2`: single-step formula gives `G.model.ad (fr.E α) (fr.E (-α))` iff `-α ∈ K`!
          have hstep := hα_props.2.2 0 (by rw [show d.degree (0 : F.P) = 0 from zero_pair d.η, hd2]; norm_num)
          change d.weightProj 0 (localAd (p.upperProduct 1) (fr.E α)) = _ at hstep
          rw [horder_fin] at hstep
          rw [hstep]
          by_cases hmk : -α ∈ d.cascade
          · rw [ite_eq_left hmk, Finset.sum_eq_single ⟨-α, hmk⟩]
            · rw [ite_eq_left (add_neg_cancel α).symm, ← fr.cascade_eq ⟨-α, hmk⟩ (cascade_mem_posNegatedRoots hex hw hmk),
                fr.E_pos (cascade_mem_posNegatedRoots hex hw hmk)]
            · intro i _ hne
              rw [ite_eq_right (fun h => hne (Subtype.ext (by
                have := eq_neg_of_add_eq_zero_right h.symm; exact this)))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [ite_eq_right hmk]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [ite_eq_right (fun h => hmk (by
              have := eq_neg_of_add_eq_zero_right h.symm; rw [← this]; exact i.property))]
        · -- `0 ≤ d.degree α`: impossible to reach `0` (since `α ≠ 0`!)
          have hnotK : -α ∉ d.cascade := fun h => by
            have := hex.degree_root hw (-α) h
            rw [Data.degree, neg_pair] at this; change -d.degree α = 2 at this; omega
          rw [ite_eq_right hnotK]
          by_contra hnz
          obtain ⟨f, hf⟩ := hα_props.1 0 hnz
          have hds := hdeg_sum α f
          rw [← hf, show d.degree (0 : F.P) = 0 from zero_pair d.η] at hds
          have hnn : 0 ≤ ∑ i : d.cascade, (f i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
          have hf0 : ∀ i : d.cascade, f i = 0 := fun i => by
            have hle := Finset.single_le_sum (f := fun k : d.cascade => (f k : ℤ))
              (fun k _ => Int.natCast_nonneg _) (Finset.mem_univ i)
            omega
          have hα0 : α = 0 := by simp [hf0] at hf; exact hf.symm
          exact d.signedRoot_ne ⟨α, ((mem_negatedRoots d).mp hαR).1⟩ hα0
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (RStar d).filter (fun α => -α ∈ d.cascade) = d.cascade.image (fun β => -β) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, hmx⟩; exact ⟨-x, hmx, neg_neg x⟩
        · rintro ⟨β, hβK, rfl⟩; exact ⟨neg_cascade_mem_RStar hex hw hβK, by rwa [neg_neg]⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h => neg_inj.mp h), dEta, ← Finset.sum_attach d.cascade]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos := cascade_mem_posNegatedRoots hex hw i.property
      rw [neg_neg, fr.E_neg_pos hs.support hpos, fr.E_pos hpos, fr.cascade_eq i hpos,
        (p.member i).coroot_bracket (d.recursion.subset i.property)]
    rw [hsum_R, lie_add_self]
  -- Now `b ≠ 0`! First handle `b ∉ negatedRoots d`!
  by_cases hbR : b ∈ negatedRoots d
  · -- `b ∈ negatedRoots d`: split on whether `∃ β ∈ d.cascade, 0 < ⟨b, β^∨⟩`!
    by_cases hpos_ex : ∃ β ∈ d.cascade, 0 < Lattice.pair b (d.coroot β)
    · obtain ⟨β, hβK, hpos_p⟩ := hpos_ex
      rw [fixed_by_neg_cascade_proj_zero fr hs hnod hrank hex hw hw_fix hbR hβK hpos_p, hrhs_proj]
      have h1 : -b ∉ d.cascade := fun hmb => by
        by_cases heq : -b = β
        · have hb_eq : b = -β := by rw [← heq, neg_neg]
          rw [hb_eq, neg_pair, (d.reflection β (d.recursion.subset hβK)).1] at hpos_p; omega
        · have := hex.orthogonal hw hmb hβK heq
          rw [neg_pair] at this; omega
      have h2 : b ∉ weightNeg4 d := fun hb4 => by
        have := (weightNeg4_pair_nonpos d hex hb4).1 β hβK; omega
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    · -- `∀ β ∈ d.cascade, ⟨b, β^∨⟩ ≤ 0`! Then `d.degree b ∈ {-4, -2}`!
      push Not at hpos_ex
      have hbd := negatedRoots_degree_bounds d hex hbR
      have hev := negatedRoots_degree_even d red hbR
      have hdeg_nonpos : d.degree b ≤ 0 := by
        rw [d.degree_sum]; exact Finset.sum_nonpos hpos_ex
      have hdeg_ne0 : d.degree b ≠ 0 := fun h0 => by
        rw [d.degree_sum] at h0
        have hall0 : ∀ β ∈ d.cascade, Lattice.pair b (d.coroot β) = 0 := fun β hβK => by
          have hle := Finset.single_le_sum (f := fun x => -Lattice.pair b (d.coroot x))
            (fun x hx => by have := hpos_ex x hx; omega) hβK
          rw [Finset.sum_neg_distrib, h0, neg_zero] at hle
          have := hpos_ex β hβK; omega
        have h2b0 := negatedRoots_twice_eq d hex hbR
        rw [Finset.sum_eq_zero fun β hβK => by rw [hall0 β hβK, zero_smul]] at h2b0
        have hb0' : b = 0 := by
          by_contra hnz
          have hm := d.metric_smul (2 : ℤ) b b
          rw [h2b0, metric_zero_left] at hm
          have := d.metric_pos hnz; omega
        exact hb0 hb0'
      have hdeg_cases : d.degree b = -4 ∨ d.degree b = -2 := by
        obtain ⟨k, hk⟩ := hev; omega
      -- For `d.degree b < 0`, `d.weightProj b (localAd u (dEta p)) = 0`!
      have hdEta_b0 : d.weightProj b (localAd u (dEta p)) = 0 := by
        by_contra hnz
        obtain ⟨f, hf⟩ := hdEta_props.1 b hnz
        have hds := hdeg_sum 0 f
        rw [← hf, show d.degree (0 : F.P) = 0 from zero_pair d.η] at hds
        have hnn : 0 ≤ ∑ i : d.cascade, (f i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
        omega
      rcases hdeg_cases with hb4_deg | hb2_deg
      · -- Case `d.degree b = -4` (`b ∈ weightNeg4 d ⊆ RStar d`):
        have hb4 : b ∈ weightNeg4 d := Finset.mem_filter.mpr ⟨hbR, hb4_deg⟩
        have hbRS : b ∈ RStar d := weightNeg4_mem_RStar hex hw hb4
        have hnotK : -b ∉ d.cascade := fun h => by
          have := hex.degree_root hw (-b) h
          rw [Data.degree, neg_pair] at this; change -d.degree b = 2 at this; omega
        rw [hrhs_proj, ite_eq_right hnotK, ite_eq_left hb4, zero_add]
        dsimp only [w]
        rw [SStar, map_add, map_add, hdEta_b0, zero_add, map_sum, map_sum,
          Finset.sum_eq_single b]
        · exact (hu_props (fr.E_weight hbR)).2.1
        · intro α hαRS hne
          by_contra hnz
          have hαR := (mem_RStar.mp hαRS).1
          obtain ⟨f, hf⟩ := (hu_props (fr.E_weight hαR)).1 b hnz
          have hds := hdeg_sum α f
          rw [← hf, hb4_deg] at hds
          have hαbd := negatedRoots_degree_bounds d hex hαR
          have hnn : 0 ≤ ∑ i : d.cascade, (f i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
          have hf0 : ∀ i : d.cascade, f i = 0 := fun i => by
            have hle := Finset.single_le_sum (f := fun k : d.cascade => (f k : ℤ))
              (fun k _ => Int.natCast_nonneg _) (Finset.mem_univ i)
            omega
          exact hne (by simp [hf0] at hf; exact hf.symm)
        · intro hnot; exact (hnot hbRS).elim
      · -- Case `d.degree b = -2`: split on `-b ∈ d.cascade` vs `-b ∉ d.cascade`!
        have hnot4 : b ∉ weightNeg4 d := fun h => by have := (Finset.mem_filter.mp h).2; omega
        dsimp only [w]
        rw [SStar, map_add, map_add, hdEta_b0, zero_add, map_sum, map_sum, hrhs_proj,
          ite_eq_right hnot4, add_zero]
        -- Compute each term `d.weightProj b (localAd u (fr.E α))`:
        -- ONLY `α = b` (`fr.E b` if `b ∈ RStar d`) or `α = b - β` (`β ∈ K`, `α ∈ R_{-4}`) contributes!
        have hterm_b : ∀ α ∈ RStar d, d.weightProj b (localAd u (fr.E α)) =
            (if α = b then fr.E b else 0) +
              ∑ i ∈ (Finset.univ : Finset d.cascade),
                if b = α + i.val then G.model.ad (fr.E α) (fr.E i.val) else 0 := by
          intro α hαRS
          have hαR := (mem_RStar.mp hαRS).1
          have hα_props := hu_props (fr.E_weight hαR)
          have hbd_α := negatedRoots_degree_bounds d hex hαR
          have hev_α := negatedRoots_degree_even d red hαR
          have hcases : d.degree α = -4 ∨ d.degree α = -2 ∨ 0 ≤ d.degree α := by
            obtain ⟨k, hk⟩ := hev_α; omega
          rcases hcases with hd4 | hd2 | hd0
          · have hne : α ≠ b := fun h => by rw [h, hb2_deg] at hd4; omega
            rw [ite_eq_right hne, zero_add]
            have hstep := hα_props.2.2 b (by omega)
            change d.weightProj b (localAd (p.upperProduct 1) (fr.E α)) = _ at hstep
            rw [horder_fin] at hstep
            change d.weightProj b (localAd (p.upperProduct 1) (fr.E α)) = _
            rw [hstep]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hpos := cascade_mem_posNegatedRoots hex hw i.property
            rw [← fr.cascade_eq i hpos, fr.E_pos hpos]
          · have hstep0 : ∑ i : d.cascade,
                (if b = α + i.val then G.model.ad (fr.E α) (fr.E i.val) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => ite_eq_right fun h => by
                have hd := congrArg d.degree h
                rw [d.degree_add, hb2_deg, hd2, hdeg_i i] at hd; omega
            rw [hstep0, add_zero]
            by_cases hαb : α = b
            · subst hαb; rw [ite_eq_left rfl]; exact hα_props.2.1
            · rw [ite_eq_right hαb]
              by_contra hnz
              obtain ⟨f, hf⟩ := hα_props.1 b hnz
              have hds := hdeg_sum α f
              rw [← hf, hb2_deg, hd2] at hds
              have hf0 : ∀ i : d.cascade, f i = 0 := fun i => by
                have hle := Finset.single_le_sum (f := fun k : d.cascade => (f k : ℤ))
                  (fun k _ => Int.natCast_nonneg _) (Finset.mem_univ i)
                omega
              exact hαb (by simp [hf0] at hf; exact hf.symm)
          · have hne : α ≠ b := fun h => by rw [h, hb2_deg] at hd0; omega
            have hstep0 : ∑ i : d.cascade,
                (if b = α + i.val then G.model.ad (fr.E α) (fr.E i.val) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => ite_eq_right fun h => by
                have hd := congrArg d.degree h
                rw [d.degree_add, hb2_deg, hdeg_i i] at hd; omega
            rw [ite_eq_right hne, hstep0, add_zero]
            by_contra hnz
            obtain ⟨f, hf⟩ := hα_props.1 b hnz
            have hds := hdeg_sum α f
            rw [← hf, hb2_deg] at hds
            have hnn : 0 ≤ ∑ i : d.cascade, (f i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
            omega
        rw [Finset.sum_congr rfl hterm_b, Finset.sum_add_distrib, Finset.sum_comm]
        have hdiag : ∑ α ∈ RStar d, (if α = b then fr.E b else 0) =
            if b ∈ RStar d then fr.E b else 0 := by
          rw [Finset.sum_ite_eq']
        have hstep_sum : ∑ i : d.cascade, ∑ α ∈ RStar d,
              (if b = α + i.val then G.model.ad (fr.E α) (fr.E i.val) else 0) =
            ∑ i : d.cascade, if b - i.val ∈ d.signedRoots then
              G.model.ad (fr.E (b - i.val)) (fr.E i.val) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hrew : ∀ α ∈ RStar d, (if b = α + i.val then G.model.ad (fr.E α) (fr.E i.val) else 0) =
              if α = b - i.val then G.model.ad (fr.E (b - i.val)) (fr.E i.val) else 0 := fun α _ => by
            by_cases h : α = b - i.val
            · subst h; rw [ite_eq_left (sub_add_cancel b i.val).symm, ite_eq_left rfl]
            · rw [ite_eq_right (fun h' => h (eq_sub_of_add_eq h'.symm)), ite_eq_right h]
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
          have hiff : b - i.val ∈ RStar d ↔ b - i.val ∈ d.signedRoots := by
            constructor
            · exact fun h => ((mem_negatedRoots d).mp (mem_RStar.mp h).1).1
            · intro hmem
              have h4 : b - i.val ∈ weightNeg4 d := (mem_weightNeg4 d).mpr ⟨hmem, by
                rw [map_sub, ((mem_negatedRoots d).mp hbR).2,
                  (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw i.property)).2]; abel, by
                rw [Data.degree, sub_pair]; change d.degree b - d.degree i.val = -4
                rw [hb2_deg, hdeg_i i]; norm_num⟩
              exact weightNeg4_mem_RStar hex hw h4
          by_cases hmem : b - i.val ∈ d.signedRoots
          · rw [ite_eq_left (hiff.mpr hmem), ite_eq_left hmem]
          · rw [ite_eq_right (fun h => hmem (hiff.mp h)), ite_eq_right hmem]
        rw [hdiag, hstep_sum]
        by_cases hmbK : -b ∈ d.cascade
        · -- Subcase `-b ∈ d.cascade`: `b ∈ RStar d` and NO `i : d.cascade` has `b - i ∈ Φ`!
          have hbRS : b ∈ RStar d := by
            have := neg_cascade_mem_RStar hex hw hmbK; rwa [neg_neg] at this
          rw [ite_eq_left hmbK, ite_eq_left hbRS]
          have hno_sub : ∀ i : d.cascade, b - i.val ∉ d.signedRoots := fun i hmem => by
            have hbiR : b - i.val ∈ negatedRoots d := (mem_negatedRoots d).mpr ⟨hmem, by
              rw [map_sub, ((mem_negatedRoots d).mp hbR).2,
                (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw i.property)).2]; abel⟩
            have hneg_mem := neg_mem_negatedRoots hbiR
            have hneg_eq : -(b - i.val) = (-b) + i.val := by abel
            by_cases heq : -b = i.val
            · have h2 : -(b - i.val) = ((2 : ℕ) : ℤ) • i.val := by
                rw [hneg_eq, heq, Nat.cast_ofNat, two_zsmul]
              exact fr.E_ne_zero hs.support hnod hneg_mem
                (hs.support.multiple hnod (d.recursion.subset i.property) 2 (by decide) _
                  (h2 ▸ fr.E_weight hneg_mem))
            · have h11 : -(b - i.val) = (1 : ℤ) • (-b) + (1 : ℤ) • i.val := by
                rw [one_smul, one_smul]; exact hneg_eq
              exact fr.E_ne_zero hs.support hnod hneg_mem
                (hs.support.no_mix hmbK i.property heq one_ne_zero one_ne_zero
                  (h11 ▸ fr.E_weight hneg_mem))
          have hsum0 : ∑ i : d.cascade, (if b - i.val ∈ d.signedRoots then
              G.model.ad (fr.E (b - i.val)) (fr.E i.val) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => ite_eq_right (hno_sub i)
          rw [hsum0, add_zero]
        · -- Subcase `-b ∉ d.cascade`: `2b = -b₁ - b₂` (`b₁ ≠ b₂ ∈ K`)!
          rw [ite_eq_right hmbK]
          -- Extract `b₁ ≠ b₂ ∈ d.cascade` with `⟨b, b₁^∨⟩ = -1`, `⟨b, b₂^∨⟩ = -1`, all others `0`!
          have hex_b12 : ∃ b₁ ∈ d.cascade, ∃ b₂ ∈ d.cascade, b₁ ≠ b₂ ∧
              Lattice.pair b (d.coroot b₁) = -1 ∧ Lattice.pair b (d.coroot b₂) = -1 ∧
              ∀ β ∈ d.cascade, β ≠ b₁ → β ≠ b₂ → Lattice.pair b (d.coroot β) = 0 := by
            have hne_neg2 : ∀ β ∈ d.cascade, Lattice.pair b (d.coroot β) ≠ -2 := fun β hβK h2 => by
              have hrest0 : ∀ β' ∈ d.cascade, β' ≠ β → Lattice.pair b (d.coroot β') = 0 := fun β' hβ'K hne => by
                have hsub : {β, β'} ⊆ d.cascade := fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (f := fun z => -Lattice.pair b (d.coroot z))
                  (fun z hz _ => by have := hpos_ex z hz; omega)
                rw [Finset.sum_pair hne.symm, Finset.sum_neg_distrib, ← d.degree_sum, hb2_deg, h2] at hle
                have := hpos_ex β' hβ'K; omega
              have h2b := negatedRoots_twice_eq d hex hbR
              rw [Finset.sum_eq_single β (fun β' hβ'K hne => by rw [hrest0 β' hβ'K hne, zero_smul])
                (fun h => (h hβK).elim), h2] at h2b
              have hb_eq : b = -β := by
                have h0 : (2 : ℤ) • (b + β) = 0 := by rw [smul_add, h2b, neg_smul]; abel
                have hm := d.metric_smul (2 : ℤ) (b + β) (b + β)
                rw [h0, metric_zero_left] at hm
                have hbp0 : b + β = 0 := by by_contra hnz; have := d.metric_pos hnz; omega
                exact eq_neg_of_add_eq_zero_left hbp0
              exact hmbK (by rw [hb_eq, neg_neg]; exact hβK)
            have hge_neg1 : ∀ β ∈ d.cascade, -1 ≤ Lattice.pair b (d.coroot β) := fun β hβK => by
              have hle := Finset.single_le_sum (f := fun z => -Lattice.pair b (d.coroot z))
                (fun z hz => by have := hpos_ex z hz; omega) hβK
              rw [Finset.sum_neg_distrib, ← d.degree_sum, hb2_deg] at hle
              have := hne_neg2 β hβK; omega
            have hex1 : ∃ b₁ ∈ d.cascade, Lattice.pair b (d.coroot b₁) = -1 := by
              by_contra hall; push Not at hall
              have h0 : d.degree b = 0 := by
                rw [d.degree_sum]
                exact Finset.sum_eq_zero fun β hβK => by
                  have := hpos_ex β hβK; have := hge_neg1 β hβK; have := hall β hβK; omega
              omega
            obtain ⟨b₁, hb₁K, hb1_eq⟩ := hex1
            have hex2 : ∃ b₂ ∈ d.cascade.erase b₁, Lattice.pair b (d.coroot b₂) = -1 := by
              by_contra hall; push Not at hall
              have hsum1 : d.degree b = -1 := by
                rw [d.degree_sum, Finset.sum_eq_single b₁ (fun β hβK hne => by
                  have := hpos_ex β hβK; have := hge_neg1 β hβK
                  have := hall β (Finset.mem_erase.mpr ⟨hne, hβK⟩); omega) (fun h => (h hb₁K).elim), hb1_eq]
              omega
            obtain ⟨b₂, hb₂e, hb2_eq⟩ := hex2
            have hb₂K := Finset.mem_of_mem_erase hb₂e
            have hne12 : b₁ ≠ b₂ := (Finset.ne_of_mem_erase hb₂e).symm
            refine ⟨b₁, hb₁K, b₂, hb₂K, hne12, hb1_eq, hb2_eq, fun β hβK h1 h2 => ?_⟩
            have hsub : {b₁, b₂, β} ⊆ d.cascade := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (f := fun z => -Lattice.pair b (d.coroot z))
              (fun z hz _ => by have := hpos_ex z hz; omega)
            rw [Finset.sum_insert (by simp [hne12, h1.symm]), Finset.sum_pair h2.symm,
              Finset.sum_neg_distrib, ← d.degree_sum, hb2_deg, hb1_eq, hb2_eq] at hle
            have := hpos_ex β hβK; omega
          obtain ⟨b₁, hb₁K, b₂, hb₂K, hne12, hb1_eq, hb2_eq, hb_rest⟩ := hex_b12
          have h2b_eq : (2 : ℤ) • b = -b₁ - b₂ := by
            rw [negatedRoots_twice_eq d hex hbR]
            have hsub : {b₁, b₂} ⊆ d.cascade := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            rw [← Finset.sum_subset hsub (fun z hz hnot => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              rw [hb_rest z hz hnot.1 hnot.2, zero_smul]),
              Finset.sum_pair hne12, hb1_eq, hb2_eq, neg_one_smul, neg_one_smul]; abel
          have hnorm_b := negatedRoots_norm_sum d hex hbR
          have hsub12 : {b₁, b₂} ⊆ d.cascade := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub12 (fun z hz hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hb_rest z hz hnot.1 hnot.2, zero_mul]),
            Finset.sum_pair hne12, hb1_eq, hb2_eq] at hnorm_b
          have hbs := ((mem_negatedRoots d).mp hbR).1
          have hbpos : 0 < d.metric b b := signedCoroot_metric_pos d hbs
          have hb₁r := d.recursion.subset hb₁K
          have hb₂r := d.recursion.subset hb₂K
          have hmet_b1 : d.metric b₁ b₁ = (-Lattice.pair b₁ (signedCoroot d b)) * d.metric b b := by
            have h1 := d.metric_pair hb₁r b; rw [hb1_eq] at h1
            have h2 := signedCoroot_metric_pair d hbs b₁; rw [d.metric_symm b₁ b] at h2; linarith only [h1, h2]
          have hmet_b2 : d.metric b₂ b₂ = (-Lattice.pair b₂ (signedCoroot d b)) * d.metric b b := by
            have h1 := d.metric_pair hb₂r b; rw [hb2_eq] at h1
            have h2 := signedCoroot_metric_pair d hbs b₂; rw [d.metric_symm b₂ b] at h2; linarith only [h1, h2]
          have hc1_pos : 1 ≤ -Lattice.pair b₁ (signedCoroot d b) := by
            have := d.metric_pos ((d.positive b₁).mp hb₁r).1; nlinarith only [hmet_b1, hbpos, this]
          have hc2_pos : 1 ≤ -Lattice.pair b₂ (signedCoroot d b) := by
            have := d.metric_pos ((d.positive b₂).mp hb₂r).1; nlinarith only [hmet_b2, hbpos, this]
          have hsplit31_22 :
              ((-Lattice.pair b₁ (signedCoroot d b) = 3 ∧ -Lattice.pair b₂ (signedCoroot d b) = 1) ∨
               (-Lattice.pair b₁ (signedCoroot d b) = 1 ∧ -Lattice.pair b₂ (signedCoroot d b) = 3)) ∨
              (-Lattice.pair b₁ (signedCoroot d b) = 2 ∧ -Lattice.pair b₂ (signedCoroot d b) = 2) := by
            omega
          rcases hsplit31_22 with h31 | ⟨h2_1, h2_2⟩
          · -- `{3, 1}` case (handle symmetrically via `bL, bS`!)
            have hex_LS : ∃ (bL bS : F.P), bL ∈ d.cascade ∧ bS ∈ d.cascade ∧ bL ≠ bS ∧
                (2 : ℤ) • b = -bL - bS ∧
                Lattice.pair b (d.coroot bL) = -1 ∧ Lattice.pair b (d.coroot bS) = -1 ∧
                Lattice.pair bL (signedCoroot d b) = -3 ∧ Lattice.pair bS (signedCoroot d b) = -1 ∧
                d.metric bL bL = 3 * d.metric b b ∧ d.metric bS bS = d.metric b b ∧
                ∀ β ∈ d.cascade, β ≠ bL → β ≠ bS → Lattice.pair b (d.coroot β) = 0 := by
              rcases h31 with ⟨h3, h1⟩ | ⟨h1, h3⟩
              · exact ⟨b₁, b₂, hb₁K, hb₂K, hne12, h2b_eq, hb1_eq, hb2_eq, by omega, by omega,
                  by rw [h3] at hmet_b1; exact hmet_b1, by rw [h1] at hmet_b2; linarith only [hmet_b2], hb_rest⟩
              · exact ⟨b₂, b₁, hb₂K, hb₁K, hne12.symm, by rw [h2b_eq]; abel, hb2_eq, hb1_eq,
                  by omega, by omega, by rw [h3] at hmet_b2; exact hmet_b2,
                  by rw [h1] at hmet_b1; linarith only [hmet_b1],
                  fun β hβK hne2 hne1 => hb_rest β hβK hne1 hne2⟩
            obtain ⟨bL, bS, hbLK, hbSK, hneLS, h2b_LS, hb_bL, hb_bS, hbL_b, hbS_b, hmetL, hmetS, hb_restLS⟩ := hex_LS
            have hbLR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hbLK)
            have hbSR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hbSK)
            have hbRS : b ∈ RStar d := by
              refine mem_RStar.mpr ⟨hbR, Or.inr ⟨bS, hbSK, ?_, ?_⟩⟩
              · have hm := d.metric_pair (d.recursion.subset hbSK) b; rw [hb_bS, hmetS] at hm
                exact SameComponent.step hbR hbSR (by omega)
              · intro hlong
                have hscL : SameComponent d b bL := by
                  have hm := d.metric_pair (d.recursion.subset hbLK) b; rw [hb_bL, hmetL] at hm
                  exact SameComponent.step hbR hbLR (by omega)
                have hscS : SameComponent d b bS := by
                  have hm := d.metric_pair (d.recursion.subset hbSK) b; rw [hb_bS, hmetS] at hm
                  exact SameComponent.step hbR hbSR (by omega)
                have hle := hlong bL hbLR (hscS.symm.trans hscL)
                omega
            rw [ite_eq_left hbRS]
            -- Show `b - bS ∈ Φ` (equals `s_b(bL)`!), `b - i ∉ Φ` for all `i ≠ bS`, and `[E(b-bS), E(bS)] = E(b)`!
            have hsub_bS : b - bS ∈ d.signedRoots := by
              have hsr : signedReflection d b bL ∈ d.signedRoots := by
                unfold signedReflection
                have hLs : bL ∈ d.signedRoots := (d.mem_signedRoots bL).mpr (Or.inl (d.recursion.subset hbLK))
                rcases (d.mem_signedRoots b).mp hbs with hbp | hbn
                · rw [signedCoroot_eq_pos hbp, ← d.reflection_apply]
                  exact rootReflection_mem_signedRoots p hs hbp hLs
                · rw [signedCoroot_eq_neg hs.support hbn, pair_neg_right, neg_smul, sub_neg_eq_add]
                  have heq : bL + Lattice.pair bL (d.coroot (-b)) • b = d.rootReflection (-b) bL := by
                    rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
                  rw [heq]; exact rootReflection_mem_signedRoots p hs hbn hLs
              rw [signedReflection, hbL_b] at hsr
              have heq : bL - (-3 : ℤ) • b = b - bS := by
                calc bL - (-3 : ℤ) • b = bL + b + (2 : ℤ) • b := by
                      rw [neg_smul, sub_neg_eq_add, show (3 : ℤ) = 1 + 2 by rfl, add_smul, one_smul]; abel
                  _ = bL + b + (-bL - bS) := by rw [h2b_LS]
                  _ = b - bS := by abel
              rwa [heq] at hsr
            have hnot_other : ∀ i : d.cascade, i.val ≠ bS → b - i.val ∉ d.signedRoots := by
              intro i hne hmem
              have h4 : b - i.val ∈ weightNeg4 d := (mem_weightNeg4 d).mpr ⟨hmem, by
                rw [map_sub, ((mem_negatedRoots d).mp hbR).2,
                  (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw i.property)).2]; abel, by
                rw [Data.degree, sub_pair]; change d.degree b - d.degree i.val = -4
                rw [hb2_deg, hdeg_i i]; norm_num⟩
              have hnp := weightNeg4_pair_nonpos d hex h4
              have hmet4_S : d.metric (b - i.val) (b - i.val) = d.metric bS bS := by
                have hpS : Lattice.pair (b - i.val) (d.coroot bS) = -1 := by
                  rw [sub_pair, hb_bS, hex.orthogonal hw i.property hbSK hne, sub_zero]
                have hbaS := hnp.2 bS hbSK (by omega)
                have h1 := d.metric_pair (d.recursion.subset hbSK) (b - i.val)
                have h2 := signedCoroot_metric_pair d hmem bS
                rw [hpS] at h1; rw [hbaS, d.metric_symm bS (b - i.val)] at h2; linarith only [h1, h2]
              by_cases hiL : i.val = bL
              · have hpL : Lattice.pair (b - i.val) (d.coroot bL) = -3 := by
                  rw [sub_pair, hiL, hb_bL, (d.reflection bL (d.recursion.subset hbLK)).1]; norm_num
                have hbaL := hnp.2 bL hbLK (by omega)
                have h1 := d.metric_pair (d.recursion.subset hbLK) (b - i.val)
                have h2 := signedCoroot_metric_pair d hmem bL
                rw [hpL] at h1; rw [hbaL, d.metric_symm bL (b - i.val)] at h2
                omega
              · have hpL : Lattice.pair (b - i.val) (d.coroot bL) = -1 := by
                  rw [sub_pair, hb_bL, hex.orthogonal hw i.property hbLK hiL, sub_zero]
                have hbaL := hnp.2 bL hbLK (by omega)
                have h1 := d.metric_pair (d.recursion.subset hbLK) (b - i.val)
                have h2 := signedCoroot_metric_pair d hmem bL
                rw [hpL] at h1; rw [hbaL, d.metric_symm bL (b - i.val)] at h2
                omega
            rw [Finset.sum_eq_single ⟨bS, hbSK⟩ (fun i _ hne =>
              ite_eq_right (hnot_other i fun h => hne (Subtype.ext h)))
              (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left hsub_bS]
            -- Compute `G.model.ad (fr.E (b - bS)) (fr.E bS) = fr.E b` via `string_m3_properties`!
            have hγ₀R : b - bS ∈ negatedRoots d := (mem_negatedRoots d).mpr ⟨hsub_bS, by
              rw [map_sub, ((mem_negatedRoots d).mp hbR).2,
                (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hbSK)).2]; abel⟩
            have hm3 : Lattice.pair (b - bS) (d.coroot bS) = -3 := by
              rw [sub_pair, hb_bS, (d.reflection bS (d.recursion.subset hbSK)).1]; norm_num
            have hne1 : b - bS ≠ bS := fun h => by
              rw [h, (d.reflection bS (d.recursion.subset hbSK)).1] at hm3; omega
            have hne2 : b - bS ≠ -bS := fun h => by
              rw [h, neg_pair, (d.reflection bS (d.recursion.subset hbSK)).1] at hm3; omega
            have hbot : (b - bS) - bS ∉ d.signedRoots := fun hmem => by
              have hSpos' := cascade_mem_posNegatedRoots hex hw hbSK
              have hSs : bS ∈ d.signedRoots := (d.mem_signedRoots bS).mpr (Or.inl (d.recursion.subset hbSK))
              have hp5 : Lattice.pair (b - bS - bS) (signedCoroot d bS) = -5 := by
                rw [signedCoroot_eq_pos (d.recursion.subset hbSK), sub_pair, hm3,
                  (d.reflection bS (d.recursion.subset hbSK)).1]; norm_num
              have hne1' : b - bS - bS ≠ bS := fun h => by
                rw [h, signedCoroot_eq_pos (d.recursion.subset hbSK),
                  (d.reflection bS (d.recursion.subset hbSK)).1] at hp5; omega
              have hne2' : b - bS - bS ≠ -bS := fun h => by
                rw [h, signedCoroot_eq_pos (d.recursion.subset hbSK), neg_pair,
                  (d.reflection bS (d.recursion.subset hbSK)).1] at hp5; omega
              have habs := pair_abs_le_three hs.support hnod hSs hmem hne1' hne2'
              rw [hp5] at habs; norm_num at habs
            have h3p := string_m3_properties fr hs hnod hrank
              (cascade_mem_posNegatedRoots hex hw hbSK) hγ₀R hne1 hne2 hbot hm3
            have hterm1 := (parameter_term_of_poly3 (fr.root bS (cascade_mem_posNegatedRoots hex hw hbSK)).plus h3p.1).1
            rw [Parameter.term_one, ← fr.E_pos (cascade_mem_posNegatedRoots hex hw hbSK),
              sub_add_cancel] at hterm1
            rw [hterm1, lie_add_self]
          · -- `{2, 2}` case: `metric b₁ = metric b₂ = 2 * metric b`!
            have hmet1 : d.metric b₁ b₁ = 2 * d.metric b b := by rw [h2_1] at hmet_b1; exact hmet_b1
            have hmet2 : d.metric b₂ b₂ = 2 * d.metric b b := by rw [h2_2] at hmet_b2; exact hmet_b2
            have hb₁R := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hb₁K)
            have hnot_long_b : ¬IsLongInR d b := fun hlong => by
              have hm := d.metric_pair hb₁r b; rw [hb1_eq, hmet1] at hm
              have hle := hlong b₁ hb₁R (SameComponent.step hbR hb₁R (by omega))
              omega
            -- Helper: any `β ∈ d.cascade` with `b - β ∈ Φ` must satisfy `β ∉ {b₁, b₂}`, `metric β = metric b`,
            -- `ComponentHasShortCascade d b`, and `G.model.ad (fr.E (b - β)) (fr.E β) = fr.E b`!
            have hsub_char : ∀ β ∈ d.cascade, b - β ∈ d.signedRoots →
                β ≠ b₁ ∧ β ≠ b₂ ∧ d.metric β β = d.metric b b ∧
                d.metric (b - β) (b - β) = 2 * d.metric b b ∧
                ComponentHasShortCascade d b ∧
                G.model.ad (fr.E (b - β)) (fr.E β) = fr.E b := by
              intro β hβK hmem
              have h4 : b - β ∈ weightNeg4 d := (mem_weightNeg4 d).mpr ⟨hmem, by
                rw [map_sub, ((mem_negatedRoots d).mp hbR).2,
                  (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hβK)).2]; abel, by
                rw [Data.degree, sub_pair]; change d.degree b - d.degree β = -4
                rw [hb2_deg, hex.degree_root hw β hβK]; norm_num⟩
              have hnp := weightNeg4_pair_nonpos d hex h4
              have hne_b1 : β ≠ b₁ := fun h => by
                subst h
                have hp1 : Lattice.pair (b - β) (d.coroot β) = -3 := by
                  rw [sub_pair, hb1_eq, (d.reflection β hb₁r).1]; norm_num
                have hba1 := hnp.2 β hb₁K (by omega)
                have h1 := d.metric_pair hb₁r (b - β)
                have h2 := signedCoroot_metric_pair d hmem β
                rw [hp1, hmet1] at h1; rw [hba1, d.metric_symm β (b - β)] at h2
                have hp2 : Lattice.pair (b - β) (d.coroot b₂) = -1 := by
                  rw [sub_pair, hb2_eq, hex.orthogonal hw hb₁K hb₂K hne12, sub_zero]
                have hba2 := hnp.2 b₂ hb₂K (by omega)
                have h3 := d.metric_pair hb₂r (b - β)
                have h4' := signedCoroot_metric_pair d hmem b₂
                rw [hp2, hmet2] at h3; rw [hba2, d.metric_symm b₂ (b - β)] at h4'
                omega
              have hne_b2 : β ≠ b₂ := fun h => by
                subst h
                have hp2 : Lattice.pair (b - β) (d.coroot β) = -3 := by
                  rw [sub_pair, hb2_eq, (d.reflection β hb₂r).1]; norm_num
                have hba2 := hnp.2 β hb₂K (by omega)
                have h1 := d.metric_pair hb₂r (b - β)
                have h2 := signedCoroot_metric_pair d hmem β
                rw [hp2, hmet2] at h1; rw [hba2, d.metric_symm β (b - β)] at h2
                have hp1 : Lattice.pair (b - β) (d.coroot b₁) = -1 := by
                  rw [sub_pair, hb1_eq, hex.orthogonal hw hb₂K hb₁K hne12.symm, sub_zero]
                have hba1 := hnp.2 b₁ hb₁K (by omega)
                have h3 := d.metric_pair hb₁r (b - β)
                have h4' := signedCoroot_metric_pair d hmem b₁
                rw [hp1, hmet1] at h3; rw [hba1, d.metric_symm b₁ (b - β)] at h4'
                omega
              have hmet_a : d.metric (b - β) (b - β) = 2 * d.metric b b := by
                have hp1 : Lattice.pair (b - β) (d.coroot b₁) = -1 := by
                  rw [sub_pair, hb1_eq, hex.orthogonal hw hβK hb₁K hne_b1, sub_zero]
                have hba1 := hnp.2 b₁ hb₁K (by omega)
                have h1 := d.metric_pair hb₁r (b - β)
                have h2 := signedCoroot_metric_pair d hmem b₁
                rw [hp1, hmet1] at h1; rw [hba1, d.metric_symm b₁ (b - β)] at h2; linarith only [h1, h2]
              have hp_β : Lattice.pair (b - β) (d.coroot β) = -2 := by
                rw [sub_pair, hb_rest β hβK hne_b1 hne_b2, (d.reflection β (d.recursion.subset hβK)).1]; norm_num
              have hmet_β : d.metric β β = d.metric b b := by
                have hba := hnp.2 β hβK (by omega)
                have h1 := d.metric_pair (d.recursion.subset hβK) (b - β)
                have h2 := signedCoroot_metric_pair d hmem β
                rw [hp_β] at h1; rw [hba, hmet_a, d.metric_symm β (b - β)] at h2; omega
              have hshort_b : ComponentHasShortCascade d b := by
                have hβR := posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw hβK)
                have h4R := (Finset.mem_filter.mp h4).1
                have hm_b4 : d.metric b (b - β) = d.metric b b := by
                  have hm0 := d.metric_pair (d.recursion.subset hβK) b
                  rw [hb_rest β hβK hne_b1 hne_b2, zero_mul] at hm0
                  rw [metric_sub_right]; omega
                have hm_4β : d.metric (b - β) β = -d.metric b b := by
                  have h1 := d.metric_pair (d.recursion.subset hβK) (b - β)
                  rw [hp_β, hmet_β] at h1; omega
                have hsc_bβ : SameComponent d b β :=
                  (SameComponent.step hbR h4R (by omega)).trans (SameComponent.step h4R hβR (by omega))
                refine ⟨β, hβK, hsc_bβ, fun hlong => ?_⟩
                have hm1 := d.metric_pair hb₁r b; rw [hb1_eq, hmet1] at hm1
                have hle := hlong b₁ hb₁R (hsc_bβ.symm.trans (SameComponent.step hbR hb₁R (by omega)))
                omega
              have had_eq : G.model.ad (fr.E (b - β)) (fr.E β) = fr.E b := by
                have h4R := (Finset.mem_filter.mp h4).1
                have hne1 : b - β ≠ β := fun h => by
                  rw [h, (d.reflection β (d.recursion.subset hβK)).1] at hp_β; omega
                have hne2 : b - β ≠ -β := fun h => hb0 (by
                  have := congrArg (· + β) h; simpa using this)
                have hbot : (b - β) - β ∉ d.signedRoots := fun hmem2 => by
                  have hβs : β ∈ d.signedRoots := (d.mem_signedRoots β).mpr (Or.inl (d.recursion.subset hβK))
                  have hp4 : Lattice.pair (b - β - β) (signedCoroot d β) = -4 := by
                    rw [signedCoroot_eq_pos (d.recursion.subset hβK), sub_pair, hp_β,
                      (d.reflection β (d.recursion.subset hβK)).1]; norm_num
                  have hne1' : b - β - β ≠ β := fun h => by
                    rw [h, signedCoroot_eq_pos (d.recursion.subset hβK),
                      (d.reflection β (d.recursion.subset hβK)).1] at hp4; omega
                  have hne2' : b - β - β ≠ -β := fun h => by
                    rw [h, signedCoroot_eq_pos (d.recursion.subset hβK), neg_pair,
                      (d.reflection β (d.recursion.subset hβK)).1] at hp4; omega
                  have habs := pair_abs_le_three hs.support hnod hβs hmem2 hne1' hne2'
                  rw [hp4] at habs; norm_num at habs
                have h2p := string_m2_properties fr hs hnod hrank
                  (cascade_mem_posNegatedRoots hex hw hβK) h4R hne1 hne2 hbot hp_β
                simpa only [sub_add_cancel] using h2p.1
              exact ⟨hne_b1, hne_b2, hmet_β, hmet_a, hshort_b, had_eq⟩
            -- Uniqueness of `β ∈ d.cascade` with `b - β ∈ Φ` (via `no_mix`!)
            have hsub_uniq : ∀ β₃ ∈ d.cascade, ∀ β₄ ∈ d.cascade,
                b - β₃ ∈ d.signedRoots → b - β₄ ∈ d.signedRoots → β₃ = β₄ := by
              intro β₃ hβ₃K β₄ hβ₄K hm3 hm4
              by_contra hne34
              have hc3 := hsub_char β₃ hβ₃K hm3
              have hc4 := hsub_char β₄ hβ₄K hm4
              have hmet34 : d.metric (b - β₃) (b - β₄) = d.metric b b := by
                have hm_b3 := d.metric_pair (d.recursion.subset hβ₃K) b
                rw [hb_rest β₃ hβ₃K hc3.1 hc3.2.1, zero_mul] at hm_b3
                have hm_b4 := d.metric_pair (d.recursion.subset hβ₄K) b
                rw [hb_rest β₄ hβ₄K hc4.1 hc4.2.1, zero_mul] at hm_b4
                have hm_34 := d.metric_pair (d.recursion.subset hβ₄K) β₃
                rw [hex.orthogonal hw hβ₃K hβ₄K hne34, zero_mul] at hm_34
                rw [d.metric_sub, metric_sub_right, metric_sub_right, d.metric_symm β₃ b]; omega
              have hp34 : Lattice.pair (b - β₃) (signedCoroot d (b - β₄)) = 1 := by
                have h := signedCoroot_metric_pair d hm4 (b - β₃)
                rw [hc4.2.2.2.1, hmet34] at h
                exact mul_right_cancel₀ hbpos.ne' (by linarith only [h])
              have hsr : signedReflection d (b - β₄) (b - β₃) ∈ d.signedRoots := by
                unfold signedReflection
                rcases (d.mem_signedRoots (b - β₄)).mp hm4 with hp | hn
                · rw [signedCoroot_eq_pos hp, ← d.reflection_apply]
                  exact rootReflection_mem_signedRoots p hs hp hm3
                · rw [signedCoroot_eq_neg hs.support hn, pair_neg_right, neg_smul, sub_neg_eq_add]
                  have heq : b - β₃ + Lattice.pair (b - β₃) (d.coroot (-(b - β₄))) • (b - β₄) =
                      d.rootReflection (-(b - β₄)) (b - β₃) := by
                    rw [d.reflection_apply, smul_neg, sub_neg_eq_add]
                  rw [heq]; exact rootReflection_mem_signedRoots p hs hn hm3
              rw [signedReflection, hp34, one_smul] at hsr
              have heq : b - β₃ - (b - β₄) = (1 : ℤ) • β₄ + (-1 : ℤ) • β₃ := by
                rw [one_smul, neg_one_smul]; abel
              have hsrR : b - β₃ - (b - β₄) ∈ negatedRoots d := (mem_negatedRoots d).mpr ⟨hsr, by
                rw [heq, map_add, map_smul, map_smul,
                  (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hβ₄K)).2,
                  (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw hβ₃K)).2,
                  smul_neg, smul_neg, neg_add]⟩
              exact fr.E_ne_zero hs.support hnod hsrR
                (hs.support.no_mix hβ₄K hβ₃K (Ne.symm hne34) (by decide : (1 : ℤ) ≠ 0)
                  (by decide : (-1 : ℤ) ≠ 0) (heq ▸ fr.E_weight hsrR))
            -- Split on `b ∈ RStar d`!
            by_cases hbRS : b ∈ RStar d
            · rw [ite_eq_left hbRS]
              have hshort_b : ComponentHasShortCascade d b :=
                ((mem_RStar.mp hbRS).2).resolve_left hnot_long_b
              obtain ⟨β, hβK, hsub_β⟩ := short_cascade_component_sum_mem fr hs hnod hex hw hbR
                hb₁K hb₂K hne12 h2b_eq hmet1 hmet2 hshort_b
              rw [Finset.sum_eq_single ⟨β, hβK⟩ (fun i _ hne =>
                ite_eq_right fun hmem => hne (Subtype.ext (hsub_uniq i.val i.property β hβK hmem hsub_β)))
                (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left hsub_β,
                (hsub_char β hβK hsub_β).2.2.2.2.2, lie_add_self]
            · rw [ite_eq_right hbRS, zero_add]
              refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hmem => hbRS ?_
              exact mem_RStar.mpr ⟨hbR, Or.inr (hsub_char i.val i.property hmem).2.2.2.2.1⟩
  · -- `b ≠ 0` and `b ∉ negatedRoots d`: BOTH sides have `d.weightProj b = 0`!
    have hrhs0 : d.weightProj b (X + X4) = 0 := by
      rw [hrhs_proj]
      have h1 : -b ∉ d.cascade := fun h => hbR (by
        have := neg_mem_negatedRoots (posNegatedRoots_subset_negatedRoots (cascade_mem_posNegatedRoots hex hw h))
        rwa [neg_neg] at this)
      have h2 : b ∉ weightNeg4 d := fun h => hbR (Finset.mem_filter.mp h).1
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    rw [hrhs0]
    by_contra hnz
    have hb_s : b ∈ d.signedRoots :=
      (d.mem_signedRoots b).mpr (hs.support b hb0 _ hnz (d.adEig.mp (d.adSplit.weight_proj b w)))
    -- Every nonzero weight in `w = localAd u (SStar fr)` satisfies `d.w₀ b = -b`!
    have hbw : d.w₀ b = -b := by
      dsimp only [w] at hnz
      rw [SStar, map_add, map_add, map_sum, map_sum] at hnz
      by_cases h1 : d.weightProj b (localAd u (dEta p)) ≠ 0
      · obtain ⟨f, hf⟩ := hdEta_props.1 b h1
        rw [hf, zero_add, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw i.property)).2, smul_neg]
      · push Not at h1
        rw [h1, zero_add] at hnz
        have hex_α : ∃ α ∈ RStar d, d.weightProj b (localAd u (fr.E α)) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hnz (Finset.sum_eq_zero hall)
        obtain ⟨α, hαRS, hαnz⟩ := hex_α
        have hαR := (mem_RStar.mp hαRS).1
        obtain ⟨f, hf⟩ := (hu_props (fr.E_weight hαR)).1 b hαnz
        rw [hf, map_add, ((mem_negatedRoots d).mp hαR).2, map_sum, neg_add, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw i.property)).2, smul_neg]
    exact hbR ((mem_negatedRoots d).mpr ⟨hb_s, hbw⟩)

end UpperAction

/-! ### Part 3: Universal `z`-conjugation, `G.rsq (SStar fr) = 0`, and `J_{y_*} ≤ J_X` -/

section ZConjugation

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {p : d.RootGroups} (fr : NCompatFrame p)

include fr in
omit [Algebra.FiniteType K A] in
/-- Every `α ∈ weightNeg4 d` has a cascade root `β ∈ d.cascade` with `⟨α, β^∨⟩ = -1`! -/
theorem weightNeg4_exists_unit_cascade (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {α : F.P} (hα : α ∈ weightNeg4 d) :
    ∃ β ∈ d.cascade, Lattice.pair α (d.coroot β) = -1 := by
  classical
  have hαR : α ∈ negatedRoots d := (Finset.mem_filter.mp hα).1
  have hαs := ((mem_negatedRoots d).mp hαR).1
  have hdeg : d.degree α = -4 := (Finset.mem_filter.mp hα).2
  have hnp := weightNeg4_pair_nonpos d hex hα
  have hneK : ∀ β ∈ d.cascade, α ≠ β ∧ α ≠ -β := fun β hβK =>
    ⟨fun h => (weightNeg4_not_mem_cascade d hex hw hα).1 (h ▸ hβK),
     fun h => (weightNeg4_not_mem_cascade d hex hw hα).2 (by rw [h, neg_neg]; exact hβK)⟩
  by_contra hno; push Not at hno
  -- Every nonzero `-⟨α, β^∨⟩` lies in `{2, 3}`, summing to `4` ⇒ TWO distinct `β₁ ≠ β₂` with `-2`!
  have hle3 : ∀ β ∈ d.cascade, -Lattice.pair α (d.coroot β) ≤ 3 := fun β hβK => by
    have hβr := d.recursion.subset hβK
    have hβs : β ∈ d.signedRoots := (d.mem_signedRoots β).mpr (Or.inl hβr)
    have habs := pair_abs_le_three hs.support hnod hβs hαs (hneK β hβK).1 (hneK β hβK).2
    rw [signedCoroot_eq_pos hβr] at habs
    have hlo := (abs_le.mp habs).1; omega
  have hne3 : ∀ β ∈ d.cascade, -Lattice.pair α (d.coroot β) ≠ 3 := fun β hβK h3 => by
    have hrem : ∑ β' ∈ d.cascade.erase β, (-Lattice.pair α (d.coroot β')) = 1 := by
      have h := Finset.add_sum_erase d.cascade (fun x => Lattice.pair α (d.coroot x)) hβK
      rw [← d.degree_sum, hdeg] at h
      rw [Finset.sum_neg_distrib]; omega
    have hex1 : ∃ β' ∈ d.cascade.erase β, -Lattice.pair α (d.coroot β') = 1 := by
      by_contra hall; push Not at hall
      have h0 : ∑ β' ∈ d.cascade.erase β, (-Lattice.pair α (d.coroot β')) = 0 := by
        refine Finset.sum_eq_zero fun β' hβ'e => ?_
        have hβ'K := Finset.mem_of_mem_erase hβ'e
        have hle := Finset.single_le_sum (f := fun x => -Lattice.pair α (d.coroot x))
          (fun x hx => by have := hnp.1 x (Finset.mem_of_mem_erase hx); omega) hβ'e
        have hnn := hnp.1 β' hβ'K
        have hne1 := hall β' hβ'e
        omega
      omega
    obtain ⟨β', hβ'e, h1⟩ := hex1
    exact hno β' (Finset.mem_of_mem_erase hβ'e) (by omega)
  have hval : ∀ β ∈ d.cascade, Lattice.pair α (d.coroot β) = 0 ∨ Lattice.pair α (d.coroot β) = -2 := by
    intro β hβK
    have h1 := hnp.1 β hβK; have h2 := hno β hβK; have h3 := hle3 β hβK; have h4 := hne3 β hβK
    omega
  have hex1 : ∃ β₁ ∈ d.cascade, Lattice.pair α (d.coroot β₁) = -2 := by
    by_contra hall; push Not at hall
    have h0 : d.degree α = 0 := by
      rw [d.degree_sum]
      exact Finset.sum_eq_zero fun β hβK => (hval β hβK).resolve_right (hall β hβK)
    omega
  obtain ⟨β₁, hβ₁K, h1⟩ := hex1
  have hex2 : ∃ β₂ ∈ d.cascade.erase β₁, Lattice.pair α (d.coroot β₂) = -2 := by
    by_contra hall; push Not at hall
    have h2 : d.degree α = -2 := by
      rw [d.degree_sum, Finset.sum_eq_single β₁ (fun β hβK hne =>
        (hval β hβK).resolve_right (hall β (Finset.mem_erase.mpr ⟨hne, hβK⟩)))
        (fun h => (h hβ₁K).elim), h1]
    omega
  obtain ⟨β₂, hβ₂e, h2⟩ := hex2
  have hβ₂K := Finset.mem_of_mem_erase hβ₂e
  have hne12 : β₁ ≠ β₂ := (Finset.ne_of_mem_erase hβ₂e).symm
  have hrest0 : ∀ β ∈ d.cascade, β ≠ β₁ → β ≠ β₂ → Lattice.pair α (d.coroot β) = 0 := by
    intro β hβK hne1 hne2
    have hsub : {β₁, β₂, β} ⊆ d.cascade := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun x => -Lattice.pair α (d.coroot x))
      (fun x hx _ => by have := hnp.1 x hx; omega)
    rw [Finset.sum_insert (by simp [hne12, hne1.symm]), Finset.sum_pair hne2.symm,
      Finset.sum_neg_distrib, ← d.degree_sum, hdeg, h1, h2] at hle
    have := hnp.1 β hβK; omega
  have h2α := negatedRoots_twice_eq d hex hαR
  have hsub12 : {β₁, β₂} ⊆ d.cascade := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub12 (fun z hz hnot => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [hrest0 z hz hnot.1 hnot.2, zero_smul]), Finset.sum_pair hne12, h1, h2] at h2α
  have hα_eq : α = (-1 : ℤ) • β₁ + (-1 : ℤ) • β₂ := by
    have h0 : (2 : ℤ) • (α - ((-1 : ℤ) • β₁ + (-1 : ℤ) • β₂)) = 0 := by
      rw [smul_sub, h2α, smul_add, smul_smul, smul_smul]; norm_num
    have hm := d.metric_smul (2 : ℤ) (α - ((-1 : ℤ) • β₁ + (-1 : ℤ) • β₂))
      (α - ((-1 : ℤ) • β₁ + (-1 : ℤ) • β₂))
    rw [h0, metric_zero_left] at hm
    have hd0 : α - ((-1 : ℤ) • β₁ + (-1 : ℤ) • β₂) = 0 := by
      by_contra hnz; have := d.metric_pos hnz; omega
    exact sub_eq_zero.mp hd0
  exact fr.E_ne_zero hs.support hnod hαR
    (hs.support.no_mix hβ₁K hβ₂K hne12 (by decide : (-1 : ℤ) ≠ 0) (by decide : (-1 : ℤ) ≠ 0)
      (hα_eq ▸ fr.E_weight hαR))

/-- Pin the commutator scalar `c = 1` from the Lie bracket `[q₂.vector, q₁.vector] = q₃.vector`
by comparing degree-1 polynomial jets of `y ↦ q₁.u 1 * q₂.u y * (q₁.u 1)⁻¹ = q₃.u (c * y) * q₂.u y`! -/
theorem commutator_scalar_one_of_bracket {a b : F.P}
    (q₁ : F.Parameter a) (q₂ : F.Parameter b) (q₃ : F.Parameter (a + b)) {c : K}
    (hcomm_eq : ∀ x y : K, q₁.u x * q₂.u y * (q₂.u y * q₁.u x)⁻¹ = q₃.u (c * x * y))
    (hhi : ∀ n : ℕ, 1 < n → q₁.term q₂.vector n = 0)
    (had : G.model.ad q₂.vector q₁.vector = q₃.vector)
    (hne : q₃.vector ≠ 0) :
    c = 1 := by
  have hconj : ∀ y : K, q₁.u 1 * q₂.u y * (q₁.u 1)⁻¹ = q₃.u (c * y) * q₂.u y := fun y => by
    have h := hcomm_eq 1 y
    rw [mul_one, mul_inv_rev] at h
    calc q₁.u 1 * q₂.u y * (q₁.u 1)⁻¹
        = (q₁.u 1 * q₂.u y * ((q₁.u 1)⁻¹ * (q₂.u y)⁻¹)) * q₂.u y := by
          simp only [mul_assoc, inv_mul_cancel, mul_one]
      _ = q₃.u (c * y) * q₂.u y := by rw [h]
  let Q₁ : G.Point K[X] := Point.extend (Polynomial.aeval (C c * X)) q₃.path
  let Q : G.Point K[X] := Q₁ * q₂.path
  have haeval_comp : ∀ f : K[X], Polynomial.aeval (C c * X) f = f.comp (C c * X) := fun f => by
    induction f using Polynomial.induction_on' with
    | add u v hu hv => rw [map_add, Polynomial.add_comp, hu, hv]
    | monomial n r =>
      rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.algebraMap_eq]
  have hQ₁_at : ∀ y : K, Point.specializeAt y Q₁ = q₃.u (c * y) := fun y => by
    apply Point.ext; apply AlgHom.ext; intro f
    rw [Point.specializeAt_eval, Point.extend_eval]
    change (Polynomial.aeval (C c * X) (q₃.path.eval f)).eval y = (q₃.u (c * y)).eval f
    rw [haeval_comp, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ← Point.specializeAt_eval, q₃.path_at]
  have hQ_at : ∀ y : K, Point.specializeAt y Q = q₃.u (c * y) * q₂.u y := fun y => by
    dsimp only [Q]; rw [map_mul, hQ₁_at y, q₂.path_at]
  have hQ₁_zero : Point.specializeAt 0 Q₁ = 1 := by rw [hQ₁_at 0, mul_zero, q₃.zero]
  have hq₂_zero : Point.specializeAt 0 q₂.path = 1 := by rw [q₂.path_at, q₂.zero]
  have hAd_eq : localAd (q₁.u 1) q₂.vector = c • q₃.vector + q₂.vector := by
    apply Subtype.ext; apply Dual.ext; intro f
    rw [localAd, Hom.tangent_apply, Parameter.vector_apply]
    have hpoly : q₂.path.eval ((conjugate (q₁.u 1)⁻¹).pull f) = Q.eval f := by
      apply Polynomial.funext; intro y
      rw [← Point.specializeAt_eval, ← Point.specializeAt_eval, q₂.path_at, hQ_at y, localAd_pull,
        hconj y]
    rw [hpoly]
    trans (Q.pathTerm 1).lin f
    · exact (Point.pathTerm_apply Q 1 f).symm
    rw [show Q = Q₁ * q₂.path from rfl, Point.pathTerm_mul hQ₁_zero hq₂_zero]
    change (Q₁.pathTerm 1).lin f + (q₂.path.pathTerm 1).lin f =
      c * q₃.vector.val.lin f + q₂.vector.val.lin f
    congr 1
    · rw [Point.pathTerm_apply, q₃.vector_apply]
      change (Polynomial.aeval (C c * X) (q₃.path.eval f)).coeff 1 = c * (q₃.path.eval f).coeff 1
      rw [haeval_comp, Arc.coeff_one_comp_mul]
    · rw [Point.pathTerm_apply, q₂.vector_apply]; rfl
  have hAd_exp : localAd (q₁.u 1) q₂.vector = q₂.vector + q₃.vector := by
    rw [parameter_expansion_exact q₁ q₂.vector 1 hhi 1, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, one_smul, pow_one, one_smul,
      q₁.term_zero, q₁.term_one, had]
  have hc_vec : c • q₃.vector = q₃.vector := by
    have h1 := hAd_eq.symm.trans hAd_exp
    have h2 := congrArg (· + q₂.vector) h1
    have hL : (c • q₃.vector + q₂.vector) + q₂.vector = c • q₃.vector := by
      rw [add_assoc, lie_add_self, add_zero]
    have hR : (q₂.vector + q₃.vector) + q₂.vector = q₃.vector := by
      rw [add_comm q₂.vector q₃.vector, add_assoc, lie_add_self, add_zero]
    rwa [hL, hR] at h2
  exact smul_left_injective K hne (by change c • q₃.vector = (1 : K) • q₃.vector; rwa [one_smul])

/-- **Universal `z`-conjugation (`prop:fixed-vector`, `baseline/cohomology.tex` L1220–1241)**
with explicit factor `z ∈ G(K)` fixing every `η`-weight `-4` root vector `fr.E α` (`α ∈ weightNeg4 d`):
`g = z * p.upperProduct 1` conjugates `(p.n, S_*)` to `(y_*, X)`! -/
theorem exists_z_conjugation_fixing_neg4 (red : G.Reductive) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights) (hw : d.InvolutiveLongest) :
    let pStar := fr.toRootGroups hs hnod hrank
    ∃ z : G.Point K,
      (z * p.upperProduct 1) * p.n * (z * p.upperProduct 1)⁻¹ = yStar hex hp pStar ∧
      localAd (z * p.upperProduct 1) (SStar fr) = (p.curve (hs.support.strong p)).tangent ∧
      ∀ α ∈ weightNeg4 d, localAd z (fr.E α) = fr.E α := by
  classical
  have hstr : p.Strong := hs.support.strong p
  set pStar := fr.toRootGroups hs hnod hrank
  have hstrStar : pStar.Strong := hs.support.strong pStar
  set X := (p.curve hstr).tangent
  have hdeg_i : ∀ i : d.cascade, d.degree i.val = 2 := fun i => hex.degree_root hw i.val i.property
  have hX_eq : X = ∑ β ∈ d.cascade, fr.E (-β) := by
    rw [show X = (p.curve hstr).tangent from rfl, ← p.tangent_sum hstr]
    refine Finset.sum_congr rfl fun β hβK => ?_
    have hβpos := cascade_mem_posNegatedRoots hex hw hβK
    rw [p.vectors_eq (d.recursion.subset hβK), fr.E_neg_pos hs.support hβpos,
      fr.cascade_eq ⟨β, hβK⟩ hβpos]
  -- Helper: `pStar.root (-α) _` has `.minus.u t = (fr.param α _).u t` for `α ∈ weightNeg4 d`!
  have hpStar_neg4_u : ∀ (α : weightNeg4 d) (t : K),
      (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u t =
        (fr.param α.val (Finset.mem_filter.mp α.property).1).u t := by
    intro α t
    have hαR : α.val ∈ negatedRoots d := (Finset.mem_filter.mp α.property).1
    have hneg_r : -α.val ∈ d.roots := weightNeg4_neg_mem_roots d hex hp α.property
    have hneg_pos : -α.val ∈ posNegatedRoots d :=
      mem_posNegatedRoots.mpr ⟨hneg_r, by rw [map_neg, ((mem_negatedRoots d).mp hαR).2, neg_neg]⟩
    change (if h : -α.val ∈ posNegatedRoots d then fr.root (-α.val) h else p.root (-α.val) hneg_r).minus.u t = _
    rw [dite_eq_left hneg_pos, fr.param_neg_u hs.support hαR hneg_pos t]
  -- For EVERY `α : weightNeg4 d`, choose `β_α ∈ d.cascade` with `⟨α, β_α^∨⟩ = -1`,
  -- set `γ_α := α + β_α ∈ R_{-2}`, and prove ALL 5 properties of `g_α := (fr.param γ_α _).u 1`!
  have hstep_α : ∀ (α : weightNeg4 d),
      ∃ gα : G.Point K,
        (∀ (α' : weightNeg4 d) (t : K),
          Commute gα ((pStar.root (-α'.val) (weightNeg4_neg_mem_roots d hex hp α'.property)).minus.u t)) ∧
        (∀ α' ∈ weightNeg4 d, localAd gα (fr.E α') = fr.E α') ∧
        localAd gα X = X + fr.E α.val ∧
        gα * p.lowerProduct 1 * gα⁻¹ =
          p.lowerProduct 1 * (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1 := by
    intro α
    have hα4 := α.property
    have hαR : α.val ∈ negatedRoots d := (Finset.mem_filter.mp hα4).1
    have hαs := ((mem_negatedRoots d).mp hαR).1
    have hαw := ((mem_negatedRoots d).mp hαR).2
    have hαdeg : d.degree α.val = -4 := (Finset.mem_filter.mp hα4).2
    have hnp := weightNeg4_pair_nonpos d hex hα4
    have hneK : ∀ β ∈ d.cascade, α.val ≠ β ∧ α.val ≠ -β := fun β hβK =>
      ⟨fun h => (weightNeg4_not_mem_cascade d hex hw hα4).1 (h ▸ hβK),
       fun h => (weightNeg4_not_mem_cascade d hex hw hα4).2 (by rw [h, neg_neg]; exact hβK)⟩
    obtain ⟨β, hβK, hαβ_eq⟩ := weightNeg4_exists_unit_cascade fr hs hnod hex hw hα4
    have hβr := d.recursion.subset hβK
    have hβpos := cascade_mem_posNegatedRoots hex hw hβK
    have hβR := posNegatedRoots_subset_negatedRoots hβpos
    have hβs : β ∈ d.signedRoots := (d.mem_signedRoots β).mpr (Or.inl hβr)
    have hβα_eq : Lattice.pair β (signedCoroot d α.val) = -1 := hnp.2 β hβK (by omega)
    set γ := α.val + β
    have hγs : γ ∈ d.signedRoots :=
      add_mem_signedRoots_of_pair_neg p hs hnod hβs hαs (hneK β hβK).1 (hneK β hβK).2
        (by rw [signedCoroot_eq_pos hβr, hαβ_eq]; decide)
    have hγw : d.w₀ γ = -γ := by
      simp only [γ, map_add, hαw, (mem_posNegatedRoots.mp hβpos).2, neg_add]
    have hγR : γ ∈ negatedRoots d := (mem_negatedRoots d).mpr ⟨hγs, hγw⟩
    have hγΓ : γ ∈ d.Γ := ((mem_negatedRoots_iff_mem_Γ d).mp hγR).2
    have hγdeg : d.degree γ = -2 := by
      simp only [γ, d.degree_add, hαdeg, hex.degree_root hw β hβK]; norm_num
    set qγ := fr.param γ hγR
    set gα := qγ.u 1
    -- Helper: `gα` commutes with every `α' ∈ weightNeg4 d`!
    have hcomm_neg4 : ∀ (α' : weightNeg4 d) (t : K),
        Commute gα ((pStar.root (-α'.val) (weightNeg4_neg_mem_roots d hex hp α'.property)).minus.u t) := by
      intro α' t
      have hα'R : α'.val ∈ negatedRoots d := (Finset.mem_filter.mp α'.property).1
      have hα'Γ : α'.val ∈ d.Γ := ((mem_negatedRoots_iff_mem_Γ d).mp hα'R).2
      have hα'deg : d.degree α'.val = -4 := (Finset.mem_filter.mp α'.property).2
      rw [hpStar_neg4_u α' t]
      refine Parameter.commutes qγ (fr.param α'.val hα'R) (fun i j hi hj v hv => ?_) 1 t
      have hΓ : (i : ℤ) • γ + (j : ℤ) • α'.val ∈ d.Γ :=
        d.Γ.add_mem (d.Γ.smul_mem (i : ℤ) hγΓ) (d.Γ.smul_mem (j : ℤ) hα'Γ)
      have hdeg : d.degree ((i : ℤ) • γ + (j : ℤ) • α'.val) < -4 := by
        rw [d.degree_add, Data.degree, Data.degree, smul_pair, smul_pair]
        change (i : ℤ) * d.degree γ + (j : ℤ) * d.degree α'.val < -4
        rw [hγdeg, hα'deg]; omega
      exact weight_zero_of_lt_neg4 d hex hs.support hΓ hdeg hv
    -- Helper: `localAd gα (fr.E α') = fr.E α'` for all `α' ∈ weightNeg4 d`!
    have hfix_neg4 : ∀ α' ∈ weightNeg4 d, localAd gα (fr.E α') = fr.E α' := by
      intro α' hα'4
      have hα'R := (Finset.mem_filter.mp hα'4).1
      have hα'Γ := ((mem_negatedRoots_iff_mem_Γ d).mp hα'R).2
      have hα'deg := (Finset.mem_filter.mp hα'4).2
      apply qγ.fixed_of_terms
      intro n hn
      have hwt := qγ.term_weight (fr.E_weight hα'R) n
      have hΓ : α' + (n : ℤ) • γ ∈ d.Γ := d.Γ.add_mem hα'Γ (d.Γ.smul_mem (n : ℤ) hγΓ)
      have hdeg : d.degree (α' + (n : ℤ) • γ) < -4 := by
        rw [d.degree_add]
        change d.degree α' + Lattice.pair ((n : ℤ) • γ) d.η < -4
        rw [smul_pair]
        change d.degree α' + (n : ℤ) * d.degree γ < -4
        rw [hα'deg, hγdeg]; omega
      exact weight_zero_of_lt_neg4 d hex hs.support hΓ hdeg hwt
    -- Helper: `gα` commutes with `(p.member j).minus.u t` for every `j ≠ β`!
    have hcomm_other : ∀ (j : d.cascade), j.val ≠ β → ∀ t : K,
        Commute gα ((p.member j).minus.u t) := by
      intro j hne t
      have hjΓ : -j.val ∈ d.Γ := d.Γ.neg_mem (hex.root_gamma hw j.val j.property)
      have hjdeg : d.degree (-j.val) = -2 := by
        rw [Data.degree, neg_pair]; change -d.degree j.val = -2; rw [hdeg_i j]
      refine Parameter.commutes qγ (p.member j).minus (fun n m hn hm v hv => ?_) 1 t
      have hΓ : (n : ℤ) • γ + (m : ℤ) • (-j.val) ∈ d.Γ :=
        d.Γ.add_mem (d.Γ.smul_mem (n : ℤ) hγΓ) (d.Γ.smul_mem (m : ℤ) hjΓ)
      have hdeg : d.degree ((n : ℤ) • γ + (m : ℤ) • (-j.val)) = -2 * (n : ℤ) - 2 * (m : ℤ) := by
        rw [d.degree_add, Data.degree, Data.degree, smul_pair, smul_pair]
        change (n : ℤ) * d.degree γ + (m : ℤ) * d.degree (-j.val) = _
        rw [hγdeg, hjdeg]; ring
      by_cases hnm : n = 1 ∧ m = 1
      · rcases hnm with ⟨rfl, rfl⟩
        rw [Nat.cast_one, one_smul, one_smul] at hv
        by_contra hv0
        have hne0 : γ + -j.val ≠ 0 := fun h0 => by
          have hd := congrArg d.degree h0
          rw [d.degree_add, hγdeg, hjdeg, show d.degree (0 : F.P) = 0 from zero_pair d.η] at hd; omega
        have hmem : γ + -j.val ∈ d.signedRoots :=
          (d.mem_signedRoots _).mpr (hs.support _ hne0 _ hv0 hv)
        have hδ4 : γ + -j.val ∈ weightNeg4 d := (mem_weightNeg4 d).mpr ⟨hmem, by
          rw [map_add, hγw, map_neg, (mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw j.property)).2,
            neg_neg]; abel, by rw [d.degree_add, hγdeg, hjdeg]; norm_num⟩
        have hle0 := (weightNeg4_pair_nonpos d hex hδ4).1 β hβK
        have hp1 : Lattice.pair (γ + -j.val) (d.coroot β) = 1 := by
          simp only [γ, add_pair, neg_pair, hαβ_eq, (d.reflection β hβr).1,
            hex.orthogonal hw j.property hβK hne]; norm_num
        omega
      · exact weight_zero_of_lt_neg4 d hex hs.support hΓ (by omega) hv
    -- Helper: `γ - (-β) = α + 2β ∉ Φ` (via `3 ∤ -1`!), so `[E_γ, E_{-β}] = E_α`!
    have hnot_add2β : γ - (-β) ∉ d.signedRoots := by
      intro hmem
      have hmet_eq : d.metric α.val α.val = d.metric β β := by
        have h1 := d.metric_pair hβr α.val; rw [hαβ_eq] at h1
        have h2 := signedCoroot_metric_pair d hαs β; rw [hβα_eq, d.metric_symm β α.val] at h2
        omega
      have hαpos : 0 < d.metric α.val α.val := signedCoroot_metric_pos d hαs
      have hmet_δ : d.metric (γ - (-β)) (γ - (-β)) = 3 * d.metric α.val α.val := by
        have h1 := d.metric_pair hβr α.val; rw [hαβ_eq] at h1
        have heq : γ - (-β) = α.val + (2 : ℤ) • β := by simp only [γ, two_zsmul]; abel
        rw [heq, metric_add_left, metric_add_right, metric_add_right, d.metric_smul, metric_smul_right,
          d.metric_smul, metric_smul_right, d.metric_symm β α.val, hmet_eq]; linarith only [h1]
      have hex_β' : ∃ β' ∈ d.cascade, β' ≠ β ∧ Lattice.pair α.val (d.coroot β') ≠ 0 := by
        by_contra hall; push Not at hall
        have hdeg1 : d.degree α.val = -1 := by
          rw [d.degree_sum, Finset.sum_eq_single β (fun β' hβ' hne => hall β' hβ' hne)
            (fun h => (h hβK).elim), hαβ_eq]
        omega
      obtain ⟨β', hβ'K, hne', hαβ'_ne⟩ := hex_β'
      have hβ'r := d.recursion.subset hβ'K
      have hβ'α : Lattice.pair β' (signedCoroot d α.val) = -1 := hnp.2 β' hβ'K hαβ'_ne
      have hm_β'α : 2 * d.metric β' α.val = -d.metric α.val α.val := by
        have h := signedCoroot_metric_pair d hαs β'; rw [hβ'α] at h; linarith only [h]
      have hm_β'β : d.metric β' β = 0 := by
        have h := d.metric_pair hβr β'; rw [hex.orthogonal hw hβ'K hβK hne', zero_mul] at h; omega
      have hm_β'δ : 2 * d.metric β' (γ - (-β)) = -d.metric α.val α.val := by
        have heq : γ - (-β) = α.val + (2 : ℤ) • β := by simp only [γ, two_zsmul]; abel
        rw [heq, metric_add_right, metric_smul_right, hm_β'β]; linarith only [hm_β'α]
      have hp_δ := signedCoroot_metric_pair d hmem β'
      rw [hmet_δ] at hp_δ
      have hdiv : 3 * Lattice.pair β' (signedCoroot d (γ - (-β))) = -1 :=
        mul_right_cancel₀ hαpos.ne' (by linarith only [hp_δ, hm_β'δ])
      omega
    have had_βγ : G.model.ad (fr.E (-β)) (fr.E γ) = fr.E α.val := by
      have hpair_γ_nβ : Lattice.pair γ (signedCoroot d (-β)) = -1 := by
        rw [signedCoroot_neg hs.support hβs, signedCoroot_eq_pos hβr, pair_neg_right]
        simp only [γ, add_pair, hαβ_eq, (d.reflection β hβr).1]; norm_num
      have h := ad_E_m1 fr hs hnod hrank (neg_mem_negatedRoots hβR) hγR hnot_add2β hpair_γ_nβ
      rw [ad_comm] at h
      have heq : γ + -β = α.val := by simp only [γ]; abel
      rwa [heq] at h
    have hhi_β : ∀ n : ℕ, 1 < n → qγ.term (p.member ⟨β, hβK⟩).minus.vector n = 0 := fun n hn => by
      have hwt := qγ.term_weight (p.member ⟨β, hβK⟩).minus.vector_weight n
      have hΓ : -β + (n : ℤ) • γ ∈ d.Γ :=
        d.Γ.add_mem (d.Γ.neg_mem (hex.root_gamma hw β hβK)) (d.Γ.smul_mem (n : ℤ) hγΓ)
      have hdeg : d.degree (-β + (n : ℤ) • γ) < -4 := by
        rw [d.degree_add, Data.degree, Data.degree, neg_pair, smul_pair]
        change -d.degree β + (n : ℤ) * d.degree γ < -4
        rw [hex.degree_root hw β hβK, hγdeg]; omega
      exact weight_zero_of_lt_neg4 d hex hs.support hΓ hdeg hwt
    -- Exact commutator `gα * x_{-β}(1) * gα⁻¹ = x_α(1) * x_{-β}(1)`!
    have hconj_β : gα * (p.member ⟨β, hβK⟩).minus.u 1 * gα⁻¹ =
        (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1 *
          (p.member ⟨β, hβK⟩).minus.u 1 := by
      have hα_eq_add : γ + (-β) = α.val := by simp only [γ]; abel
      let qα' : F.Parameter (γ + (-β)) :=
        { u := (fr.param α.val hαR).u
          zero := (fr.param α.val hαR).zero
          add := (fr.param α.val hαR).add
          regular := (fr.param α.val hαR).regular
          scales := fun t x => by rw [hα_eq_add]; exact (fr.param α.val hαR).scales t x }
      have hqα'_vec : qα'.vector = fr.E α.val := by
        have h1 : fr.E α.val = (fr.param α.val hαR).vector := by
          unfold NCompatFrame.E; rw [dite_eq_left hαR]
        rw [h1]
        apply Subtype.ext; apply Dual.ext; intro f
        rw [Parameter.vector_apply, Parameter.vector_apply]
        have hp_eq : qα'.path.eval f = (fr.param α.val hαR).path.eval f := by
          apply Polynomial.funext; intro t
          rw [← Point.specializeAt_eval, ← Point.specializeAt_eval, Parameter.path_at, Parameter.path_at]
        rw [hp_eq]
      obtain ⟨c, hc⟩ := commutator_eq_root qγ (p.member ⟨β, hβK⟩).minus qα'
        (fun v hv => by
          rw [hqα'_vec]
          exact fr.E_spans hs.support hnod hrank hαR (hα_eq_add ▸ hv))
        (fun i j hi hj hne11 v hv => by
          have hΓ : (i : ℤ) • γ + (j : ℤ) • (-β) ∈ d.Γ :=
            d.Γ.add_mem (d.Γ.smul_mem (i : ℤ) hγΓ) (d.Γ.smul_mem (j : ℤ) (d.Γ.neg_mem (hex.root_gamma hw β hβK)))
          have hdeg : d.degree ((i : ℤ) • γ + (j : ℤ) • (-β)) < -4 := by
            rw [d.degree_add, Data.degree, Data.degree, smul_pair, smul_pair, neg_pair]
            change (i : ℤ) * d.degree γ + (j : ℤ) * (-d.degree β) < -4
            rw [hγdeg, hex.degree_root hw β hβK]; omega
          exact weight_zero_of_lt_neg4 d hex hs.support hΓ hdeg hv)
      have hc1 : c = 1 := commutator_scalar_one_of_bracket qγ (p.member ⟨β, hβK⟩).minus qα' hc hhi_β (by
        have hqγ_vec : qγ.vector = fr.E γ := by unfold NCompatFrame.E; rw [dite_eq_left hγR]
        have hm_vec : (p.member ⟨β, hβK⟩).minus.vector = fr.E (-β) := by
          rw [fr.E_neg_pos hs.support hβpos, fr.cascade_eq ⟨β, hβK⟩ hβpos]
        rw [hqγ_vec, hm_vec, hqα'_vec, had_βγ]) (by rw [hqα'_vec]; exact fr.E_ne_zero hs.support hnod hαR)
      have h := hc 1 1
      rw [hc1, one_mul, one_mul, mul_inv_rev] at h
      have hqα_eq : qα'.u 1 = (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1 :=
        (hpStar_neg4_u α 1).symm
      rw [← hqα_eq]
      calc gα * (p.member ⟨β, hβK⟩).minus.u 1 * gα⁻¹
          = (qγ.u 1 * (p.member ⟨β, hβK⟩).minus.u 1 * ((qγ.u 1)⁻¹ * ((p.member ⟨β, hβK⟩).minus.u 1)⁻¹)) *
              (p.member ⟨β, hβK⟩).minus.u 1 := by simp only [gα, mul_assoc, inv_mul_cancel, mul_one]
        _ = qα'.u 1 * (p.member ⟨β, hβK⟩).minus.u 1 := by rw [h]
    -- Action on `X`: `localAd gα X = X + fr.E α`!
    have hAd_X : localAd gα X = X + fr.E α.val := by
      rw [hX_eq, map_sum]
      have hterm : ∀ j ∈ d.cascade, localAd gα (fr.E (-j)) =
          fr.E (-j) + if j = β then fr.E α.val else 0 := by
        intro j hjK
        have hjpos := cascade_mem_posNegatedRoots hex hw hjK
        by_cases hjb : j = β
        · subst j
          rw [ite_eq_left rfl, fr.E_neg_pos hs.support hβpos, fr.cascade_eq ⟨β, hβK⟩ hβpos,
            parameter_expansion_exact qγ (p.member ⟨β, hβK⟩).minus.vector 1 hhi_β 1,
            Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one, one_smul,
            qγ.term_zero, qγ.term_one]
          have hqγ_vec : qγ.vector = fr.E γ := by unfold NCompatFrame.E; rw [dite_eq_left hγR]
          have hm_vec : (p.member ⟨β, hβK⟩).minus.vector = fr.E (-β) := by
            rw [fr.E_neg_pos hs.support hβpos, fr.cascade_eq ⟨β, hβK⟩ hβpos]
          rw [hqγ_vec, hm_vec, had_βγ]
        · rw [ite_eq_right hjb, add_zero, fr.E_neg_pos hs.support hjpos, fr.cascade_eq ⟨j, hjK⟩ hjpos]
          exact localAd_parameter_vector fun t => by
            rw [(hcomm_other ⟨j, hjK⟩ hjb t).eq, mul_inv_cancel_right]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hβK]
    -- Conjugation of `p.lowerProduct 1`!
    have hconj_lower : gα * p.lowerProduct 1 * gα⁻¹ =
        p.lowerProduct 1 * (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1 := by
      set qαu := (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1
      have hqα_comm : ∀ j : d.cascade, Commute qαu ((p.member j).minus.u 1) := fun j => by
        rw [show (p.member j).minus.u 1 = (pStar.member j).minus.u 1 by
          rw [fr.toRootGroups_member hs hnod hrank hex hw j]]
        exact weightNeg4_commute_cascade hex hs.support hp hw pStar hα4 j.property 1 1
      have hlist : ∀ (l : List d.cascade), l.Nodup →
          gα * (l.map fun j => (p.member j).minus.u 1).prod * gα⁻¹ =
            (l.map fun j => (p.member j).minus.u 1).prod *
              if ⟨β, hβK⟩ ∈ l then qαu else 1 := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons j l ih =>
          intro hnd
          obtain ⟨hj_not, hl_nd⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.prod_cons]
          have hstep : gα * ((p.member j).minus.u 1 * (l.map fun k => (p.member k).minus.u 1).prod) * gα⁻¹ =
              (gα * (p.member j).minus.u 1 * gα⁻¹) *
                (gα * (l.map fun k => (p.member k).minus.u 1).prod * gα⁻¹) := by
            simp only [mul_assoc, inv_mul_cancel_left]
          rw [hstep, ih hl_nd]
          by_cases hjb : j = ⟨β, hβK⟩
          · subst hjb
            rw [ite_eq_right hj_not, mul_one, ite_eq_left (List.mem_cons_self ..), hconj_β]
            have hc_l : Commute qαu ((l.map fun k => (p.member k).minus.u 1).prod) :=
              OrderedProduct.commute fun k _ => hqα_comm k
            calc qαu * (p.member ⟨β, hβK⟩).minus.u 1 * (l.map fun k => (p.member k).minus.u 1).prod
                = (p.member ⟨β, hβK⟩).minus.u 1 * (qαu * (l.map fun k => (p.member k).minus.u 1).prod) := by
                  rw [(hqα_comm ⟨β, hβK⟩).eq, mul_assoc]
              _ = (p.member ⟨β, hβK⟩).minus.u 1 * (l.map fun k => (p.member k).minus.u 1).prod * qαu := by
                  rw [hc_l.eq, mul_assoc]
          · have hjb' : j.val ≠ β := fun h => hjb (Subtype.ext h)
            have hcj : gα * (p.member j).minus.u 1 * gα⁻¹ = (p.member j).minus.u 1 := by
              rw [(hcomm_other j hjb' 1).eq, mul_inv_cancel_right]
            have hiff : ⟨β, hβK⟩ ∈ j :: l ↔ ⟨β, hβK⟩ ∈ l := by
              simp [List.mem_cons, Ne.symm hjb]
            rw [hcj, mul_assoc]
            by_cases hmem : ⟨β, hβK⟩ ∈ l
            · rw [ite_eq_left hmem, ite_eq_left (hiff.mpr hmem)]
            · rw [ite_eq_right hmem, ite_eq_right (fun h => hmem (hiff.mp h))]
      have hmem_ord : ⟨β, hβK⟩ ∈ d.order := List.mem_toFinset.mp (by rw [d.order_finset]; exact Finset.mem_univ _)
      have h := hlist d.order (d.ordered_nodup d.ordered)
      rwa [ite_eq_left hmem_ord] at h
    exact ⟨gα, hcomm_neg4, hfix_neg4, hAd_X, hconj_lower⟩
  -- Choose `gα` for each `α : weightNeg4 d` and multiply along `neg4List d`!
  choose gα hgα_comm hgα_fix hgα_X hgα_lower using hstep_α
  have hlist_ind : ∀ (l : List (weightNeg4 d)), l.Nodup →
      let zl := (l.map gα).prod
      localAd zl (X + ∑ α ∈ l.toFinset, fr.E α.val) = X ∧
      zl * p.lowerProduct 1 * zl⁻¹ =
        p.lowerProduct 1 * (l.map fun α =>
          (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1).prod := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil, List.toFinset_nil, Finset.sum_empty, add_zero,
        localAd_one, one_mul, inv_one, mul_one, and_self]
    | cons α l ih =>
      intro hnd
      obtain ⟨hα_not, hl_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨ih_X, ih_low⟩ := ih hl_nd
      set zl := (l.map gα).prod
      dsimp only
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.toFinset_cons,
        Finset.sum_insert (fun h => hα_not (List.mem_toFinset.mp h))]
      constructor
      · -- First apply `zl`, wait: `gα α * zl` applies `zl` FIRST, then `gα α`!
        -- Better: rewrite `zl * gα α`? Wait: `gα α` fixes ALL `fr.E α'` (`α' ∈ weightNeg4 d`),
        -- so apply `gα α` FIRST or `zl` FIRST? If we define `zl` with `List.reverse` OR prove
        -- `localAd (gα α) (localAd zl ...)` directly:
        -- Wait: `localAd zl` fixes `fr.E α` too!! Because EVERY `gα α'` fixes EVERY `fr.E α''`!!
        have hzl_fix : ∀ (m : List (weightNeg4 d)) (α' : F.P), α' ∈ weightNeg4 d →
            localAd (m.map gα).prod (fr.E α') = fr.E α' := by
          intro m α' hα'
          induction m with
          | nil => exact localAd_one _
          | cons β m' ih' =>
            rw [List.map_cons, List.prod_cons, localAd_mul, ih', hgα_fix β α' hα']
        rw [localAd_mul, show X + (fr.E α.val + ∑ x ∈ l.toFinset, fr.E x.val) =
          fr.E α.val + (X + ∑ x ∈ l.toFinset, fr.E x.val) by abel,
          map_add, hzl_fix l α.val α.property, ih_X, map_add, hgα_fix α α.val α.property, hgα_X α,
          add_comm (fr.E α.val), add_assoc, lie_add_self, add_zero]
      · -- Conjugation of `p.lowerProduct 1` by `gα α * zl`!
        rw [mul_inv_rev]
        have hconj1 : gα α * zl * p.lowerProduct 1 * (zl⁻¹ * (gα α)⁻¹) =
            gα α * (zl * p.lowerProduct 1 * zl⁻¹) * (gα α)⁻¹ := by simp only [mul_assoc]
        rw [hconj1, ih_low]
        set corrL := (l.map fun x =>
          (pStar.root (-x.val) (weightNeg4_neg_mem_roots d hex hp x.property)).minus.u 1).prod
        have hcomm_corr : Commute (gα α) corrL :=
          OrderedProduct.commute fun x _ => hgα_comm α x 1
        calc gα α * (p.lowerProduct 1 * corrL) * (gα α)⁻¹
            = (gα α * p.lowerProduct 1 * (gα α)⁻¹) * (gα α * corrL * (gα α)⁻¹) := by
              simp only [mul_assoc, inv_mul_cancel_left]
          _ = (p.lowerProduct 1 *
                (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1) * corrL := by
              rw [hgα_lower α, hcomm_corr.eq, mul_inv_cancel_right]
          _ = p.lowerProduct 1 *
                ((pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1 * corrL) := by
              rw [mul_assoc]
  obtain ⟨hz_X, hz_low⟩ := hlist_ind (neg4List d) (neg4List_nodup d)
  set z := ((neg4List d).map gα).prod
  refine ⟨z, ?_, ?_, ?_⟩
  · -- `(z * u) * p.n * (z * u)⁻¹ = yStar hex hp pStar`
    rw [mul_inv_rev]
    calc z * p.upperProduct 1 * p.n * ((p.upperProduct 1)⁻¹ * z⁻¹)
        = z * (p.upperProduct 1 * p.n * (p.upperProduct 1)⁻¹) * z⁻¹ := by simp only [mul_assoc]
      _ = z * p.lowerProduct 1 * z⁻¹ := by rw [hstr.upper_inv 1, hstr.gauss]
      _ = p.lowerProduct 1 * ((neg4List d).map fun α =>
            (pStar.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u 1).prod := hz_low
      _ = yStar hex hp pStar := by
          rw [yStar, correctedPoint, correctionProduct, fr.toRootGroups_lowerProduct hs hnod hrank hex hw 1]
          congr 2
          refine List.map_congr_left fun α _ => ?_
          rw [one_pow]
  · -- `localAd (z * u) (SStar fr) = X`
    rw [localAd_mul, localAd_upper_SStar fr red hs hnod hrank hex hw]
    have hsum_eq : ∑ α ∈ (neg4List d).toFinset, fr.E α.val = ∑ α ∈ weightNeg4 d, fr.E α := by
      have htf : (neg4List d).toFinset = (weightNeg4 d).attach := by
        ext x; simp [neg4List]
      rw [htf, Finset.sum_attach (weightNeg4 d) fr.E]
    rwa [hsum_eq] at hz_X
  · -- `localAd z (fr.E α) = fr.E α` for all `α ∈ weightNeg4 d`
    intro α hα
    have hfix_m : ∀ (m : List (weightNeg4 d)), localAd (m.map gα).prod (fr.E α) = fr.E α := by
      intro m
      induction m with
      | nil => exact localAd_one _
      | cons β m' ih' => rw [List.map_cons, List.prod_cons, localAd_mul, ih', hgα_fix β α hα]
    exact hfix_m (neg4List d)

/-- **Universal `z`-conjugation (`prop:fixed-vector`, `baseline/cohomology.tex` L1220–1241)**:
For `pStar := fr.toRootGroups hs hnod hrank`, there exists `g = z * p.upperProduct 1 ∈ G(K)`
conjugating `(p.n, S_*)` to `(y_*, X)` where `y_* = (correctedArc hex hp pStar).specialize 1`
and `X = (p.curve hstr).tangent = (correctedArc hex hp pStar).tangent`! -/
theorem exists_z_conjugation (red : G.Reductive) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights) (hw : d.InvolutiveLongest) :
    let pStar := fr.toRootGroups hs hnod hrank
    ∃ g : G.Point K,
      g * p.n * g⁻¹ = yStar hex hp pStar ∧
      localAd g (SStar fr) = (p.curve (hs.support.strong p)).tangent := by
  obtain ⟨z, h1, h2, _⟩ := exists_z_conjugation_fixing_neg4 fr red hs hnod hrank hex hp hw
  exact ⟨z * p.upperProduct 1, h1, h2⟩

/-- **`G.rsq (SStar fr) = 0`**: `S_*` lies in the restricted nullcone `N` (`prop:fixed-vector`)! -/
theorem SStar_rsq (red : G.Reductive) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights) (hw : d.InvolutiveLongest) :
    G.rsq (SStar fr) = 0 := by
  obtain ⟨g, _, hAd⟩ := exists_z_conjugation fr red hs hnod hrank hex hp hw
  have h1 : localAd g (G.rsq (SStar fr)) = 0 := by
    rw [← localAd_sq, hAd, (p.curve (hs.support.strong p)).tangent_rsq]
  have h2 := congrArg (localAd g⁻¹) h1
  rwa [← localAd_mul, inv_mul_cancel, localAd_one, map_zero] at h2

/-- **Stabilizer containment `J_{y_*} ≤ J_X` (`prop:fixed-vector`, `baseline/cohomology.tex` L1234–1241)**:
Every `h ∈ G(K)` centralizing the corrected basepoint `y_* = yStar hex hp pStar` fixes
`X = (p.curve hstr).tangent` under `localAd`! -/
theorem stabilizer_yStar_le_stabilizer_X (red : G.Reductive) (hs : p.RootSpaces)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus) :
    let pStar := fr.toRootGroups hs hnod hrank
    ∀ h : G.Point K, h * yStar hex hp pStar * h⁻¹ = yStar hex hp pStar →
      localAd h (p.curve (hs.support.strong p)).tangent = (p.curve (hs.support.strong p)).tangent := by
  intro pStar h hy
  obtain ⟨g, hgn, hgS⟩ := exists_z_conjugation fr red hs hnod hrank hex hp hw
  set h' := g⁻¹ * h * g
  have hh'_n : h' * p.n * h'⁻¹ = p.n := by
    dsimp only [h']
    rw [mul_inv_rev, mul_inv_rev, inv_inv]
    calc g⁻¹ * h * g * p.n * (g⁻¹ * (h⁻¹ * g))
        = g⁻¹ * (h * (g * p.n * g⁻¹) * h⁻¹) * g := by simp only [mul_assoc]
      _ = g⁻¹ * (g * p.n * g⁻¹) * g := by rw [hgn, hy, ← hgn]
      _ = p.n := by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  have hfix' : localAd h' (SStar fr) = SStar fr :=
    stabilizer_n_le_stabilizer_SStar fr red hs hnod hrank hex hw himp hopp h' hh'_n
  have hgh' : g * h' = h * g := by simp only [h', mul_assoc, mul_inv_cancel_left]
  calc localAd h (p.curve (hs.support.strong p)).tangent
      = localAd h (localAd g (SStar fr)) := by rw [hgS]
    _ = localAd (h * g) (SStar fr) := (localAd_mul h g _).symm
    _ = localAd (g * h') (SStar fr) := by rw [← hgh']
    _ = localAd g (localAd h' (SStar fr)) := localAd_mul g h' _
    _ = localAd g (SStar fr) := by rw [hfix']
    _ = (p.curve (hs.support.strong p)).tangent := hgS

end ZConjugation
end
end CharTwo.Extension.FixedVectorOrbit

#print axioms CharTwo.Extension.FixedVectorOrbit.localAd_exchanged_SStar
#print axioms CharTwo.Extension.FixedVectorOrbit.stabilizer_n_le_stabilizer_SStar
#print axioms CharTwo.Extension.FixedVectorOrbit.short_cascade_component_sum_mem
#print axioms CharTwo.Extension.FixedVectorOrbit.localAd_upper_SStar
#print axioms CharTwo.Extension.FixedVectorOrbit.exists_z_conjugation
#print axioms CharTwo.Extension.FixedVectorOrbit.SStar_rsq
#print axioms CharTwo.Extension.FixedVectorOrbit.stabilizer_yStar_le_stabilizer_X
