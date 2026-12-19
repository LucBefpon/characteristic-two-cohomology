import CharTwo.SymbolCascadeCommute
import CharTwo.SymbolRootMetric
import CharTwo.SymbolParityLattice
import CharTwo.CascadeCurve
import CharTwo.CascadeVector
import CharTwo.SymbolRootFrame
import CharTwo.VertexOrbitCascade

/-!
# Weight bounds on `L = Z_G(T₀)`, the corrected cascade curve `x̃(t)` (`eq:corrected`),
and the one-term bilinear commutator formula

This module establishes the first part of Proposition `prop:fixed-vector` (`baseline/cohomology.tex`
L1208–1241) and the general one-term commutator formula needed for conjugation by `z` and closed
`A₂` commutators:

1. **Weight bound on `R = {α ∈ Φ : w₀ α = -α}`** (classification-free!):
   For every root `γ ∈ negatedRoots d`,
   - `2 · γ = ∑_{β ∈ K} ⟨γ, β^∨⟩ β` and `4 = ∑_{β ∈ K} ⟨γ, β^∨⟩ ⟨β, γ^∨⟩`;
   - `∑_{β ∈ K} |⟨γ, β^∨⟩| ≤ 4`, hence `-4 ≤ d.degree γ ≤ 4` and `Even (d.degree γ)`;
   - Every `α ∈ weightNeg4 d` (`R_{-4}`) satisfies `-α ∈ d.roots`, `α ∉ ±d.cascade`,
     `∀ β ∈ K, ⟨α, β^∨⟩ ≤ 0`, and `∀ β ∈ K, ⟨α, β^∨⟩ ≠ 0 → ⟨β, α^∨⟩ = -1`;
   - No nonzero weight vector in `G.lie` has weight `x ∈ d.Γ` with `d.degree x < -4`.
2. **Corrected cascade curve `x̃(t)` (`eq:corrected`)**:
   - All factors `x_α(t²)` (`α ∈ R_{-4}`) commute pairwise and with all `x_{-β}(t)` (`β ∈ K`).
   - `correctedArc` is a `G.Arc K` specializing to `x̃(t) = x(t) ∏_{α ∈ R_{-4}} x_α(t²)`,
     an additive homomorphism `K → G.Point K` of involutions (`x̃(s+t) = x̃(s) x̃(t)`, `x̃(t)² = 1`),
     with exact velocity `correctedArc.tangent = (p.curve strong).tangent` (`= X`) and
     scaling law `correctedArc.Dilates d` (`η(s)⁻¹ x̃(t) η(s) = x̃(s² t)`).
3. **One-term bilinear commutator formula** via `TwoJet.constant`:
   Whenever `i • a + j • b` (`i, j > 0`) supports no nonzero Lie weight vector except possibly at
   `(i, j) = (1, 1)` (where `r : F.Parameter (a + b)` spans the weight space), there exists a
   unique scalar `c : K` such that `p.u x * q.u y * (q.u y * p.u x)⁻¹ = r.u (c * x * y)` for all
   `x, y : K`, and `c • r.vector = TwoJet.tangent ...` (and equals `G.model.ad p.vector q.vector`).
-/

namespace CharTwo.Extension.RootWeights
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem pair_neg_right {r : ℕ} (a b : Lattice r) :
    Lattice.pair a (-b) = -Lattice.pair a b := by
  simp only [Lattice.pair, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

section WeightBounds

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

/-- Roots of `L = Z_G(T₀)`: the signed roots negated by `w₀`, i.e., `R = Φ ∩ Γ`. -/
def negatedRoots : Finset F.P :=
  d.signedRoots.filter (fun α => d.w₀ α = -α)

/-- The set `R_{-4} = {α ∈ R : ⟨α, η⟩ = -4}` of weight-`-4` roots of `L`. -/
def weightNeg4 : Finset F.P :=
  (negatedRoots d).filter (fun α => d.degree α = -4)

open Classical in
/-- Coroot of any signed root `γ ∈ Φ`: `d.coroot γ` if `γ > 0`, and `-d.coroot (-γ)` otherwise. -/
def signedCoroot (γ : F.P) : F.Y :=
  if γ ∈ d.roots then d.coroot γ else -d.coroot (-γ)

theorem mem_negatedRoots {γ : F.P} :
    γ ∈ negatedRoots d ↔ γ ∈ d.signedRoots ∧ d.w₀ γ = -γ :=
  Finset.mem_filter

theorem mem_negatedRoots_iff_mem_Γ {γ : F.P} :
    γ ∈ negatedRoots d ↔ γ ∈ d.signedRoots ∧ γ ∈ d.Γ := by
  rw [mem_negatedRoots, d.mem_Γ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, neg_neg]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [← neg_eq_iff_eq_neg]; exact h2.symm⟩

theorem mem_weightNeg4 {α : F.P} :
    α ∈ weightNeg4 d ↔ α ∈ d.signedRoots ∧ d.w₀ α = -α ∧ d.degree α = -4 := by
  rw [weightNeg4, Finset.mem_filter, mem_negatedRoots, and_assoc]

theorem signedCoroot_pair_self {γ : F.P} (hγ : γ ∈ d.signedRoots) :
    Lattice.pair γ (signedCoroot d γ) = 2 := by
  classical
  unfold signedCoroot
  split_ifs with hpos
  · exact (d.reflection γ hpos).1
  · have hneg : -γ ∈ d.roots := ((d.mem_signedRoots γ).mp hγ).resolve_left hpos
    rw [pair_neg_right, ← neg_pair]
    exact (d.reflection (-γ) hneg).1

variable [Infinite K]

theorem signedCoroot_metric_pair {γ : F.P} (hγ : γ ∈ d.signedRoots) (x : F.P) :
    Lattice.pair x (signedCoroot d γ) * d.metric γ γ = 2 * d.metric x γ := by
  classical
  unfold signedCoroot
  split_ifs with hpos
  · exact d.metric_pair hpos x
  · have hneg : -γ ∈ d.roots := ((d.mem_signedRoots γ).mp hγ).resolve_left hpos
    have hm := d.metric_pair hneg x
    have hnn : d.metric (-γ) (-γ) = d.metric γ γ := by
      rw [metric_neg, d.metric_symm, metric_neg, neg_neg]
    have hxn : d.metric x (-γ) = -d.metric x γ := by
      rw [d.metric_symm, metric_neg, d.metric_symm]
    rw [hnn, hxn] at hm
    rw [pair_neg_right, neg_mul, hm]
    ring

theorem signedCoroot_metric_pos {γ : F.P} (hγ : γ ∈ d.signedRoots) : 0 < d.metric γ γ := by
  rcases (d.mem_signedRoots γ).mp hγ with hpos | hneg
  · exact d.metric_pos ((d.positive γ).mp hpos).1
  · have hne : γ ≠ 0 := neg_ne_zero.mp ((d.positive (-γ)).mp hneg).1
    exact d.metric_pos hne

omit [Infinite K] in
/-- The fundamental norm identity `4 = ∑_{β ∈ K} ⟨γ, β^∨⟩ ⟨β, γ^∨⟩` for every `γ ∈ R`. -/
theorem negatedRoots_norm_sum (hex : d.Expansion) {γ : F.P} (hγ : γ ∈ negatedRoots d) :
    ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) * Lattice.pair β (signedCoroot d γ) = 4 := by
  obtain ⟨hγs, hγΓ⟩ := (mem_negatedRoots_iff_mem_Γ d).mp hγ
  have htw : γ + γ = ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) • β := hex.twice hγΓ
  have hpair := congrArg (fun x : F.P => Lattice.pair x (signedCoroot d γ)) htw
  rw [add_pair, signedCoroot_pair_self d hγs, sum_pair] at hpair
  have hterm : ∑ β ∈ d.cascade, Lattice.pair (Lattice.pair γ (d.coroot β) • β) (signedCoroot d γ) =
      ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) * Lattice.pair β (signedCoroot d γ) :=
    Finset.sum_congr rfl fun β _ => smul_pair _ _ _
  rw [hterm] at hpair
  omega

/-- For every `γ ∈ R` and `β ∈ K`, `⟨γ, β^∨⟩` and `⟨β, γ^∨⟩` have the same sign, and
`|⟨γ, β^∨⟩| ≤ ⟨γ, β^∨⟩ * ⟨β, γ^∨⟩`. -/
theorem pair_abs_le_prod {γ β : F.P} (hγ : γ ∈ d.signedRoots) (hβ : β ∈ d.roots) :
    |Lattice.pair γ (d.coroot β)| ≤
      Lattice.pair γ (d.coroot β) * Lattice.pair β (signedCoroot d γ) := by
  set m := Lattice.pair γ (d.coroot β)
  set n := Lattice.pair β (signedCoroot d γ)
  have hβpos : 0 < d.metric β β := d.metric_pos ((d.positive β).mp hβ).1
  have hγpos : 0 < d.metric γ γ := signedCoroot_metric_pos d hγ
  have hrel : m * d.metric β β = n * d.metric γ γ := by
    calc
      m * d.metric β β = 2 * d.metric γ β := d.metric_pair hβ γ
      _ = 2 * d.metric β γ := by rw [d.metric_symm]
      _ = n * d.metric γ γ := (signedCoroot_metric_pair d hγ β).symm
  by_cases hm : m = 0
  · rw [hm]; simp
  · have hn : n ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hrel
      exact hm (mul_eq_zero.mp hrel |>.resolve_right hβpos.ne')
    rcases lt_or_gt_of_ne hm with hmneg | hmpos
    · have hnneg : n < 0 := by nlinarith
      rw [abs_of_neg hmneg]
      nlinarith
    · have hnpos : 0 < n := by nlinarith
      rw [abs_of_pos hmpos]
      nlinarith

/-- Classification-free `L¹` bound `∑_{β ∈ K} |⟨γ, β^∨⟩| ≤ 4` for every `γ ∈ R`. -/
theorem negatedRoots_abs_sum_le_four (hex : d.Expansion) {γ : F.P} (hγ : γ ∈ negatedRoots d) :
    ∑ β ∈ d.cascade, |Lattice.pair γ (d.coroot β)| ≤ 4 := by
  have hγs := ((mem_negatedRoots d).mp hγ).1
  calc
    ∑ β ∈ d.cascade, |Lattice.pair γ (d.coroot β)|
      ≤ ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) * Lattice.pair β (signedCoroot d γ) :=
        Finset.sum_le_sum fun β hβ => pair_abs_le_prod d hγs (d.recursion.subset hβ)
    _ = 4 := negatedRoots_norm_sum d hex hγ

/-- Classification-free `η`-weight bound `-4 ≤ d.degree γ ≤ 4` for every `γ ∈ R`. -/
theorem negatedRoots_degree_bounds (hex : d.Expansion) {γ : F.P} (hγ : γ ∈ negatedRoots d) :
    -4 ≤ d.degree γ ∧ d.degree γ ≤ 4 := by
  have habs : |d.degree γ| ≤ 4 := by
    rw [d.degree_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (negatedRoots_abs_sum_le_four d hex hγ)
  exact abs_le.mp habs

omit [Infinite K] in
/-- Every root `γ ∈ R` has even `η`-weight. -/
theorem negatedRoots_degree_even [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) {γ : F.P} (hγ : γ ∈ negatedRoots d) :
    Even (d.degree γ) := by
  obtain ⟨hγs, hγΓ⟩ := (mem_negatedRoots_iff_mem_Γ d).mp hγ
  have hmod : d.degree γ ≡ d.height γ [ZMOD 2] := d.degree_mod_height red hγΓ
  have hev_ht : Even (d.height γ) := by
    rcases (d.mem_signedRoots γ).mp hγs with hpos | hneg
    · exact d.height_root_even red hpos
    · have h := d.height_root_even red hneg
      rw [height, neg_pair] at h
      exact even_neg.mp h
  rw [even_iff_two_dvd] at hev_ht ⊢
  have h0 : d.height γ ≡ 0 [ZMOD 2] := Int.modEq_zero_iff_dvd.mpr hev_ht
  exact Int.modEq_zero_iff_dvd.mp (hmod.trans h0)

/-- For every `α ∈ R_{-4}`, all cascade pairings are nonpositive, their negatives sum to `4`,
and every nonzero pairing has opposite pairing `-1`. -/
theorem weightNeg4_pair_nonpos (hex : d.Expansion) {α : F.P} (hα : α ∈ weightNeg4 d) :
    (∀ β ∈ d.cascade, Lattice.pair α (d.coroot β) ≤ 0) ∧
    (∀ β ∈ d.cascade, Lattice.pair α (d.coroot β) ≠ 0 →
      Lattice.pair β (signedCoroot d α) = -1) := by
  have hαR : α ∈ negatedRoots d := (Finset.mem_filter.mp hα).1
  have hαdeg : d.degree α = -4 := (Finset.mem_filter.mp hα).2
  have hαs := ((mem_negatedRoots d).mp hαR).1
  have habs_sum : ∑ β ∈ d.cascade, |Lattice.pair α (d.coroot β)| ≤ 4 :=
    negatedRoots_abs_sum_le_four d hex hαR
  have hneg_sum : ∑ β ∈ d.cascade, (-Lattice.pair α (d.coroot β)) = 4 := by
    rw [Finset.sum_neg_distrib, ← d.degree_sum, hαdeg]
    rfl
  have hle : ∀ β ∈ d.cascade, -Lattice.pair α (d.coroot β) ≤ |Lattice.pair α (d.coroot β)| :=
    fun β _ => neg_le_abs _
  have heq_abs : ∀ β ∈ d.cascade, -Lattice.pair α (d.coroot β) = |Lattice.pair α (d.coroot β)| := by
    have hsum_eq : ∑ β ∈ d.cascade, (-Lattice.pair α (d.coroot β)) =
        ∑ β ∈ d.cascade, |Lattice.pair α (d.coroot β)| := by
      have h1 : ∑ β ∈ d.cascade, (-Lattice.pair α (d.coroot β)) ≤
          ∑ β ∈ d.cascade, |Lattice.pair α (d.coroot β)| := Finset.sum_le_sum hle
      omega
    intro β hβ
    by_contra hne
    have hlt : -Lattice.pair α (d.coroot β) < |Lattice.pair α (d.coroot β)| :=
      lt_of_le_of_ne (hle β hβ) hne
    have hstrict := Finset.sum_lt_sum hle ⟨β, hβ, hlt⟩
    omega
  have hnonpos : ∀ β ∈ d.cascade, Lattice.pair α (d.coroot β) ≤ 0 := by
    intro β hβ
    have h := heq_abs β hβ
    have hnn : 0 ≤ |Lattice.pair α (d.coroot β)| := abs_nonneg _
    omega
  refine ⟨hnonpos, ?_⟩
  have hsum_prod : ∑ β ∈ d.cascade, |Lattice.pair α (d.coroot β)| =
      ∑ β ∈ d.cascade, Lattice.pair α (d.coroot β) * Lattice.pair β (signedCoroot d α) := by
    have h1 : ∑ β ∈ d.cascade, |Lattice.pair α (d.coroot β)| = 4 := by
      rw [← hneg_sum]
      exact Finset.sum_congr rfl fun β hβ => (heq_abs β hβ).symm
    rw [h1, negatedRoots_norm_sum d hex hαR]
  have heq_prod : ∀ β ∈ d.cascade,
      |Lattice.pair α (d.coroot β)| =
        Lattice.pair α (d.coroot β) * Lattice.pair β (signedCoroot d α) := by
    intro β hβ
    by_contra hne
    have hle' : ∀ b ∈ d.cascade, |Lattice.pair α (d.coroot b)| ≤
        Lattice.pair α (d.coroot b) * Lattice.pair b (signedCoroot d α) :=
      fun b hb => pair_abs_le_prod d hαs (d.recursion.subset hb)
    have hstrict := Finset.sum_lt_sum hle' ⟨β, hβ, lt_of_le_of_ne (hle' β hβ) hne⟩
    omega
  intro β hβ hne
  have hm := hnonpos β hβ
  have hp := heq_prod β hβ
  rw [abs_of_nonpos hm] at hp
  have h1 : Lattice.pair α (d.coroot β) * (-1) =
      Lattice.pair α (d.coroot β) * Lattice.pair β (signedCoroot d α) := by
    linarith
  exact (mul_left_cancel₀ hne h1).symm

/-- Every root `α ∈ R_{-4}` is negative: `-α ∈ d.roots`. -/
theorem weightNeg4_neg_mem_roots (hex : d.Expansion) (hp : d.PositiveHeights)
    {α : F.P} (hα : α ∈ weightNeg4 d) :
    -α ∈ d.roots := by
  have hαR : α ∈ negatedRoots d := (Finset.mem_filter.mp hα).1
  obtain ⟨hαs, hαΓ⟩ := (mem_negatedRoots_iff_mem_Γ d).mp hαR
  rcases (d.mem_signedRoots α).mp hαs with hpos | hneg
  · exfalso
    have hht : 0 < d.height α := hp α hpos
    have htw : α + α = ∑ β ∈ d.cascade, Lattice.pair α (d.coroot β) • β := hex.twice hαΓ
    have hnonpos := (weightNeg4_pair_nonpos d hex hα).1
    have hht2 : d.height (α + α) ≤ 0 := by
      rw [htw, height, sum_pair]
      refine Finset.sum_nonpos fun β hβ => ?_
      rw [smul_pair]
      exact mul_nonpos_of_nonpos_of_nonneg (hnonpos β hβ)
        (hp β (d.recursion.subset hβ)).le
    rw [d.height_add] at hht2
    omega
  · exact hneg

/-- No nonzero Lie weight vector has weight `x ∈ d.Γ` with `d.degree x < -4`. -/
theorem weight_zero_of_lt_neg4 (hex : d.Expansion) (hs : d.RootSupport)
    {x : F.P} (hxΓ : x ∈ d.Γ) (hdeg : d.degree x < -4)
    {v : G.lie} (hv : F.T.Weight x v) : v = 0 := by
  by_contra hne
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, d.degree_zero] at hdeg
    omega
  have hxs : x ∈ d.signedRoots := (d.mem_signedRoots x).mpr (hs x hx0 v hne hv)
  have hxR : x ∈ negatedRoots d := (mem_negatedRoots_iff_mem_Γ d).mpr ⟨hxs, hxΓ⟩
  have hbd := (negatedRoots_degree_bounds d hex hxR).1
  omega

omit [Infinite K] in
/-- Every `α ∈ R_{-4}` has `α ∉ d.cascade` and `-α ∉ d.cascade`. -/
theorem weightNeg4_not_mem_cascade (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {α : F.P} (hα : α ∈ weightNeg4 d) :
    α ∉ d.cascade ∧ -α ∉ d.cascade := by
  have hdeg : d.degree α = -4 := (Finset.mem_filter.mp hα).2
  constructor
  · intro hmem
    have h2 : d.degree α = 2 := hex.degree_root hw α hmem
    omega
  · intro hmem
    have h2 : d.degree (-α) = 2 := hex.degree_root hw (-α) hmem
    rw [Data.degree, neg_pair] at h2
    change -d.degree α = 2 at h2
    omega

end WeightBounds

section CorrectedCurve

variable {K A : Type} [Field K] [CharP K 2] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] in
/-- Pairwise commutation of all `R_{-4}` root subgroups with each other and with `-K`. -/
theorem weightNeg4_commute_weightNeg4 (hex : d.Expansion) (hs : d.RootSupport)
    (hp : d.PositiveHeights) (p : d.RootGroups)
    {α₁ α₂ : F.P} (h₁ : α₁ ∈ weightNeg4 d) (h₂ : α₂ ∈ weightNeg4 d) (x y : K) :
    Commute ((p.root (-α₁) (weightNeg4_neg_mem_roots d hex hp h₁)).minus.u x)
      ((p.root (-α₂) (weightNeg4_neg_mem_roots d hex hp h₂)).minus.u y) := by
  have h₁Γ : α₁ ∈ d.Γ := ((mem_negatedRoots_iff_mem_Γ d).mp (Finset.mem_filter.mp h₁).1).2
  have h₂Γ : α₂ ∈ d.Γ := ((mem_negatedRoots_iff_mem_Γ d).mp (Finset.mem_filter.mp h₂).1).2
  have hd₁ : d.degree α₁ = -4 := (Finset.mem_filter.mp h₁).2
  have hd₂ : d.degree α₂ = -4 := (Finset.mem_filter.mp h₂).2
  apply Parameter.commutes
  intro i j hi hj v hv
  rw [neg_neg, neg_neg] at hv
  have hΓ : (i : ℤ) • α₁ + (j : ℤ) • α₂ ∈ d.Γ :=
    d.Γ.add_mem (d.Γ.smul_mem (i : ℤ) h₁Γ) (d.Γ.smul_mem (j : ℤ) h₂Γ)
  have hdeg : d.degree ((i : ℤ) • α₁ + (j : ℤ) • α₂) < -4 := by
    rw [d.degree_add, Data.degree, Data.degree, smul_pair, smul_pair]
    change (i : ℤ) * d.degree α₁ + (j : ℤ) * d.degree α₂ < -4
    rw [hd₁, hd₂]
    omega
  exact weight_zero_of_lt_neg4 d hex hs hΓ hdeg hv

omit [CharP K 2] in
theorem weightNeg4_commute_cascade (hex : d.Expansion) (hs : d.RootSupport)
    (hp : d.PositiveHeights) (hw : d.InvolutiveLongest) (p : d.RootGroups)
    {α β : F.P} (hα : α ∈ weightNeg4 d) (hβ : β ∈ d.cascade) (x y : K) :
    Commute ((p.root (-α) (weightNeg4_neg_mem_roots d hex hp hα)).minus.u x)
      ((p.root β (d.recursion.subset hβ)).minus.u y) := by
  have hαΓ : α ∈ d.Γ := ((mem_negatedRoots_iff_mem_Γ d).mp (Finset.mem_filter.mp hα).1).2
  have hβΓ : -β ∈ d.Γ := d.Γ.neg_mem (hex.root_gamma hw β hβ)
  have hdα : d.degree α = -4 := (Finset.mem_filter.mp hα).2
  have hdβ : d.degree (-β) = -2 := by
    rw [Data.degree, neg_pair]
    change -d.degree β = -2
    rw [hex.degree_root hw β hβ]
  apply Parameter.commutes
  intro i j hi hj v hv
  rw [neg_neg] at hv
  have hΓ : (i : ℤ) • α + (j : ℤ) • (-β) ∈ d.Γ :=
    d.Γ.add_mem (d.Γ.smul_mem (i : ℤ) hαΓ) (d.Γ.smul_mem (j : ℤ) hβΓ)
  have hdeg : d.degree ((i : ℤ) • α + (j : ℤ) • (-β)) < -4 := by
    rw [d.degree_add, Data.degree, Data.degree, smul_pair, smul_pair]
    change (i : ℤ) * d.degree α + (j : ℤ) * d.degree (-β) < -4
    rw [hdα, hdβ]
    omega
  exact weight_zero_of_lt_neg4 d hex hs hΓ hdeg hv

/-- Fixed list of elements of `weightNeg4 d`, for forming the ordered correction product. -/
def neg4List (d : F.Data) : List (weightNeg4 d) :=
  (weightNeg4 d).attach.toList

omit [CharP K 2] [Infinite K] in
theorem neg4List_nodup (d : F.Data) : (neg4List d).Nodup :=
  Finset.nodup_toList _

/-- The quadratic correction factor `∏_{α ∈ R_{-4}} x_α(t²)` in `G.Point K`. -/
def correctionProduct (hex : d.Expansion) (hp : d.PositiveHeights) (p : d.RootGroups)
    (t : K) : G.Point K :=
  ((neg4List d).map fun α =>
    (p.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.u (t ^ 2)).prod

/-- The corrected cascade point `x̃(t) = x(t) · ∏_{α ∈ R_{-4}} x_α(t²)` (`eq:corrected`). -/
def correctedPoint (hex : d.Expansion) (hp : d.PositiveHeights) (p : d.RootGroups)
    (t : K) : G.Point K :=
  p.lowerProduct t * correctionProduct hex hp p t

/-- The corrected basepoint `y_* = x̃(1)` (`eq:corrected`). -/
def yStar (hex : d.Expansion) (hp : d.PositiveHeights) (p : d.RootGroups) : G.Point K :=
  correctedPoint hex hp p 1

/-- The polynomial path `t ↦ x_α(t²)` in `G.Point K[X]`. -/
def sqPath {a : F.P} (q : F.Parameter a) : G.Point K[X] :=
  Point.extend (Polynomial.aeval (X ^ 2 : K[X])) q.path

omit [CharP K 2] [Infinite K] in
private theorem aeval_X_sq_eq_comp (f : K[X]) :
    Polynomial.aeval (X ^ 2 : K[X]) f = f.comp (X ^ 2) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.add_comp, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.algebraMap_eq]

omit [CharP K 2] [Infinite K] in
private theorem comp_X_sq_coeff_one (f : K[X]) :
    (f.comp (X ^ 2)).coeff 1 = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, add_zero]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

omit [CharP K 2] in
theorem sqPath_at {a : F.P} (q : F.Parameter a) (t : K) :
    Point.specializeAt t (sqPath q) = q.u (t ^ 2) := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  rw [Point.specializeAt_eval, sqPath, Point.extend_eval]
  change (Polynomial.aeval (X ^ 2 : K[X]) (q.path.eval b)).eval t = (q.u (t ^ 2)).eval b
  rw [aeval_X_sq_eq_comp, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
    ← Point.specializeAt_eval, q.path_at]

omit [CharP K 2] in
theorem sqPath_zero {a : F.P} (q : F.Parameter a) :
    Point.specializeAt 0 (sqPath q) = 1 := by
  rw [sqPath_at, zero_pow (by decide : 2 ≠ 0), q.zero]

omit [CharP K 2] in
theorem sqPath_pathTerm_one {a : F.P} (q : F.Parameter a) :
    (sqPath q).pathTerm 1 = 0 := by
  ext b
  rw [Point.pathTerm_apply]
  change ((Polynomial.aeval (X ^ 2 : K[X]) (q.path.eval b)).coeff 1) = 0
  rw [aeval_X_sq_eq_comp, comp_X_sq_coeff_one]

/-- Polynomial path of the correction factor `∏_{α ∈ R_{-4}} x_α(t²)`. -/
def correctionPath (hex : d.Expansion) (hp : d.PositiveHeights) (p : d.RootGroups) :
    G.Point K[X] :=
  ((neg4List d).map fun α =>
    sqPath (p.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus).prod

omit [CharP K 2] in
theorem correctionPath_at (hex : d.Expansion) (hp : d.PositiveHeights) (p : d.RootGroups)
    (t : K) :
    Point.specializeAt t (correctionPath hex hp p) = correctionProduct hex hp p t := by
  unfold correctionPath correctionProduct
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro α _
  exact sqPath_at _ t

omit [CharP K 2] in
theorem correctionPath_zero_and_term (hex : d.Expansion) (hp : d.PositiveHeights)
    (p : d.RootGroups) :
    Point.specializeAt 0 (correctionPath hex hp p) = 1 ∧
    (correctionPath hex hp p).pathTerm 1 = 0 := by
  unfold correctionPath
  generalize neg4List d = l
  induction l with
  | nil => exact ⟨map_one _, Point.pathTerm_one⟩
  | cons α l ih =>
    obtain ⟨hz, ht⟩ := ih
    have h0 : Point.specializeAt 0 (sqPath
        (p.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus) = 1 :=
      sqPath_zero _
    simp only [List.map_cons, List.prod_cons]
    refine ⟨by rw [map_mul, h0, hz, mul_one], ?_⟩
    rw [Point.pathTerm_mul h0 hz, sqPath_pathTerm_one, ht, add_zero]

/-- The polynomial path of `x̃(t)` in `G.Point K[X]`. -/
def correctedPath (hex : d.Expansion) (hp : d.PositiveHeights) (p : d.RootGroups) :
    G.Point K[X] :=
  p.path * correctionPath hex hp p

omit [CharP K 2] in
theorem correctedPath_at (hex : d.Expansion) (hp : d.PositiveHeights) (p : d.RootGroups)
    (t : K) :
    Point.specializeAt t (correctedPath hex hp p) = correctedPoint hex hp p t := by
  unfold correctedPath correctedPoint
  rw [map_mul, p.path_at, correctionPath_at]

omit [CharP K 2] in
theorem correctionProduct_zero (hex : d.Expansion) (hp : d.PositiveHeights) (p : d.RootGroups) :
    correctionProduct hex hp p 0 = 1 := by
  rw [← correctionPath_at, (correctionPath_zero_and_term hex hp p).1]

theorem correctionProduct_add (hex : d.Expansion) (hs : d.RootSupport) (hp : d.PositiveHeights)
    (p : d.RootGroups) (x y : K) :
    correctionProduct hex hp p (x + y) =
      correctionProduct hex hp p x * correctionProduct hex hp p y := by
  unfold correctionProduct
  have hsq : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
    rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, mul_comm y x,
      add_assoc, ← add_assoc (x * y), CharTwo.add_self_eq_zero, zero_add]
  simp only [hsq, Parameter.add]
  exact OrderedProduct.mul (neg4List_nodup d) (fun α β _ =>
    weightNeg4_commute_weightNeg4 hex hs hp p α.property β.property (y ^ 2) (x ^ 2))

theorem correctionProduct_inv (hex : d.Expansion) (hs : d.RootSupport) (hp : d.PositiveHeights)
    (p : d.RootGroups) (t : K) :
    (correctionProduct hex hp p t)⁻¹ = correctionProduct hex hp p t := by
  unfold correctionProduct
  exact OrderedProduct.inverse (neg4List_nodup d)
    (fun α β _ => weightNeg4_commute_weightNeg4 hex hs hp p α.property β.property (t ^ 2) (t ^ 2))
    (fun α => Parameter.involution _ _)

omit [CharP K 2] in
theorem lowerProduct_commute_correctionProduct (hex : d.Expansion) (hs : d.RootSupport)
    (hp : d.PositiveHeights) (hw : d.InvolutiveLongest) (p : d.RootGroups) (x y : K) :
    Commute (p.lowerProduct x) (correctionProduct hex hp p y) := by
  unfold RootGroups.lowerProduct correctionProduct
  apply Commute.symm
  apply OrderedProduct.commute
  intro i _
  apply Commute.symm
  apply OrderedProduct.commute
  intro α _
  exact (weightNeg4_commute_cascade hex hs hp hw p α.property i.property (y ^ 2) x).symm

omit [CharP K 2] in
/-- `x̃(0) = 1`. -/
theorem correctedPoint_zero (hex : d.Expansion) (hp : d.PositiveHeights) (p : d.RootGroups) :
    correctedPoint hex hp p 0 = 1 := by
  rw [correctedPoint, p.lower_zero, correctionProduct_zero, mul_one]

/-- Additivity `x̃(x + y) = x̃(x) * x̃(y)` (`prop:fixed-vector`). -/
theorem correctedPoint_add (hex : d.Expansion) (hs : d.RootSupport) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (p : d.RootGroups) (hstrong : p.Strong) (x y : K) :
    correctedPoint hex hp p (x + y) =
      correctedPoint hex hp p x * correctedPoint hex hp p y := by
  unfold correctedPoint
  rw [p.lower_add hstrong x y, correctionProduct_add hex hs hp p x y, mul_assoc,
    ← mul_assoc (p.lowerProduct y),
    (lowerProduct_commute_correctionProduct hex hs hp hw p y x).eq,
    mul_assoc, mul_assoc]

/-- Involution law `x̃(t)⁻¹ = x̃(t)` (`x̃(t)² = 1`). -/
theorem correctedPoint_inv (hex : d.Expansion) (hs : d.RootSupport) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (p : d.RootGroups) (hstrong : p.Strong) (t : K) :
    (correctedPoint hex hp p t)⁻¹ = correctedPoint hex hp p t := by
  unfold correctedPoint
  rw [mul_inv_rev, correctionProduct_inv hex hs hp p t, hstrong.lower_inv t,
    (lowerProduct_commute_correctionProduct hex hs hp hw p t t).symm.eq]

/-- `η`-scaling law `η(z)⁻¹ x̃(t) η(z) = x̃(z² t)` (`eq:scaling` for `x̃`). -/
theorem correctedPoint_dilates (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (p : d.RootGroups) (hstrong : p.Strong)
    (z : Kˣ) (t : K) :
    (F.T.τ (cocharacter d.η z))⁻¹ * correctedPoint hex hp p t * F.T.τ (cocharacter d.η z) =
      correctedPoint hex hp p ((z : K) ^ 2 * t) := by
  unfold correctedPoint
  have h1 : (F.T.τ (cocharacter d.η z))⁻¹ * p.lowerProduct t * F.T.τ (cocharacter d.η z) =
      p.lowerProduct ((z : K) ^ 2 * t) := by
    have hd := hstrong.dilates hex hw z t
    rwa [p.curve_at, p.curve_at] at hd
  have h2 : (F.T.τ (cocharacter d.η z))⁻¹ * correctionProduct hex hp p t *
      F.T.τ (cocharacter d.η z) = correctionProduct hex hp p ((z : K) ^ 2 * t) := by
    unfold correctionProduct
    apply OrderedProduct.conjugate
    intro α _
    have hsc := (p.root (-α.val) (weightNeg4_neg_mem_roots d hex hp α.property)).minus.scales
      (cocharacter d.η z)⁻¹ (t ^ 2)
    have hnn : character (- -α.val) (cocharacter d.η z)⁻¹ =
        character α.val (cocharacter d.η z)⁻¹ := by rw [neg_neg]
    rw [map_inv, inv_inv, hnn, character_inv, character_pair] at hsc
    have hdeg : Lattice.pair α.val d.η = -4 := (Finset.mem_filter.mp α.property).2
    rw [hdeg, show ((-4 : ℤ)) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_inv,
      Units.val_pow_eq_pow_val] at hsc
    rw [hsc]
    congr 1
    ring
  calc
    (F.T.τ (cocharacter d.η z))⁻¹ * (p.lowerProduct t * correctionProduct hex hp p t) *
        F.T.τ (cocharacter d.η z)
      = ((F.T.τ (cocharacter d.η z))⁻¹ * p.lowerProduct t * F.T.τ (cocharacter d.η z)) *
        ((F.T.τ (cocharacter d.η z))⁻¹ * correctionProduct hex hp p t *
          F.T.τ (cocharacter d.η z)) := by group
    _ = p.lowerProduct ((z : K) ^ 2 * t) * correctionProduct hex hp p ((z : K) ^ 2 * t) := by
        rw [h1, h2]

/-- The corrected cascade curve `x̃(t)` packaged as a `G.Arc K`. -/
def correctedArc (hex : d.Expansion) (hs : d.RootSupport) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (p : d.RootGroups) (hstrong : p.Strong) : G.Arc K :=
  (correctedPath hex hp p).toArc
    (by rw [correctedPath_at, correctedPoint_zero])
    (fun t => by rw [correctedPath_at, correctedPoint_inv hex hs hp hw p hstrong])

theorem correctedArc_at (hex : d.Expansion) (hs : d.RootSupport) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (p : d.RootGroups) (hstrong : p.Strong) (t : K) :
    (correctedArc hex hs hp hw p hstrong).specialize t = correctedPoint hex hp p t :=
  correctedPath_at hex hp p t

theorem correctedArc_dilates (hex : d.Expansion) (hs : d.RootSupport) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (p : d.RootGroups) (hstrong : p.Strong) :
    (correctedArc hex hs hp hw p hstrong).Dilates d := by
  intro z t
  rw [correctedArc_at, correctedArc_at]
  exact correctedPoint_dilates hex hp hw p hstrong z t

/-- The corrected curve `x̃(t)` has the exact same velocity `X` as the original cascade curve. -/
theorem correctedArc_tangent (hex : d.Expansion) (hs : d.RootSupport) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (p : d.RootGroups) (hstrong : p.Strong) :
    (correctedArc hex hs hp hw p hstrong).tangent = (p.curve hstrong).tangent := by
  apply Subtype.ext
  have h1 : (correctedPath hex hp p).pathTerm 1 = p.path.pathTerm 1 := by
    have hz1 : Point.specializeAt 0 p.path = 1 := by rw [p.path_at, p.lower_zero]
    have hzc := correctionPath_zero_and_term hex hp p
    rw [correctedPath, Point.pathTerm_mul hz1 hzc.1, hzc.2, add_zero]
  ext b
  rw [Arc.tangent_apply, Arc.tangent_apply]
  have hb := congrArg (fun u : G.Dual => u.lin b) h1
  rw [Point.pathTerm_apply, Point.pathTerm_apply] at hb
  exact hb

end CorrectedCurve

section OneTermCommutator

variable {K A : Type} [Field K] [CharP K 2] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}

open TwoJet

/-- The algebra map `K[X] →ₐ[K] TwoJet.Ring K` sending `X ↦ c * X₁ * X₂`. -/
def prodMap (c : K) : K[X] →ₐ[K] TwoJet.Ring K :=
  Polynomial.aeval (second K (C c * X) * first K X)

omit [CharP K 2] [Infinite K] in
theorem prodMap_test (c x y : K) (f : K[X]) :
    TwoJet.test x y (prodMap c f) = f.eval (c * x * y) := by
  unfold prodMap
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, eval_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, eval_monomial]
    have hxy : TwoJet.test x y (second K (C c * X) * first K X) = c * x * y := by
      rw [map_mul, second_eval, first_eval, eval_mul, eval_C, eval_X, eval_X]
      ring
    rw [hxy]
    rfl

/-- One-term bilinear commutator formula via `TwoJet.constant`:
if `i • a + j • b` (`i, j > 0`, `(i, j) ≠ (1, 1)`) supports no nonzero weight vector, and every
weight-`(a + b)` vector is a scalar multiple of `r.vector`, then there exists `c : K` such that
`p.u x * q.u y * (q.u y * p.u x)⁻¹ = r.u (c * x * y)` for all `x, y : K`. -/
theorem commutator_eq_root {a b : F.P} (p : F.Parameter a) (q : F.Parameter b)
    (r : F.Parameter (a + b))
    (hspan : ∀ v : G.lie, F.T.Weight (a + b) v → ∃ c : K, v = c • r.vector)
    (hhigh : ∀ i j : ℕ, 0 < i → 0 < j → ¬(i = 1 ∧ j = 1) →
      ∀ v : G.lie, F.T.Weight ((i : ℤ) • a + (j : ℤ) • b) v → v = 0) :
    ∃ c : K, ∀ x y : K, p.u x * q.u y * (q.u y * p.u x)⁻¹ = r.u (c * x * y) := by
  have hP1 : ∀ x, sample (p.commutator q) x 0 = 1 := fun x => by
    rw [p.sample_commutator, q.zero, mul_one, one_mul, mul_inv_cancel]
  have hP2 : ∀ y, sample (p.commutator q) 0 y = 1 := fun y => by
    rw [p.sample_commutator, p.zero, one_mul, mul_one, mul_inv_cancel]
  have hPflat2 : Flat (p.commutator q) 2 := by
    intro f u v hpos hlt
    have huv : u + v = 1 := by omega
    rcases (show (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact vanish_axis (c := (1 : G.Point K).eval f)
        (fun x => congrArg (fun g : G.Point K => g.eval f) (hP1 x)) (by decide)
    · exact vanish_axis' (c := (1 : G.Point K).eval f)
        (fun y => congrArg (fun g : G.Point K => g.eval f) (hP2 y)) (by decide)
  let v11 : G.lie := TwoJet.tangent (hP1 0) (i := 1) (j := 1) (by decide) hPflat2
  have hv11_wt : F.T.Weight (a + b) v11 := by
    have hw := TwoJet.tangent_weight (p.commutator_equivariant q) (hP1 0) (i := 1) (j := 1)
      (by decide) hPflat2
    simpa only [Nat.cast_one, one_smul] using hw
  obtain ⟨c, hc⟩ := hspan v11 hv11_wt
  refine ⟨c, ?_⟩
  let R : G.Point (TwoJet.Ring K) := Point.extend (prodMap c) r.path
  have hR_sample : ∀ x y : K, sample R x y = r.u (c * x * y) := fun x y => by
    apply Point.ext
    apply AlgHom.ext
    intro f
    rw [sample, Point.extend_eval, Point.extend_eval, prodMap_test, ← Point.specializeAt_eval,
      r.path_at]
  let Q : G.Point (TwoJet.Ring K) := p.commutator q * R⁻¹
  have hQ_sample : ∀ x y : K, sample Q x y =
      p.u x * q.u y * (q.u y * p.u x)⁻¹ * (r.u (c * x * y))⁻¹ := fun x y => by
    simp only [Q, sample, map_mul, map_inv, p.sample_commutator, hR_sample]
  have hQ1 : ∀ x, sample Q x 0 = 1 := fun x => by
    rw [hQ_sample, q.zero, mul_one, one_mul, mul_inv_cancel, mul_zero, r.zero, inv_one, mul_one]
  have hQ2 : ∀ y, sample Q 0 y = 1 := fun y => by
    rw [hQ_sample, p.zero, one_mul, mul_one, mul_inv_cancel, mul_zero, zero_mul, r.zero,
      inv_one, mul_one]
  have hQ_eq : Equivariant F a b Q := by
    intro t x y
    rw [hQ_sample, hQ_sample]
    have h1 := p.commutator_equivariant q t x y
    rw [p.sample_commutator, p.sample_commutator] at h1
    have h2 : F.T.τ t * (r.u (c * x * y))⁻¹ * (F.T.τ t)⁻¹ =
        (r.u (c * ((character a t : K) * x) * ((character b t : K) * y)))⁻¹ := by
      rw [r.involution, r.involution, r.scales, character_add, Units.val_mul]
      congr 1
      ring
    calc
      F.T.τ t * (p.u x * q.u y * (q.u y * p.u x)⁻¹ * (r.u (c * x * y))⁻¹) * (F.T.τ t)⁻¹
        = (F.T.τ t * (p.u x * q.u y * (q.u y * p.u x)⁻¹) * (F.T.τ t)⁻¹) *
          (F.T.τ t * (r.u (c * x * y))⁻¹ * (F.T.τ t)⁻¹) := by group
      _ = _ := by rw [h1, h2]
  have hR_inv : R⁻¹ = R := by
    apply Point.ext
    apply AlgHom.ext
    intro f
    have hfun : ∀ x y : K, TwoJet.test x y (R⁻¹.eval f) = TwoJet.test x y (R.eval f) := fun x y => by
      change (sample R⁻¹ x y).eval f = (sample R x y).eval f
      rw [sample, map_inv]
      change (sample R x y)⁻¹.eval f = (sample R x y).eval f
      rw [hR_sample, r.involution]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    have hsc := TwoJet.test_scaling (a := (1 : K)) (b := (1 : K))
      (fun x y => by simpa only [one_mul] using hfun x y) i j
    simpa only [one_pow, one_mul] using hsc
  have hQ_flat3 : Flat Q 3 := by
    intro f u v hpos hlt
    by_cases huv : u + v < 2
    · have huv1 : u + v = 1 := by omega
      rcases (show (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact vanish_axis (c := (1 : G.Point K).eval f)
          (fun x => congrArg (fun g : G.Point K => g.eval f) (hQ1 x)) (by decide)
      · exact vanish_axis' (c := (1 : G.Point K).eval f)
          (fun y => congrArg (fun g : G.Point K => g.eval f) (hQ2 y)) (by decide)
    · have huv2 : u + v = 2 := by omega
      by_cases hu : u = 0
      · subst hu
        exact vanish_axis' (c := (1 : G.Point K).eval f)
          (fun y => congrArg (fun g : G.Point K => g.eval f) (hQ2 y)) (by omega)
      by_cases hv : v = 0
      · subst hv
        exact vanish_axis (c := (1 : G.Point K).eval f)
          (fun x => congrArg (fun g : G.Point K => g.eval f) (hQ1 x)) (by omega)
      have hu1 : u = 1 := by omega
      have hv1 : v = 1 := by omega
      subst hu1; subst hv1
      -- Compute `(Q.eval f).coeff 1 |>.coeff 1` using `Point.mul_eval` and `hR_inv`
      have hR_flat2 : Flat R 2 := by
        intro g i j hip hij
        have hij1 : i + j = 1 := by omega
        rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact vanish_axis (c := (1 : G.Point K).eval g)
            (fun x => by
              change (sample R x 0).eval g = _
              rw [hR_sample, mul_zero, r.zero]) (by decide)
        · exact vanish_axis' (c := (1 : G.Point K).eval g)
            (fun y => by
              change (sample R 0 y).eval g = _
              rw [hR_sample, mul_zero, zero_mul, r.zero]) (by decide)
      have hR_11 : ∀ g : A, ((R.eval g).coeff 1).coeff 1 = c * r.vector.val.lin g := by
        intro g
        rw [r.vector_apply]
        change ((prodMap c (r.path.eval g)).coeff 1).coeff 1 = c * (r.path.eval g).coeff 1
        set h := r.path.eval g
        have hmap : ∀ y : K, (prodMap c h).map (evalRingHom y) = h.comp (C (c * y) * X) := by
          intro y
          apply Polynomial.funext
          intro x
          rw [← TwoJet.test_map, prodMap_test, eval_comp, eval_mul, eval_C, eval_X]
          congr 1; ring
        have hcoeff1 : (prodMap c h).coeff 1 = C (c * h.coeff 1) * X := by
          apply Polynomial.funext
          intro y
          have hc1 := congrArg (fun p : K[X] => p.coeff 1) (hmap y)
          rw [coeff_map, coe_evalRingHom, Arc.coeff_one_comp_mul] at hc1
          rw [hc1, eval_mul, eval_C, eval_X]
          ring
        rw [hcoeff1, coeff_C_mul, coeff_X_one, mul_one]
      -- Compute `((Q.eval f).coeff 1).coeff 1 = ((P.eval f).coeff 1).coeff 1 + ((R.eval f).coeff 1).coeff 1`
      have hmul11 : ∀ p q : TwoJet.Ring K,
          (p.coeff 1).coeff 0 = 0 → (p.coeff 0).coeff 1 = 0 →
          (q.coeff 1).coeff 0 = 0 → (q.coeff 0).coeff 1 = 0 →
          ((p * q).coeff 1).coeff 1 =
            (p.coeff 0).coeff 0 * (q.coeff 1).coeff 1 +
            (p.coeff 1).coeff 1 * (q.coeff 0).coeff 0 := by
        intro p q hp10 hp01 hq10 hq01
        have h1 : (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
          simp
        have h2 : ∀ u v : K[X], (u * v).coeff 1 = u.coeff 0 * v.coeff 1 + u.coeff 1 * v.coeff 0 := by
          intro u v
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
          simp
        rw [h1, coeff_add, h2, h2, hp10, hp01, hq10, hq01]
        ring
      have hQ11 : ((Q.eval f).coeff 1).coeff 1 =
          (((p.commutator q).eval f).coeff 1).coeff 1 + ((R.eval f).coeff 1).coeff 1 := by
        have hQ_eq' : Q = p.commutator q * R := by dsimp only [Q]; rw [hR_inv]
        rw [hQ_eq']
        have hcomp : ∀ t : A ⊗[K] A,
            ((Algebra.TensorProduct.productMap (p.commutator q).eval R.eval t).coeff 1).coeff 1 =
              (((p.commutator q).eval (Bar.FiniteGroup.slice G.ε.toLinearMap t)).coeff 1).coeff 1 +
              ((R.eval (Bar.FiniteGroup.slice G.ε.toLinearMap
                (TensorProduct.comm K A A t))).coeff 1).coeff 1 := by
          intro t
          induction t using TensorProduct.inductionOn with
          | add s₁ s₂ hs₁ hs₂ =>
            simp only [map_add, coeff_add, hs₁, hs₂]
            ring
          | tmul x y =>
            rw [Algebra.TensorProduct.productMap_apply_tmul,
              TensorProduct.comm_tmul, Bar.FiniteGroup.slice_simple, Bar.FiniteGroup.slice_simple]
            have hP00 := TwoJet.center (hP1 0) x
            have hR00 := TwoJet.center (show sample R 0 0 = 1 by rw [hR_sample, mul_zero, r.zero]) y
            have hcs : ∀ (k : K) (u : TwoJet.Ring K),
                ((k • u).coeff 1).coeff 1 = k * (u.coeff 1).coeff 1 := fun k u => by
              rw [Algebra.smul_def]
              change ((C (C k) * u).coeff 1).coeff 1 = k * (u.coeff 1).coeff 1
              rw [coeff_C_mul, coeff_C_mul]
            rw [hmul11 _ _ (hPflat2 x 1 0 (by decide) (by decide))
              (hPflat2 x 0 1 (by decide) (by decide))
              (hR_flat2 y 1 0 (by decide) (by decide))
              (hR_flat2 y 0 1 (by decide) (by decide)),
              hP00, hR00, map_smul, map_smul, hcs, hcs]
            simp only [AlgHom.toLinearMap_apply]
            ring
        have h1 := hcomp (G.Δ f)
        have hright : Bar.FiniteGroup.slice G.ε.toLinearMap (G.Δ f) = f := by
          have hslice : ∀ t : A ⊗[K] A,
              Bar.FiniteGroup.slice G.ε.toLinearMap t =
                Algebra.TensorProduct.productMap (AlgHom.id K A) ((Algebra.ofId K A).comp G.ε) t := by
            intro t
            induction t using TensorProduct.inductionOn with
            | add a b ha hb => rw [map_add, map_add, ha, hb]
            | tmul a b =>
              rw [Bar.FiniteGroup.slice_simple, Algebra.TensorProduct.productMap_apply_tmul,
                AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.smul_def,
                AlgHom.toLinearMap_apply, mul_comm]
          rw [hslice]
          exact G.counit_right f
        have hleft : Bar.FiniteGroup.slice G.ε.toLinearMap (TensorProduct.comm K A A (G.Δ f)) = f := by
          have hslice : ∀ t : A ⊗[K] A,
              Bar.FiniteGroup.slice G.ε.toLinearMap (TensorProduct.comm K A A t) =
                Algebra.TensorProduct.productMap ((Algebra.ofId K A).comp G.ε) (AlgHom.id K A) t := by
            intro t
            induction t using TensorProduct.inductionOn with
            | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
            | tmul a b =>
              rw [TensorProduct.comm_tmul, Bar.FiniteGroup.slice_simple,
                Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
                Algebra.ofId_apply, Algebra.smul_def, AlgHom.toLinearMap_apply]
          rw [hslice]
          exact G.counit_left f
        rw [Point.mul_eval, h1, hright, hleft]
      rw [hQ11, hR_11 f]
      have hv11_eval : (((p.commutator q).eval f).coeff 1).coeff 1 = c * r.vector.val.lin f := by
        change v11.val.lin f = c * r.vector.val.lin f
        rw [hc]
        rfl
      rw [hv11_eval]
      exact CharTwo.add_self_eq_zero _
  -- Now prove `Flat Q k` for all `k` by induction starting from `Flat Q 3`!
  have hQ_flat_all : ∀ k : ℕ, Flat Q k := by
    intro k
    induction k with
    | zero => exact fun _ _ _ _ he => (Nat.not_lt_zero _ he).elim
    | succ n ih =>
      by_cases hn3 : n + 1 ≤ 3
      · intro f u v hpos hlt
        exact hQ_flat3 f u v hpos (hlt.trans_le hn3)
      · intro f u v hpos hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hl | hl
        · exact ih f u v hpos hl
        by_cases hu : u = 0
        · subst hu
          exact vanish_axis' (c := (1 : G.Point K).eval f)
            (fun y => congrArg (fun g : G.Point K => g.eval f) (hQ2 y)) (by omega)
        by_cases hv : v = 0
        · subst hv
          exact vanish_axis (c := (1 : G.Point K).eval f)
            (fun x => congrArg (fun g : G.Point K => g.eval f) (hQ1 x)) (by omega)
        have hnot11 : ¬(u = 1 ∧ v = 1) := by omega
        have hf : Flat Q (u + v) := hl.symm ▸ ih
        have e := hhigh u v (by omega) (by omega) hnot11 _
          (TwoJet.tangent_weight hQ_eq (hQ1 0) hpos hf)
        exact congrArg (fun w : G.lie => w.val.lin f) e
  have hQ_one : Q = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro f
    rw [Point.one_eval]
    change Q.eval f = C (C (G.ε f))
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [coeff_C]
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl, coeff_C]
      by_cases hj : j = 0
      · subst hj
        rw [ite_eq_left rfl, TwoJet.center (hQ1 0)]
      · rw [ite_eq_right hj]
        exact hQ_flat_all _ f 0 j (by omega) (Nat.lt_succ_self _)
    · rw [ite_eq_right hi, coeff_zero]
      exact hQ_flat_all _ f i j (by omega) (Nat.lt_succ_self _)
  intro x y
  have h := hQ_sample x y
  rw [hQ_one, sample, map_one] at h
  exact mul_inv_eq_one.mp h.symm

end OneTermCommutator
end
end CharTwo.Extension.RootWeights

#print axioms CharTwo.Extension.RootWeights.negatedRoots_norm_sum
#print axioms CharTwo.Extension.RootWeights.negatedRoots_degree_bounds
#print axioms CharTwo.Extension.RootWeights.negatedRoots_degree_even
#print axioms CharTwo.Extension.RootWeights.weightNeg4_neg_mem_roots
#print axioms CharTwo.Extension.RootWeights.correctedPoint_add
#print axioms CharTwo.Extension.RootWeights.correctedPoint_inv
#print axioms CharTwo.Extension.RootWeights.correctedArc_dilates
#print axioms CharTwo.Extension.RootWeights.correctedArc_tangent
#print axioms CharTwo.Extension.RootWeights.commutator_eq_root
