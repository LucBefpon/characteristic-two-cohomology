import CharTwo.Restricted
import CharTwo.PolynomialComparison
import CharTwo.BarGroupResolution
import CharTwo.SymbolTorusRank
import CharTwo.LocalRootSpaceRank
import CharTwo.LocalShortSquare
import CharTwo.HighestCoefficients
import Extension.FaceData
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Parabolic restricted Lie subalgebras, polynomial cochains, toral homotopy, and weight-zero reduction

This module builds the Lie-algebraic and cochain-level machinery for Proposition 11.8
(`prop:parabolic`, `inputs/cohomology.tex` L3475–3532):

1. **Parabolic and Levi root sets & central Levi cocharacter (`Section 1`):**
   - `parabolicRoots d J := d.roots ∪ (subsystem d J).image Neg.neg` (`S_J = Φ^+ ∪ (-Φ_J^+)`)
   - `leviRoots d J := subsystem d J ∪ (subsystem d J).image Neg.neg` (`Φ(L_J)`)
   - `leviCochar d J := ∑ r ∈ d.roots \ subsystem d J, d.coroot r` (an integral cocharacter
     `ν_J ∈ F.Y` pairing to `0` on `J`, strictly positive (`≥ 2`) on `Δ \ J`, characterizing
     `S_J = {a ∈ Φ | ⟨a, ν_J⟩ ≥ 0}` and `Φ(L_J) = {a ∈ Φ | ⟨a, ν_J⟩ = 0}`).
   - Proves `parabolicRoots d J` and `leviRoots d J` are root-addition closed (`IsClosedRootSet`).

2. **Restricted Lie subalgebras and polynomial cochain models `Q(S)` (`Section 2`):**
   - For any closed root subset `S ⊆ d.signedRoots`, constructs the restricted Lie subalgebra
     `subLie p S = t ⊕ ⨁_{a ∈ S} g_{-a} ≤ G.lie` with explicit basis `H_i` (`i : Fin F.rank`)
     and `E_{-a}` (`a ∈ S`), and its `Restricted` polynomial model `(subQ S, subD)`.
   - Derives the exact differential formulas `subD_hVar` and `subD_cVar` on coordinates `h_i`
     and `c_a` (`a ∈ S`) using unordered pairs `Sym2 ↥S`.

3. **Functorial restriction and group-level `FirstExt` bridge (`Section 3`):**
   - Surjective chain restriction `resQ : subQ S₂ →ₐ[K] subQ S₁` and induced graded cohomology
     map `resH : (subD S₂).H →ₐ[K] (subD S₁).H`.
   - PBW-free change-of-basis theorem `restricted_substitute_d` yielding an exact commuting square
     identifying `ι.pullExt : G.FirstExtq q → P.FirstExtq q` with `resH` on degree-`q` cohomology
     for any finite-type subgroup scheme `ι : P.Hom G` with injective `ι.tangent` onto `subLie p S`.

4. **Weight grading and toral homotopy (`Section 4`):**
   - Weight decomposition `weightPart S μ`, `weightProjQ S μ`, and `Hqw S q μ`.
   - Explicit derivation homotopy `∂_{h_i}` proving `d_Q (∂_i f) + ∂_i (d_Q f) = ⟨μ, B_i⟩ • f`
     on `weightPart S μ`, hence **`Hqw S q μ = 0` for all `q ≥ 0` and all `μ ∉ 2P`**.

5. **Weight-zero reduction and low-degree weight-zero results (`Section 5`):**
   - Using `leviCochar d J`, proves `resQ` restricts to a cochain isomorphism
     `weightPart (parabolicRoots d J) 0 ≃ weightPart (leviRoots d J) 0` in all degrees `q ≥ 0`,
     yielding `Hqw (parabolicRoots d J) q 0 ≃ₗ[K] Hqw (leviRoots d J) q 0`.
   - Unconditionally proves `q = 0` surjectivity, `Hqw S 1 0 = 0`, `Hqw B^- 2 0 = 0`,
     and exact equivalence between parabolic and Levi surjectivity at weight `0`.
-/

namespace CharTwo.Extension2C.ParabolicSubalgebra
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData
open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ### Section 1: Parabolic/Levi Root Sets and Central Levi Cocharacter -/

section RootSets

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

/-- A subset `S ⊆ Φ` closed under root addition within `Φ`. -/
structure IsClosedRootSet (S : Finset F.P) : Prop where
  subset : S ⊆ d.signedRoots
  add_mem : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ d.signedRoots → a + b ∈ S

/-- The parabolic root set `S_J = {a ∈ Φ : E_{-a} ∈ Lie P_J^-} = Φ^+ ∪ (-Φ_J^+)`. -/
def parabolicRoots (J : Finset F.P) : Finset F.P :=
  d.roots ∪ (subsystem d J).image Neg.neg

/-- The Levi root set `Φ(L_J) = Φ_J^+ ∪ (-Φ_J^+)`. -/
def leviRoots (J : Finset F.P) : Finset F.P :=
  subsystem d J ∪ (subsystem d J).image Neg.neg

/-- Integral central cocharacter `ν_J = ∑_{r ∈ Φ^+ \ Φ_J^+} r^∨ ∈ F.Y` of the Levi `L_J`. -/
def leviCochar (J : Finset F.P) : F.Y :=
  ∑ r ∈ d.roots \ subsystem d J, d.coroot r

theorem mem_parabolicRoots {J : Finset F.P} {a : F.P} :
    a ∈ parabolicRoots d J ↔ a ∈ d.roots ∨ -a ∈ subsystem d J := by
  simp only [parabolicRoots, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨b, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by rwa [neg_neg])
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨-a, h, neg_neg a⟩

theorem mem_leviRoots {J : Finset F.P} {a : F.P} :
    a ∈ leviRoots d J ↔ a ∈ subsystem d J ∨ -a ∈ subsystem d J := by
  simp only [leviRoots, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨b, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by rwa [neg_neg])
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨-a, h, neg_neg a⟩

theorem roots_subset_parabolicRoots (J : Finset F.P) : d.roots ⊆ parabolicRoots d J :=
  fun _ ha => (mem_parabolicRoots d).mpr (Or.inl ha)

theorem leviRoots_subset_parabolicRoots (J : Finset F.P) : leviRoots d J ⊆ parabolicRoots d J := by
  intro a ha
  rcases (mem_leviRoots d).mp ha with hpos | hneg
  · exact (mem_parabolicRoots d).mpr (Or.inl (subsystem_subset d J hpos))
  · exact (mem_parabolicRoots d).mpr (Or.inr hneg)

theorem parabolicRoots_subset_signedRoots (J : Finset F.P) :
    parabolicRoots d J ⊆ d.signedRoots := by
  intro a ha
  rw [d.mem_signedRoots]
  rcases (mem_parabolicRoots d).mp ha with hpos | hneg
  · exact Or.inl hpos
  · exact Or.inr (subsystem_subset d J hneg)

theorem leviRoots_subset_signedRoots (J : Finset F.P) :
    leviRoots d J ⊆ d.signedRoots :=
  (leviRoots_subset_parabolicRoots d J).trans (parabolicRoots_subset_signedRoots d J)

theorem signedRoots_isClosedRootSet : IsClosedRootSet d d.signedRoots :=
  ⟨Finset.Subset.refl _, fun _ _ _ _ hab => hab⟩

theorem subsystem_empty : subsystem d ∅ = ∅ := by
  ext a
  simp only [mem_subsystem, Finset.coe_empty, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot,
    Finset.notMem_empty, iff_false, not_and]
  intro ha h0
  exact ((d.positive a).mp ha).1 h0

theorem parabolicRoots_empty : parabolicRoots d ∅ = d.roots := by
  ext a
  simp [mem_parabolicRoots, subsystem_empty]

theorem leviRoots_empty : leviRoots d ∅ = ∅ := by
  ext a
  simp [mem_leviRoots, subsystem_empty]

theorem subsystem_simpleRoots (hp : d.PositiveHeights) :
    subsystem d (simpleRoots d.roots) = d.roots := by
  ext a
  rw [mem_subsystem, ← hp.simple_closure (Finset.Subset.refl _)]
  exact ⟨fun h => h.1, fun h => ⟨h, AddSubmonoid.subset_closure h⟩⟩

theorem parabolicRoots_simpleRoots (hp : d.PositiveHeights) :
    parabolicRoots d (simpleRoots d.roots) = d.signedRoots := by
  ext a
  rw [mem_parabolicRoots, d.mem_signedRoots, subsystem_simpleRoots d hp]

theorem leviRoots_simpleRoots (hp : d.PositiveHeights) :
    leviRoots d (simpleRoots d.roots) = d.signedRoots := by
  ext a
  rw [mem_leviRoots, d.mem_signedRoots, subsystem_simpleRoots d hp]

variable {d}

private theorem simple_reflect_sdiff [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    {α : F.P} (hα : α ∈ J) {r : F.P} (hr : r ∈ d.roots \ subsystem d J) :
    d.rootReflection α r ∈ d.roots \ subsystem d J := by
  have hαΔ : α ∈ simpleRoots d.roots := hJ hα
  have hαr : α ∈ d.roots := (mem_simpleRoots.mp hαΔ).1
  have hαsub : α ∈ subsystem d J := mem_subsystem.mpr ⟨hαr, AddSubmonoid.subset_closure hα⟩
  obtain ⟨hrr, hrnot⟩ := Finset.mem_sdiff.mp hr
  have hne : α ≠ r := fun he => hrnot (he ▸ hαsub)
  have hpos : d.rootReflection α r ∈ d.roots := hs.simple_reflects hd hαΔ hrr hne
  refine Finset.mem_sdiff.mpr ⟨hpos, fun hmem => hrnot ?_⟩
  have hspan_ref : d.rootReflection α r ∈ spanRoots J := by
    obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_closure (mem_subsystem.mp hmem).2
    rw [← hc]
    exact Submodule.sum_mem _ fun γ hγ =>
      Submodule.smul_mem _ (c γ : ℤ) (Submodule.subset_span (Finset.mem_coe.mpr hγ))
  have hspan_r : r ∈ spanRoots J := by
    have heq : r = d.rootReflection α (d.rootReflection α r) := by
      rw [← mul_apply_eq_comp, d.reflection_involution α hαr, one_apply_eq_self]
    rw [heq, d.reflection_apply]
    exact Submodule.sub_mem _ hspan_ref
      (Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hα)))
  exact mem_subsystem_of_mem_span hs hJ hrr hspan_r

/-- For every `α ∈ J`, `⟨α, ν_J⟩ = 0`. -/
theorem pair_leviCochar_mem_J [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {α : F.P} (hα : α ∈ J) :
    Lattice.pair α (leviCochar d J) = 0 := by
  have hαΔ : α ∈ simpleRoots d.roots := hJ hα
  have hαr : α ∈ d.roots := (mem_simpleRoots.mp hαΔ).1
  unfold leviCochar
  rw [pair_sum]
  have heq : ∑ r ∈ d.roots \ subsystem d J, Lattice.pair α (d.coroot r) =
      ∑ r ∈ d.roots \ subsystem d J, -Lattice.pair α (d.coroot r) := by
    apply Finset.sum_bij (fun r _ => d.rootReflection α r)
    · intro r hr; exact simple_reflect_sdiff hs hd hJ hα hr
    · intro r₁ _ r₂ _ h12
      have := congrArg (d.rootReflection α) h12
      rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, d.reflection_involution α hαr,
        one_apply_eq_self, one_apply_eq_self] at this
    · intro r hr
      refine ⟨d.rootReflection α r, simple_reflect_sdiff hs hd hJ hα hr, ?_⟩
      rw [← mul_apply_eq_comp, d.reflection_involution α hαr, one_apply_eq_self]
    · intro r hr
      have hrr : r ∈ d.roots := (Finset.mem_sdiff.mp hr).1
      have hpos : d.rootReflection α r ∈ d.roots :=
        (Finset.mem_sdiff.mp (simple_reflect_sdiff hs hd hJ hα hr)).1
      have hf := (d.reflectionSymmetry α hαr).pair hrr hpos rfl α
      change Lattice.pair (d.rootReflection α α) (d.coroot (d.rootReflection α r)) =
        Lattice.pair α (d.coroot r) at hf
      rw [d.reflection_neg α hαr, neg_pair] at hf
      omega
  rw [Finset.sum_neg_distrib] at heq
  omega

/-- For every simple root `β ∈ Δ \ J`, `⟨β, ν_J⟩ ≥ 2 > 0`. -/
theorem pair_leviCochar_not_mem_J [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    {β : F.P} (hβ : β ∈ simpleRoots d.roots \ J) :
    2 ≤ Lattice.pair β (leviCochar d J) := by
  obtain ⟨hβΔ, hβnotJ⟩ := Finset.mem_sdiff.mp hβ
  have htotal : Lattice.pair β (∑ r ∈ d.roots, d.coroot r) = 2 := by
    rw [pair_sum, ← d.height_sum]
    exact hs.height_simple hd hβΔ
  have hsplit : ∑ r ∈ d.roots, d.coroot r =
      (∑ r ∈ d.roots \ subsystem d J, d.coroot r) + ∑ r ∈ subsystem d J, d.coroot r := by
    exact (Finset.sum_sdiff (f := fun r => d.coroot r) (subsystem_subset d J)).symm
  have hsub_le : Lattice.pair β (∑ r ∈ subsystem d J, d.coroot r) ≤ 0 := by
    rw [pair_sum]
    refine Finset.sum_nonpos fun r hr => ?_
    have hrr : r ∈ d.roots := subsystem_subset d J hr
    obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_closure (mem_subsystem.mp hr).2
    have hmet : d.metric r β ≤ 0 := by
      rw [← hc]
      have hlin : ∀ (s : Finset F.P),
          d.metric (∑ γ ∈ s, (c γ : ℤ) • γ) β = ∑ γ ∈ s, (c γ : ℤ) * d.metric γ β := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [metric]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, d.index_metric_add,
            d.metric_smul, ih]
      have hconv : ∑ γ ∈ J, c γ • γ = ∑ γ ∈ J, (c γ : ℤ) • γ :=
        Finset.sum_congr rfl fun γ _ => (natCast_zsmul γ (c γ)).symm
      rw [hconv, hlin]
      refine Finset.sum_nonpos fun γ hγ => ?_
      have hγΔ : γ ∈ simpleRoots d.roots := hJ hγ
      have hne : γ ≠ β := fun he => hβnotJ (he ▸ hγ)
      have hobt : Lattice.pair β (d.coroot γ) ≤ 0 := hs.subsystem.simple_obtuse hγΔ hβΔ hne
      have hγr : γ ∈ d.roots := (mem_simpleRoots.mp hγΔ).1
      have hpos : 0 < d.metric γ γ := d.metric_pos ((d.positive γ).mp hγr).1
      have hmp := d.metric_pair hγr β
      have hmγβ : d.metric γ β ≤ 0 := by
        have hmul : Lattice.pair β (d.coroot γ) * d.metric γ γ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hobt hpos.le
        rw [hmp] at hmul
        rw [d.metric_symm]
        omega
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hmγβ
    have hpos_r : 0 < d.metric r r := d.metric_pos ((d.positive r).mp hrr).1
    have hmp := d.metric_pair hrr β
    rw [d.metric_symm] at hmet
    have hmul : Lattice.pair β (d.coroot r) * d.metric r r ≤ 0 := by omega
    by_contra hgt
    push Not at hgt
    have := mul_pos hgt hpos_r
    omega
  rw [hsplit, pair_add] at htotal
  change 2 ≤ Lattice.pair β (∑ r ∈ d.roots \ subsystem d J, d.coroot r)
  omega

/-- Every root in `subsystem d J` pairs to `0` with `leviCochar d J`. -/
theorem pair_leviCochar_eq_zero_of_subsystem [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {r : F.P} (hr : r ∈ subsystem d J) :
    Lattice.pair r (leviCochar d J) = 0 := by
  have hcl := (mem_subsystem.mp hr).2
  clear hr
  induction hcl using AddSubmonoid.closure_induction with
  | mem α hα => exact pair_leviCochar_mem_J hs hd hJ hα
  | zero => exact zero_pair _
  | add x y _ _ hx hy => rw [add_pair, hx, hy, add_zero]

/-- Every positive root outside `subsystem d J` pairs strictly positively with `leviCochar d J`. -/
theorem pair_leviCochar_pos_of_sdiff [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {r : F.P} (hr : r ∈ d.roots \ subsystem d J) :
    0 < Lattice.pair r (leviCochar d J) := by
  have hrr : r ∈ d.roots := (Finset.mem_sdiff.mp hr).1
  have hcl : r ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
    rw [← hs.positive.simple_closure (Finset.Subset.refl _)]
    exact AddSubmonoid.subset_closure hrr
  obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_closure hcl
  obtain ⟨β, hβ, hβpos⟩ := exists_pos_coeff_outside hJ hc hr
  have hβΔ : β ∈ simpleRoots d.roots := (Finset.mem_sdiff.mp hβ).1
  have hpair_sum : Lattice.pair r (leviCochar d J) =
      ∑ γ ∈ simpleRoots d.roots, (c γ : ℤ) * Lattice.pair γ (leviCochar d J) := by
    rw [← hc]
    have hconv : ∑ γ ∈ simpleRoots d.roots, c γ • γ =
        ∑ γ ∈ simpleRoots d.roots, (c γ : ℤ) • γ :=
      Finset.sum_congr rfl fun γ _ => (natCast_zsmul γ (c γ)).symm
    rw [hconv, sum_pair]
    refine Finset.sum_congr rfl fun γ _ => smul_pair _ _ _
  rw [hpair_sum]
  have hnonneg : ∀ γ ∈ simpleRoots d.roots,
      0 ≤ (c γ : ℤ) * Lattice.pair γ (leviCochar d J) := fun γ hγ => by
    by_cases hγJ : γ ∈ J
    · rw [pair_leviCochar_mem_J hs hd hJ hγJ, mul_zero]
    · have h2 := pair_leviCochar_not_mem_J hs hd hJ (Finset.mem_sdiff.mpr ⟨hγ, hγJ⟩)
      exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  have hβterm : 0 < (c β : ℤ) * Lattice.pair β (leviCochar d J) := by
    have h2 := pair_leviCochar_not_mem_J hs hd hJ hβ
    have hcpos : (0 : ℤ) < (c β : ℤ) := Int.natCast_pos.mpr hβpos
    exact mul_pos hcpos (by omega)
  have hge : (c β : ℤ) * Lattice.pair β (leviCochar d J) ≤
      ∑ γ ∈ simpleRoots d.roots, (c γ : ℤ) * Lattice.pair γ (leviCochar d J) :=
    Finset.single_le_sum hnonneg hβΔ
  omega

/-- Characterization of `parabolicRoots d J` inside `Φ`: `a ∈ S_J ↔ ⟨a, ν_J⟩ ≥ 0`. -/
theorem mem_parabolicRoots_iff_pair_nonneg [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {a : F.P} (ha : a ∈ d.signedRoots) :
    a ∈ parabolicRoots d J ↔ 0 ≤ Lattice.pair a (leviCochar d J) := by
  constructor
  · intro hmem
    rcases (mem_parabolicRoots d).mp hmem with hpos | hneg
    · by_cases hsub : a ∈ subsystem d J
      · rw [pair_leviCochar_eq_zero_of_subsystem hs hd hJ hsub]
      · exact (pair_leviCochar_pos_of_sdiff hs hd hJ (Finset.mem_sdiff.mpr ⟨hpos, hsub⟩)).le
    · have h0 := pair_leviCochar_eq_zero_of_subsystem hs hd hJ hneg
      rw [neg_pair] at h0
      omega
  · intro hnn
    rcases (d.mem_signedRoots a).mp ha with hpos | hneg
    · exact (mem_parabolicRoots d).mpr (Or.inl hpos)
    · by_cases hsub : -a ∈ subsystem d J
      · exact (mem_parabolicRoots d).mpr (Or.inr hsub)
      · have hpos := pair_leviCochar_pos_of_sdiff hs hd hJ (Finset.mem_sdiff.mpr ⟨hneg, hsub⟩)
        rw [neg_pair] at hpos
        omega

/-- Characterization of `leviRoots d J` inside `Φ`: `a ∈ Φ(L_J) ↔ ⟨a, ν_J⟩ = 0`. -/
theorem mem_leviRoots_iff_pair_eq_zero [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {a : F.P} (ha : a ∈ d.signedRoots) :
    a ∈ leviRoots d J ↔ Lattice.pair a (leviCochar d J) = 0 := by
  constructor
  · intro hmem
    rcases (mem_leviRoots d).mp hmem with hpos | hneg
    · exact pair_leviCochar_eq_zero_of_subsystem hs hd hJ hpos
    · have h0 := pair_leviCochar_eq_zero_of_subsystem hs hd hJ hneg
      rw [neg_pair] at h0
      omega
  · intro h0
    rcases (d.mem_signedRoots a).mp ha with hpos | hneg
    · by_cases hsub : a ∈ subsystem d J
      · exact (mem_leviRoots d).mpr (Or.inl hsub)
      · have hp := pair_leviCochar_pos_of_sdiff hs hd hJ (Finset.mem_sdiff.mpr ⟨hpos, hsub⟩)
        omega
    · by_cases hsub : -a ∈ subsystem d J
      · exact (mem_leviRoots d).mpr (Or.inr hsub)
      · have hp := pair_leviCochar_pos_of_sdiff hs hd hJ (Finset.mem_sdiff.mpr ⟨hneg, hsub⟩)
        rw [neg_pair] at hp
        omega

/-- `parabolicRoots d J` is closed under root addition in `Φ`. -/
theorem parabolicRoots_isClosedRootSet [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) :
    IsClosedRootSet d (parabolicRoots d J) := by
  refine ⟨parabolicRoots_subset_signedRoots d J, fun a ha b hb hab => ?_⟩
  rw [mem_parabolicRoots_iff_pair_nonneg hs hd hJ hab, add_pair]
  have ha' := (mem_parabolicRoots_iff_pair_nonneg hs hd hJ
    (parabolicRoots_subset_signedRoots d J ha)).mp ha
  have hb' := (mem_parabolicRoots_iff_pair_nonneg hs hd hJ
    (parabolicRoots_subset_signedRoots d J hb)).mp hb
  omega

/-- `leviRoots d J` is closed under root addition in `Φ`. -/
theorem leviRoots_isClosedRootSet [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) :
    IsClosedRootSet d (leviRoots d J) := by
  refine ⟨leviRoots_subset_signedRoots d J, fun a ha b hb hab => ?_⟩
  rw [mem_leviRoots_iff_pair_eq_zero hs hd hJ hab, add_pair]
  have ha' := (mem_leviRoots_iff_pair_eq_zero hs hd hJ
    (leviRoots_subset_signedRoots d J ha)).mp ha
  have hb' := (mem_leviRoots_iff_pair_eq_zero hs hd hJ
    (leviRoots_subset_signedRoots d J hb)).mp hb
  omega

end RootSets

/-! ### Section 2: Restricted Lie Subalgebras `subLie` and Polynomial Models `Q(S)` -/

section SubalgebraModel

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Standard `ℤ`-basis of the cocharacter lattice `F.Y = Lattice F.rank`. -/
def toralBasisZ (F : G.Flag) : Module.Basis (Fin F.rank) ℤ (Lattice F.rank) :=
  Pi.basisFun ℤ (Fin F.rank)

theorem toralBasisZ_pair (F : G.Flag) (a : F.P) (i : Fin F.rank) :
    Lattice.pair a (toralBasisZ F i) = a i := by
  simp only [toralBasisZ, Lattice.pair, Pi.basisFun_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Index type `Fin F.rank ⊕ ↥S` for the polynomial algebra `Q(S)`. -/
abbrev SubIndex (F : G.Flag) (S : Finset F.P) : Type := Fin F.rank ⊕ ↥S

/-- The polynomial cochain algebra `Q(S) = K[h_i, c_a : i ∈ Fin r, a ∈ S]`. -/
abbrev subQ (F : G.Flag) (S : Finset F.P) : Type := MvPolynomial (SubIndex F S) K

/-- Toral coordinate `h_i ∈ Q(S)`. -/
abbrev hVar (F : G.Flag) (S : Finset F.P) (i : Fin F.rank) : subQ (K := K) F S :=
  MvPolynomial.X (Sum.inl i)

/-- Root coordinate `c_a ∈ Q(S)` (`a ∈ S`). -/
abbrev cVar (F : G.Flag) (S : Finset F.P) (a : F.P) (ha : a ∈ S) : subQ (K := K) F S :=
  MvPolynomial.X (Sum.inr ⟨a, ha⟩)

open Classical in
/-- Unordered distinct pairs `{a, b} ⊆ S` (`a ≠ b`) with `a + b = μ`. -/
def mixedPairs (S : Finset F.P) (μ : F.P) : Finset (Sym2 ↥S) :=
  (Finset.univ : Finset (Sym2 ↥S)).filter fun e =>
    ¬e.IsDiag ∧ e.lift ⟨fun a b => a.val + b.val = μ, fun a b => by dsimp only; rw [add_comm]⟩

theorem mem_mixedPairs {S : Finset F.P} {μ : F.P} {a b : ↥S} :
    s(a, b) ∈ mixedPairs S μ ↔ a ≠ b ∧ a.val + b.val = μ := by
  classical
  simp [mixedPairs, Sym2.mk_isDiag_iff]

/-- The quadratic monomial `c_a c_b ∈ Q(S)` attached to an unordered pair `s(a, b) : Sym2 ↥S`. -/
def pairProd (F : G.Flag) (S : Finset F.P) (e : Sym2 ↥S) : subQ (K := K) F S :=
  e.lift ⟨fun a b => X (Sum.inr a) * X (Sum.inr b), fun _ _ => mul_comm _ _⟩

@[simp] theorem pairProd_mk (F : G.Flag) (S : Finset F.P) (a b : ↥S) :
    pairProd (K := K) F S s(a, b) = X (Sum.inr a) * X (Sum.inr b) := rfl

/-- The linear toral factor `∑_i ⟨r, B_i⟩ h_i ∈ Q(S)`. -/
def toralLin (F : G.Flag) (S : Finset F.P) (r : F.P) : subQ (K := K) F S :=
  ∑ i : Fin F.rank, C (Lattice.pair r (toralBasisZ F i) : K) * hVar F S i

variable [Infinite K]

/-- Toral tangent vector `H_i ∈ Lie T ⊆ G.lie` dual to the `i`-th coordinate character. -/
def toralVec (F : G.Flag) (i : Fin F.rank) : G.lie :=
  F.T.cocharacterTangent (toralBasisZ F i)

theorem toralFrame (F : G.Flag) : F.T.ToralFrame (toralBasisZ F) (toralVec F) :=
  F.T.cocharacter_frame (toralBasisZ F)

theorem toralVec_mem (F : G.Flag) (i : Fin F.rank) : toralVec F i ∈ subgroupLie F.T.τ.range :=
  (toralFrame F).toral i

theorem toralVec_weight (F : G.Flag) (i : Fin F.rank) : F.T.Weight 0 (toralVec F i) :=
  F.T.tangent_weight_zero (toralVec_mem F i)

variable [CharP K 2]

theorem toralVec_rsq (F : G.Flag) (i : Fin F.rank) : G.rsq (toralVec F i) = toralVec F i :=
  F.T.toral (toralVec_mem F i) (fun a => ⟨Lattice.pair a (toralBasisZ F i), (toralFrame F).pairing i a⟩)

/-- Chosen root vector `E_{-a} ∈ g_{-a}` for any signed root `a ∈ Φ = d.signedRoots`.
Notice that `rootVec p a ha` has torus weight `-a`, matching the manuscript convention
`S = {a ∈ Φ : E_{-a} ∈ Lie P^-}` and coordinate `c_a` of weight `+a`. -/
def rootVec (p : d.RootGroups) (a : F.P) (ha : a ∈ d.signedRoots) : G.lie :=
  if hap : a ∈ d.roots then
    (p.root a hap).minus.vector
  else
    (p.root (-a) ((d.mem_signedRoots a).mp ha |>.resolve_left hap)).plus.vector

theorem rootVec_of_pos (p : d.RootGroups) {a : F.P} (ha : a ∈ d.roots) :
    rootVec p a ((d.mem_signedRoots a).mpr (Or.inl ha)) = (p.root a ha).minus.vector := by
  unfold rootVec
  exact dite_eq_left ha

theorem rootVec_of_neg (p : d.RootGroups) (h : p.RootSpaces) {a : F.P} (ha : a ∈ d.roots) :
    rootVec p (-a) ((d.mem_signedRoots (-a)).mpr (Or.inr (by rwa [neg_neg]))) =
      (p.root a ha).plus.vector := by
  have hna : -a ∉ d.roots := h.support.signed.asymmetric ha
  unfold rootVec
  rw [dite_eq_right hna]
  have aux : ∀ (x : F.P) (hx : x ∈ d.roots), x = a →
      (p.root x hx).plus.vector = (p.root a ha).plus.vector := by
    rintro _ _ rfl; rfl
  exact aux (- -a) _ (neg_neg a)

theorem rootVec_weight (p : d.RootGroups) {a : F.P} (ha : a ∈ d.signedRoots) :
    F.T.Weight (-a) (rootVec p a ha) := by
  unfold rootVec
  split_ifs with hap
  · exact (p.root a hap).minus.vector_weight
  · exact (p.root (-a) ((d.mem_signedRoots a).mp ha |>.resolve_left hap)).plus.vector_weight

theorem rootVec_ne (p : d.RootGroups) (h : p.RootSpaces) {a : F.P} (ha : a ∈ d.signedRoots) :
    rootVec p a ha ≠ 0 := by
  unfold rootVec
  split_ifs with hap
  · exact h.minus_nonzero hap
  · exact h.plus_nonzero ((d.mem_signedRoots a).mp ha |>.resolve_left hap)

/-- Basis vectors `H_i` (`Sum.inl i`) and `E_{-a}` (`Sum.inr ⟨a, ha⟩`) in `G.lie`. -/
def subFrame (p : d.RootGroups) {S : Finset F.P} (hS : S ⊆ d.signedRoots) :
    SubIndex F S → G.lie
  | Sum.inl i => toralVec F i
  | Sum.inr a => rootVec p a.val (hS a.property)

theorem subFrame_weight (p : d.RootGroups) {S : Finset F.P} (hS : S ⊆ d.signedRoots) :
    ∀ k : SubIndex F S, F.T.Weight (match k with | Sum.inl _ => 0 | Sum.inr a => -a.val)
      (subFrame p hS k)
  | Sum.inl i => toralVec_weight F i
  | Sum.inr a => rootVec_weight p (hS a.property)

/-- The Lie subspace `t ⊕ ⨁_{a ∈ S} g_{-a} ≤ G.lie`. -/
def subLie (p : d.RootGroups) {S : Finset F.P} (hS : S ⊆ d.signedRoots) : Submodule K G.lie :=
  Submodule.span K (Set.range (subFrame p hS))

theorem toralVec_mem_subLie (p : d.RootGroups) {S : Finset F.P} (hS : S ⊆ d.signedRoots)
    (i : Fin F.rank) : toralVec F i ∈ subLie p hS :=
  Submodule.subset_span ⟨Sum.inl i, rfl⟩

theorem subgroupLie_le_subLie (p : d.RootGroups) {S : Finset F.P} (hS : S ⊆ d.signedRoots) :
    subgroupLie F.T.τ.range ≤ subLie p hS := by
  rw [← (toralFrame F).span, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact toralVec_mem_subLie p hS i

theorem rootVec_mem_subLie (p : d.RootGroups) {S : Finset F.P} (hS : S ⊆ d.signedRoots)
    {a : F.P} (ha : a ∈ S) : rootVec p a (hS ha) ∈ subLie p hS :=
  Submodule.subset_span ⟨Sum.inr ⟨a, ha⟩, rfl⟩

theorem subLie_mono (p : d.RootGroups) {S₁ S₂ : Finset F.P}
    (hS₂ : S₂ ⊆ d.signedRoots) (hsub : S₁ ⊆ S₂) :
    subLie p (hsub.trans hS₂) ≤ subLie p hS₂ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  cases k with
  | inl i => exact toralVec_mem_subLie p hS₂ i
  | inr a => exact rootVec_mem_subLie p hS₂ (hsub a.property)

variable [Algebra.FiniteType K A]

theorem toralVec_ad_toralVec (F : G.Flag) (i j : Fin F.rank) :
    G.model.ad (toralVec F i) (toralVec F j) = 0 := by
  rw [F.T.tangent_ad (toralVec_mem F i) (toralVec_weight F j),
    F.T.dChar_zero (toralVec_mem F i), zero_smul]

theorem toralVec_ad_weight (F : G.Flag) (i : Fin F.rank) {a : F.P} {v : G.lie}
    (hv : F.T.Weight a v) :
    G.model.ad (toralVec F i) v = (Lattice.pair a (toralBasisZ F i) : K) • v := by
  rw [F.T.tangent_ad (toralVec_mem F i) hv, (toralFrame F).pairing i a]

theorem rootVec_rsq (p : d.RootGroups) (h : p.RootSpaces) {a : F.P} (ha : a ∈ d.signedRoots) :
    G.rsq (rootVec p a ha) = 0 :=
  h.signed_square (d.signed_neg ha) (rootVec_weight p ha)

theorem rootVec_ad_opposite (p : d.RootGroups) (h : p.RootSpaces) {a : F.P} (ha : a ∈ d.roots) :
    G.model.ad (rootVec p a ((d.mem_signedRoots a).mpr (Or.inl ha)))
      (rootVec p (-a) ((d.mem_signedRoots (-a)).mpr (Or.inr (by rwa [neg_neg])))) =
    (p.root a ha).corootTangent := by
  rw [rootVec_of_pos p ha, rootVec_of_neg p h ha]
  exact (p.root a ha).coroot_bracket ha

omit [Algebra.FiniteType K A] in
theorem rootVec_unique_scalar (p : d.RootGroups) (h : p.RootSpaces)
    {a : F.P} (ha : a ∈ d.signedRoots) {v : G.lie} (hv : F.T.Weight (-a) v) :
    ∃! c : K, v = c • rootVec p a ha := by
  have hne : -a ≠ 0 := neg_ne_zero.mpr (d.signedRoot_ne ⟨a, ha⟩)
  obtain ⟨c, hc⟩ := h.multiple hne (rootVec_weight p ha) (rootVec_ne p h ha) hv
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have hsub : (c' - c) • rootVec p a ha = 0 := by
    rw [sub_smul, ← hc', ← hc, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (rootVec_ne p h ha))

/-- The structure constant `ν_{u,v} ∈ K` such that `[E_{-u}, E_{-v}] = ν_{u,v} E_{-(u+v)}`
whenever `u, v, u + v ∈ Φ` (and `0` otherwise). -/
def bracketCoeff (p : d.RootGroups) (h : p.RootSpaces) (u v : F.P) : K :=
  if huv : u ∈ d.signedRoots ∧ v ∈ d.signedRoots ∧ u + v ∈ d.signedRoots then
    (rootVec_unique_scalar p h huv.2.2
      (by
        have hw := (rootVec_weight p huv.1).ad (rootVec_weight p huv.2.1)
        rwa [← neg_add] at hw)).choose
  else 0

theorem ad_rootVec_eq_bracketCoeff (p : d.RootGroups) (h : p.RootSpaces)
    {u v : F.P} (hu : u ∈ d.signedRoots) (hv : v ∈ d.signedRoots) (huv : u + v ∈ d.signedRoots) :
    G.model.ad (rootVec p u hu) (rootVec p v hv) =
      bracketCoeff p h u v • rootVec p (u + v) huv := by
  unfold bracketCoeff
  rw [dite_eq_left ⟨hu, hv, huv⟩]
  exact (rootVec_unique_scalar p h huv
    (by have hw := (rootVec_weight p hu).ad (rootVec_weight p hv); rwa [← neg_add] at hw)).choose_spec.1

theorem ad_rootVec_eq_zero_of_not_mem (p : d.RootGroups) (h : p.RootSpaces)
    {u v : F.P} (hu : u ∈ d.signedRoots) (hv : v ∈ d.signedRoots)
    (hne : u + v ≠ 0) (hnot : u + v ∉ d.signedRoots) :
    G.model.ad (rootVec p u hu) (rootVec p v hv) = 0 := by
  by_contra hnz
  have hw : F.T.Weight (-(u + v)) (G.model.ad (rootVec p u hu) (rootVec p v hv)) := by
    have := (rootVec_weight p hu).ad (rootVec_weight p hv)
    rwa [← neg_add] at this
  have hmem := h.support (-(u + v)) (neg_ne_zero.mpr hne) _ hnz hw
  have hneg : -(u + v) ∈ d.signedRoots := (d.mem_signedRoots _).mpr hmem
  exact hnot (by simpa only [neg_neg] using d.signed_neg hneg)

theorem bracketCoeff_symm (p : d.RootGroups) (h : p.RootSpaces) (u v : F.P) :
    bracketCoeff p h u v = bracketCoeff p h v u := by
  by_cases huv : u ∈ d.signedRoots ∧ v ∈ d.signedRoots ∧ u + v ∈ d.signedRoots
  · have hvu : v ∈ d.signedRoots ∧ u ∈ d.signedRoots ∧ v + u ∈ d.signedRoots :=
      ⟨huv.2.1, huv.1, by rw [add_comm]; exact huv.2.2⟩
    have h1 := ad_rootVec_eq_bracketCoeff p h huv.1 huv.2.1 huv.2.2
    have h2 := ad_rootVec_eq_bracketCoeff p h hvu.1 hvu.2.1 hvu.2.2
    rw [G.model.ad_symm] at h1
    have hEq : rootVec p (v + u) hvu.2.2 = rootVec p (u + v) huv.2.2 := by
      have aux : ∀ (x : F.P) (hx : x ∈ d.signedRoots), x = u + v →
          rootVec p x hx = rootVec p (u + v) huv.2.2 := by rintro _ _ rfl; rfl
      exact aux (v + u) hvu.2.2 (add_comm v u)
    rw [hEq] at h2
    have h3 : (bracketCoeff p h u v - bracketCoeff p h v u) • rootVec p (u + v) huv.2.2 = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right (rootVec_ne p h huv.2.2))
  · have hvu : ¬ (v ∈ d.signedRoots ∧ u ∈ d.signedRoots ∧ v + u ∈ d.signedRoots) := by
      rintro ⟨hv, hu, hsum⟩; exact huv ⟨hu, hv, by rw [add_comm]; exact hsum⟩
    unfold bracketCoeff
    rw [dite_eq_right huv, dite_eq_right hvu]

theorem bracketCoeff_self (p : d.RootGroups) (h : p.RootSpaces) (u : F.P) :
    bracketCoeff p h u u = 0 := by
  by_cases hu : u ∈ d.signedRoots ∧ u ∈ d.signedRoots ∧ u + u ∈ d.signedRoots
  · have h1 := ad_rootVec_eq_bracketCoeff p h hu.1 hu.2.1 hu.2.2
    have h0 : G.model.ad (rootVec p u hu.1) (rootVec p u hu.1) = 0 := by
      apply G.model.inj
      rw [G.model.incl_ad, map_zero, twice K]
    rw [h0] at h1
    exact ((smul_eq_zero.mp h1.symm).resolve_right (rootVec_ne p h hu.2.2))
  · unfold bracketCoeff
    rw [dite_eq_right hu]

theorem bracketCoeff_ne_zero_iff (p : d.RootGroups) (h : p.RootSpaces)
    {u v : F.P} (hu : u ∈ d.signedRoots) (hv : v ∈ d.signedRoots) (huv : u + v ∈ d.signedRoots) :
    bracketCoeff p h u v ≠ 0 ↔ G.model.ad (rootVec p u hu) (rootVec p v hv) ≠ 0 := by
  rw [ad_rootVec_eq_bracketCoeff p h hu hv huv, smul_ne_zero_iff]
  exact ⟨fun hc => ⟨hc, rootVec_ne p h huv⟩, fun h' => h'.1⟩

/-- The structure constant `ν_{a,b} ∈ K` attached to an unordered pair `s(a, b) : Sym2 ↥S`. -/
def pairBracket (p : d.RootGroups) (h : p.RootSpaces) {S : Finset F.P} (e : Sym2 ↥S) : K :=
  e.lift ⟨fun a b => bracketCoeff p h a.val b.val, fun a b => bracketCoeff_symm p h a.val b.val⟩

@[simp] theorem pairBracket_mk (p : d.RootGroups) (h : p.RootSpaces) {S : Finset F.P}
    (a b : ↥S) :
    pairBracket p h s(a, b) = bracketCoeff p h a.val b.val := rfl

/-- Toral pairing coefficient of `[E_{-a}, E_{-b}]` along `H_i` for an unordered pair `s(a, b)`. -/
def pairToralCoeff (p : d.RootGroups) {S : Finset F.P} (hS : S ⊆ d.signedRoots)
    (i : Fin F.rank) (e : Sym2 ↥S) : K :=
  e.lift ⟨fun a b =>
      F.T.dChar (dualChar (toralBasisZ F) i)
        (G.model.ad (rootVec p a.val (hS a.property)) (rootVec p b.val (hS b.property))),
    fun a b => by dsimp only; rw [G.model.ad_symm]⟩

@[simp] theorem pairToralCoeff_mk (p : d.RootGroups) {S : Finset F.P} (hS : S ⊆ d.signedRoots)
    (i : Fin F.rank) (a b : ↥S) :
    pairToralCoeff p hS i s(a, b) =
      F.T.dChar (dualChar (toralBasisZ F) i)
        (G.model.ad (rootVec p a.val (hS a.property)) (rootVec p b.val (hS b.property))) := rfl

/-- On an opposite pair `{a, -a}` (`a ∈ Φ^+`), `pairToralCoeff` is the `i`-th coroot coordinate. -/
theorem pairToralCoeff_opposite (p : d.RootGroups) (h : p.RootSpaces)
    {S : Finset F.P} (hS : S ⊆ d.signedRoots) (i : Fin F.rank)
    {a : F.P} (ha : a ∈ d.roots) (haS : a ∈ S) (hnaS : -a ∈ S) :
    pairToralCoeff p hS i s(⟨a, haS⟩, ⟨-a, hnaS⟩) =
      ((toralBasisZ F).repr (d.coroot a) i : K) := by
  rw [pairToralCoeff_mk, rootVec_ad_opposite p h ha, (p.root a ha).coroot_pair, dualChar_pair]

/-- Linear independence of `{H_i} ∪ {E_{-a} : a ∈ S}` inside `G.lie`. -/
theorem subFrame_linearIndependent (p : d.RootGroups) (h : p.RootSpaces)
    {S : Finset F.P} (hS : S ⊆ d.signedRoots) :
    LinearIndependent K (subFrame p hS) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  match k with
  | Sum.inl i =>
    have h0 := congrArg (d.weightProj 0) hc
    rw [map_sum, map_zero, Fintype.sum_sum_type] at h0
    have hroot : ∑ a : ↥S, d.weightProj 0 (c (Sum.inr a) • subFrame p hS (Sum.inr a)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      dsimp only [subFrame]
      rw [map_smul, d.weightProj_other (Ne.symm (neg_ne_zero.mpr (d.signedRoot_ne ⟨a.val, hS a.property⟩)))
        (rootVec_weight p (hS a.property)), smul_zero]
    rw [hroot, add_zero] at h0
    have htoral : ∑ j : Fin F.rank, c (Sum.inl j) • toralVec F j = 0 := by
      simpa only [subFrame, map_smul, d.weightProj_same (toralVec_weight F _)] using h0
    exact (Fintype.linearIndependent_iff.mp (toralFrame F).indep) (fun j => c (Sum.inl j)) htoral i
  | Sum.inr a =>
    have ha := congrArg (d.weightProj (-a.val)) hc
    rw [map_sum, map_zero, Fintype.sum_sum_type] at ha
    have htoral : ∑ j : Fin F.rank, d.weightProj (-a.val)
        (c (Sum.inl j) • subFrame p hS (Sum.inl j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [subFrame]
      rw [map_smul, d.weightProj_other (neg_ne_zero.mpr (d.signedRoot_ne ⟨a.val, hS a.property⟩))
        (toralVec_weight F j), smul_zero]
    rw [htoral, zero_add, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at ha
    · dsimp only [subFrame] at ha
      rw [map_smul, d.weightProj_same (rootVec_weight p (hS a.property))] at ha
      exact (smul_eq_zero.mp ha).resolve_right (rootVec_ne p h (hS a.property))
    · intro b _ hba
      dsimp only [subFrame]
      rw [map_smul, d.weightProj_other (fun he => hba (Subtype.ext (neg_injective he.symm)))
        (rootVec_weight p (hS b.property)), smul_zero]

/-- When `S = Φ = d.signedRoots`, `subLie p Φ = ⊤ = G.lie`. -/
theorem subLie_signedRoots_eq_top (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) :
    subLie p (Finset.Subset.refl d.signedRoots) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← d.adSplit.sum_proj x]
  refine Submodule.sum_mem _ fun b _ => ?_
  let v := d.weightProj b x
  have hv : F.T.Weight b v := d.adEig.mp (d.adSplit.weight_proj b x)
  by_cases h0 : v = 0
  · change v ∈ _; rw [h0]; exact Submodule.zero_mem _
  by_cases hb : b = 0
  · subst hb
    exact subgroupLie_le_subLie p _ (ht v hv)
  · have hbr : b ∈ d.signedRoots := (d.mem_signedRoots b).mpr (h.support b hb v h0 hv)
    have hnb : -b ∈ d.signedRoots := d.signed_neg hbr
    have hv' : F.T.Weight (- -b) v := by rwa [neg_neg]
    obtain ⟨c, hc, _⟩ := rootVec_unique_scalar p h hnb hv'
    change v ∈ _
    rw [hc]
    exact Submodule.smul_mem _ c (rootVec_mem_subLie p (Finset.Subset.refl _) hnb)

/-- Explicit basis of `subLie p S` indexed by `SubIndex F S = Fin F.rank ⊕ ↥S`. -/
def subBasis (p : d.RootGroups) (h : p.RootSpaces) {S : Finset F.P} (hS : S ⊆ d.signedRoots) :
    Module.Basis (SubIndex F S) K (subLie p hS) :=
  Module.Basis.span (subFrame_linearIndependent p h hS)

@[simp] theorem subBasis_apply (p : d.RootGroups) (h : p.RootSpaces)
    {S : Finset F.P} (hS : S ⊆ d.signedRoots) (k : SubIndex F S) :
    (subBasis p h hS k : G.lie) = subFrame p hS k :=
  congrArg Subtype.val (Module.Basis.span_apply (subFrame_linearIndependent p h hS) k)

/-- Closure of `subLie p S` under Lie bracket when `S` is root-addition closed. -/
theorem subLie_ad_mem (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {x y : G.lie}
    (hx : x ∈ subLie p hS.subset) (hy : y ∈ subLie p hS.subset) :
    G.model.ad x y ∈ subLie p hS.subset := by
  have hgen (k₁ k₂ : SubIndex F S) :
      G.model.ad (subFrame p hS.subset k₁) (subFrame p hS.subset k₂) ∈ subLie p hS.subset := by
    match k₁, k₂ with
    | Sum.inl i, Sum.inl j =>
      rw [subFrame, subFrame, toralVec_ad_toralVec]; exact Submodule.zero_mem _
    | Sum.inl i, Sum.inr a =>
      rw [subFrame, subFrame, toralVec_ad_weight F i (rootVec_weight p (hS.subset a.property))]
      exact Submodule.smul_mem _ _ (rootVec_mem_subLie p hS.subset a.property)
    | Sum.inr a, Sum.inl i =>
      rw [G.model.ad_symm, subFrame, subFrame,
        toralVec_ad_weight F i (rootVec_weight p (hS.subset a.property))]
      exact Submodule.smul_mem _ _ (rootVec_mem_subLie p hS.subset a.property)
    | Sum.inr a, Sum.inr b =>
      dsimp only [subFrame]
      by_cases hab0 : a.val + b.val = 0
      · have hw : F.T.Weight 0 (G.model.ad (rootVec p a.val (hS.subset a.property))
            (rootVec p b.val (hS.subset b.property))) := by
          have := (rootVec_weight p (hS.subset a.property)).ad (rootVec_weight p (hS.subset b.property))
          rwa [← neg_add, hab0, neg_zero] at this
        exact subgroupLie_le_subLie p hS.subset (ht _ hw)
      · by_cases hab : a.val + b.val ∈ d.signedRoots
        · rw [ad_rootVec_eq_bracketCoeff p h (hS.subset a.property) (hS.subset b.property) hab]
          exact Submodule.smul_mem _ _
            (rootVec_mem_subLie p hS.subset (hS.add_mem a.val a.property b.val b.property hab))
        · rw [ad_rootVec_eq_zero_of_not_mem p h (hS.subset a.property) (hS.subset b.property) hab0 hab]
          exact Submodule.zero_mem _
  have hfix : ∀ k₁ : SubIndex F S, G.model.ad (subFrame p hS.subset k₁) y ∈ subLie p hS.subset := by
    intro k₁
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k₂, rfl⟩; exact hgen k₁ k₂
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k₁, rfl⟩; exact hfix k₁
  · rw [G.model.ad_symm 0, map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [G.model.ad_symm (u + v), map_add, G.model.ad_symm y u, G.model.ad_symm y v]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [G.model.ad_symm (c • u), map_smul, G.model.ad_symm y u]
    exact Submodule.smul_mem _ c hu

/-- Closure of `subLie p S` under restricted square `G.rsq` when `S` is root-addition closed. -/
theorem subLie_rsq_mem (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {x : G.lie} (hx : x ∈ subLie p hS.subset) :
    G.rsq x ∈ subLie p hS.subset := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    cases k with
    | inl i =>
      rw [subFrame, toralVec_rsq]; exact toralVec_mem_subLie p hS.subset i
    | inr a =>
      rw [subFrame, rootVec_rsq p h]; exact Submodule.zero_mem _
  · have h0 : G.rsq 0 = 0 := Subtype.ext (mul_zero _)
    rw [h0]; exact Submodule.zero_mem _
  · intro u v hu hv hru hrv
    rw [← G.model_rsq, G.model.squareMap_add, G.model_rsq, G.model_rsq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hru hrv) (subLie_ad_mem p h ht hS hu hv)
  · intro c u _ hru
    rw [← G.model_rsq, G.model.squareMap_smul, G.model_rsq]
    exact Submodule.smul_mem _ _ hru

/-- The `Restricted` polynomial model for `subLie p S`. -/
def subModel (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) :
    Restricted K (subLie p hS.subset) G.Aug (SubIndex F S) where
  basis := subBasis p h hS.subset
  incl := G.generator.comp (subLie p hS.subset).subtype
  inj := G.generator_injective.comp Subtype.val_injective
  square := fun x => by
    refine ⟨⟨G.rsq x.val, subLie_rsq_mem p h ht hS x.property⟩, ?_⟩
    exact G.generator_rsq x.val

/-- The polynomial differential `d_Q` on `Q(S)`. -/
abbrev subD (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) :
    Differential K (subQ (K := K) F S) :=
  (subModel p h ht hS).D

theorem subModel_squareMap_val (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (x : subLie p hS.subset) :
    ((subModel p h ht hS).squareMap x : G.lie) = G.rsq x.val := by
  apply G.generator_injective
  exact ((subModel p h ht hS).incl_squareMap x).trans (G.generator_rsq x.val).symm

theorem subModel_ad_val (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (x y : subLie p hS.subset) :
    ((subModel p h ht hS).ad x y : G.lie) = G.model.ad x.val y.val := by
  apply G.generator_injective
  exact ((subModel p h ht hS).incl_ad x y).trans (G.model.incl_ad x.val y.val).symm

omit [Infinite K] [Algebra.FiniteType K A] in
/-- General char-2 unordered-pair formula for `P.der (X k)` in any `Restricted` model. -/
theorem restricted_der_X_sym2 {W V ι : Type} [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    [Fintype ι] [DecidableEq ι] (P : Restricted K W V ι) (k : ι) :
    P.D.d (X k) =
      (∑ i : ι, X i ^ 2 * C (P.basis.coord k (P.squareMap (P.basis i)))) +
      (∑ e ∈ (Finset.univ : Finset (Sym2 ι)).filter (fun e => ¬e.IsDiag),
        e.lift ⟨fun i j => X i * X j * C (P.basis.coord k (P.ad (P.basis i) (P.basis j))),
          fun i j => by dsimp only; rw [mul_comm (X j) (X i), P.ad_symm]⟩) := by
  change P.der (X k) = _
  rw [P.der_X, Restricted.quad]
  have hsplit : ∑ i : ι, ∑ j : ι, X i * X j * C (P.coord k (P.v i * P.v j)) =
      (∑ i : ι, X i ^ 2 * C (P.basis.coord k (P.squareMap (P.basis i)))) +
      ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2),
        X p.1 * X p.2 * C (P.coord k (P.v p.1 * P.v p.2)) := by
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ι × ι)))
        (p := fun p : ι × ι => p.1 = p.2)]
    congr 1
    · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 he
        have e1 : i₁ = j₁ := (Finset.mem_filter.mp h1).2
        have e2 : i₂ = j₂ := (Finset.mem_filter.mp h2).2
        subst e1; subst e2; dsimp at he; subst he; rfl
      · intro i _
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨i, j⟩ h1
        have he : i = j := (Finset.mem_filter.mp h1).2
        subst he
        rw [pow_two]
        congr 2
  rw [hsplit]
  congr 1
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2))
    (t := (Finset.univ : Finset (Sym2 ι)).filter (fun e => ¬e.IsDiag))
    (g := fun p : ι × ι => s(p.1, p.2))
    (f := fun p : ι × ι => X p.1 * X p.2 * C (P.coord k (P.v p.1 * P.v p.2)))
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Sym2.mk_isDiag_iff]; exact (Finset.mem_filter.mp hp).2⟩)
  rw [← hfiber]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by
      have hnd := (Finset.mem_filter.mp he).2
      rwa [Sym2.mk_isDiag_iff] at hnd
    have hset : ((Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2)).filter
        (fun p => s(p.1, p.2) = s(i, j)) = {(i, j), (j, i)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hij, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hij.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.sum_pair (fun h => hij (Prod.mk.inj h).1)]
    dsimp only [Sym2.lift_mk]
    rw [mul_comm (X j) (X i), ← mul_add, ← map_add, ← map_add]
    congr 2

private theorem subBasis_coord_toral_of_toral (p : d.RootGroups) (h : p.RootSpaces)
    {S : Finset F.P} (hS : S ⊆ d.signedRoots) (i : Fin F.rank)
    {v : subLie p hS} (hv : v.val ∈ subgroupLie F.T.τ.range) :
    (subBasis p h hS).coord (Sum.inl i) v = F.T.dChar (dualChar (toralBasisZ F) i) v.val := by
  have hsum : ∑ j : Fin F.rank, F.T.dChar (dualChar (toralBasisZ F) j) v.val • toralVec F j =
      v.val := (toralFrame F).sum hv
  have hv_eq : v = ∑ j : Fin F.rank,
      F.T.dChar (dualChar (toralBasisZ F) j) v.val • subBasis p h hS (Sum.inl j) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa only [SetLike.val_smul, subBasis_apply, subFrame] using hsum.symm
  conv_lhs => rw [hv_eq]
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro j _ hji
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (fun he => hji (Sum.inl.inj he).symm), smul_zero]

private theorem subBasis_coord_toral_of_root (p : d.RootGroups) (h : p.RootSpaces)
    {S : Finset F.P} (hS : S ⊆ d.signedRoots) (i : Fin F.rank)
    {a : F.P} (ha : a ∈ S) (c : K) (v : subLie p hS)
    (hv : v.val = c • rootVec p a (hS ha)) :
    (subBasis p h hS).coord (Sum.inl i) v = 0 := by
  have heq : v = c • subBasis p h hS (Sum.inr ⟨a, ha⟩) := by
    apply Subtype.ext
    simp only [SetLike.val_smul, subBasis_apply, subFrame, hv]
  rw [heq, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (by simp), smul_zero]

private theorem subBasis_coord_root_of_toral (p : d.RootGroups) (h : p.RootSpaces)
    {S : Finset F.P} (hS : S ⊆ d.signedRoots) (r : ↥S)
    {v : subLie p hS} (hv : v.val ∈ subgroupLie F.T.τ.range) :
    (subBasis p h hS).coord (Sum.inr r) v = 0 := by
  have hsum := (toralFrame F).sum hv
  have hv_eq : v = ∑ j : Fin F.rank,
      F.T.dChar (dualChar (toralBasisZ F) j) v.val • subBasis p h hS (Sum.inl j) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa only [SetLike.val_smul, subBasis_apply, subFrame] using hsum.symm
  conv_lhs => rw [hv_eq]
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (by simp), smul_zero]

private theorem subBasis_coord_root_of_root (p : d.RootGroups) (h : p.RootSpaces)
    {S : Finset F.P} (hS : S ⊆ d.signedRoots) (r a : ↥S) (c : K) (v : subLie p hS)
    (hv : v.val = c • rootVec p a.val (hS a.property)) :
    (subBasis p h hS).coord (Sum.inr r) v = if a = r then c else 0 := by
  classical
  have heq : v = c • subBasis p h hS (Sum.inr a) := by
    apply Subtype.ext; simp only [SetLike.val_smul, subBasis_apply, subFrame, hv]
  rw [heq, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact (h2 (Sum.inr.inj h1)).elim
  · exact (h1 (congrArg Sum.inr h2)).elim
  · simp

/-- **Explicit formula for `d_Q(h_i)` in `Q(S)`:**
`d_Q(h_i) = h_i^2 + ∑_{{a,-a} ⊆ S} ⟨e_i^*, a^∨⟩ c_a c_{-a}`. -/
theorem subD_hVar (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (i : Fin F.rank) :
    (subD p h ht hS).d (hVar F S i) =
      (hVar F S i) ^ 2 +
      ∑ e ∈ mixedPairs S 0, C (pairToralCoeff p hS.subset i e) * pairProd F S e := by
  classical
  rw [restricted_der_X_sym2 (subModel p h ht hS) (Sum.inl i)]
  congr 1
  · rw [Fintype.sum_sum_type]
    have hroots : ∑ a : ↥S, (X (Sum.inr a : SubIndex F S) : subQ (K := K) F S) ^ 2 *
        C ((subModel p h ht hS).basis.coord (Sum.inl i)
          ((subModel p h ht hS).squareMap ((subModel p h ht hS).basis (Sum.inr a)))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hz : (subModel p h ht hS).squareMap ((subModel p h ht hS).basis (Sum.inr a)) = 0 := by
        apply Subtype.ext
        rw [subModel_squareMap_val, show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
          rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _, rootVec_rsq p h]
        rfl
      rw [hz, map_zero, map_zero, mul_zero]
    rw [hroots, add_zero, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · have hsq : (subModel p h ht hS).squareMap ((subModel p h ht hS).basis (Sum.inl i)) =
          (subModel p h ht hS).basis (Sum.inl i) := by
        apply Subtype.ext
        rw [subModel_squareMap_val, show ((subModel p h ht hS).basis (Sum.inl i) : G.lie) =
          toralVec F i from subBasis_apply p h hS.subset _, toralVec_rsq]
      rw [hsq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        map_one, mul_one]
    · intro j _ hji
      have hsq : (subModel p h ht hS).squareMap ((subModel p h ht hS).basis (Sum.inl j)) =
          (subModel p h ht hS).basis (Sum.inl j) := by
        apply Subtype.ext
        rw [subModel_squareMap_val, show ((subModel p h ht hS).basis (Sum.inl j) : G.lie) =
          toralVec F j from subBasis_apply p h hS.subset _, toralVec_rsq]
      rw [hsq, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (fun he => hji (Sum.inl.inj he).symm), map_zero, mul_zero]
  · refine (Finset.sum_bij_ne_zero (fun e _ _ => e.map Sum.inr) ?_ ?_ ?_ ?_).symm
    · intro e he _
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, _⟩ := mem_mixedPairs.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change ¬(s(Sum.inr a, Sum.inr b) : Sym2 (SubIndex F S)).IsDiag
          rw [Sym2.mk_isDiag_iff]
          exact fun h' => hab (Sum.inr.inj h')⟩
    · intro e₁ _ _ e₂ _ _ h12
      exact Sym2.map.injective Sum.inr_injective h12
    · intro e he hne
      induction e using Sym2.ind with
      | _ k₁ k₂ =>
        have hk12 : k₁ ≠ k₂ := by
          have := (Finset.mem_filter.mp he).2; rwa [Sym2.mk_isDiag_iff] at this
        match k₁, k₂ with
        | Sum.inl j₁, Sum.inl j₂ =>
          exfalso; apply hne
          dsimp only [Sym2.lift_mk]
          have hz : (subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inl j₁))
              ((subModel p h ht hS).basis (Sum.inl j₂)) = 0 := by
            apply Subtype.ext
            rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inl j₁) : G.lie) =
              toralVec F j₁ from subBasis_apply p h hS.subset _,
              show ((subModel p h ht hS).basis (Sum.inl j₂) : G.lie) =
              toralVec F j₂ from subBasis_apply p h hS.subset _, toralVec_ad_toralVec]
            rfl
          rw [hz, map_zero, map_zero, mul_zero]
        | Sum.inl j, Sum.inr a =>
          exfalso; apply hne
          dsimp only [Sym2.lift_mk]
          have hc0 : (subBasis p h hS.subset).coord (Sum.inl i)
              ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inl j))
                ((subModel p h ht hS).basis (Sum.inr a))) = 0 := by
            apply subBasis_coord_toral_of_root p h hS.subset i a.property
              (Lattice.pair (-a.val) (toralBasisZ F j) : K)
            rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inl j) : G.lie) =
              toralVec F j from subBasis_apply p h hS.subset _,
              show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
              rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
              toralVec_ad_weight F j (rootVec_weight p (hS.subset a.property))]
          change _ * C ((subBasis p h hS.subset).coord (Sum.inl i) _) = 0
          rw [hc0, map_zero, mul_zero]
        | Sum.inr a, Sum.inl j =>
          exfalso; apply hne
          dsimp only [Sym2.lift_mk]
          have hc0 : (subBasis p h hS.subset).coord (Sum.inl i)
              ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                ((subModel p h ht hS).basis (Sum.inl j))) = 0 := by
            apply subBasis_coord_toral_of_root p h hS.subset i a.property
              (Lattice.pair (-a.val) (toralBasisZ F j) : K)
            rw [subModel_ad_val, G.model.ad_symm,
              show ((subModel p h ht hS).basis (Sum.inl j) : G.lie) =
              toralVec F j from subBasis_apply p h hS.subset _,
              show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
              rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
              toralVec_ad_weight F j (rootVec_weight p (hS.subset a.property))]
          change _ * C ((subBasis p h hS.subset).coord (Sum.inl i) _) = 0
          rw [hc0, map_zero, mul_zero]
        | Sum.inr a, Sum.inr b =>
          have hab : a ≠ b := fun h' => hk12 (congrArg Sum.inr h')
          by_cases hsum : a.val + b.val = 0
          · refine ⟨s(a, b), mem_mixedPairs.mpr ⟨hab, hsum⟩, ?_, rfl⟩
            intro hzero; apply hne
            dsimp only [Sym2.lift_mk]
            have hw : F.T.Weight 0 (G.model.ad (rootVec p a.val (hS.subset a.property))
                (rootVec p b.val (hS.subset b.property))) := by
              have := (rootVec_weight p (hS.subset a.property)).ad (rootVec_weight p (hS.subset b.property))
              rwa [← neg_add, hsum, neg_zero] at this
            have hct : (subBasis p h hS.subset).coord (Sum.inl i)
                ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                  ((subModel p h ht hS).basis (Sum.inr b))) =
                pairToralCoeff p hS.subset i s(a, b) := by
              rw [subBasis_coord_toral_of_toral p h hS.subset i, subModel_ad_val,
                show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                  rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
                show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                  rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _]
              · rfl
              · rw [subModel_ad_val,
                  show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                    rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
                  show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                    rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _]
                exact ht _ hw
            change X (Sum.inr a) * X (Sum.inr b) * C ((subBasis p h hS.subset).coord (Sum.inl i) _) = 0
            rw [hct, mul_comm]; exact hzero
          · exfalso; apply hne
            dsimp only [Sym2.lift_mk]
            have hc0 : (subBasis p h hS.subset).coord (Sum.inl i)
                ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                  ((subModel p h ht hS).basis (Sum.inr b))) = 0 := by
              by_cases habr : a.val + b.val ∈ d.signedRoots
              · have habS : a.val + b.val ∈ S := hS.add_mem a.val a.property b.val b.property habr
                apply subBasis_coord_toral_of_root p h hS.subset i habS (bracketCoeff p h a.val b.val)
                rw [subModel_ad_val,
                  show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                    rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
                  show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                    rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _,
                  ad_rootVec_eq_bracketCoeff p h (hS.subset a.property) (hS.subset b.property) habr]
              · have hz : (subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                    ((subModel p h ht hS).basis (Sum.inr b)) = 0 := by
                  apply Subtype.ext
                  rw [subModel_ad_val,
                    show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                      rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
                    show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                      rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _,
                    ad_rootVec_eq_zero_of_not_mem p h (hS.subset a.property) (hS.subset b.property) hsum habr]
                  rfl
                rw [hz, map_zero]
            change _ * C ((subBasis p h hS.subset).coord (Sum.inl i) _) = 0
            rw [hc0, map_zero, mul_zero]
    · intro e he _
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨_, hsum⟩ := mem_mixedPairs.mp he
        have hw : F.T.Weight 0 (G.model.ad (rootVec p a.val (hS.subset a.property))
            (rootVec p b.val (hS.subset b.property))) := by
          have := (rootVec_weight p (hS.subset a.property)).ad (rootVec_weight p (hS.subset b.property))
          rwa [← neg_add, hsum, neg_zero] at this
        have hct : (subBasis p h hS.subset).coord (Sum.inl i)
            ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
              ((subModel p h ht hS).basis (Sum.inr b))) =
            pairToralCoeff p hS.subset i s(a, b) := by
          rw [subBasis_coord_toral_of_toral p h hS.subset i, subModel_ad_val,
            show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
              rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
            show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
              rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _]
          · rfl
          · rw [subModel_ad_val,
              show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
              show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _]
            exact ht _ hw
        change C (pairToralCoeff p hS.subset i s(a, b)) * (X (Sum.inr a) * X (Sum.inr b)) =
          X (Sum.inr a) * X (Sum.inr b) *
            C ((subBasis p h hS.subset).coord (Sum.inl i)
              ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                ((subModel p h ht hS).basis (Sum.inr b))))
        rw [hct, mul_comm]

/-- **Explicit formula for `d_Q(c_r)` in `Q(S)`:**
`d_Q(c_r) = (∑_i ⟨r, B_i⟩ h_i) c_r + ∑_{{a,b} ⊆ S, a ≠ b, a+b=r} ν_{a,b} c_a c_b`. -/
theorem subD_cVar (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {r : F.P} (hr : r ∈ S) :
    (subD p h ht hS).d (cVar F S r hr) =
      toralLin F S r * cVar F S r hr +
      ∑ e ∈ mixedPairs S r, C (pairBracket p h e) * pairProd F S e := by
  classical
  let rr : ↥S := ⟨r, hr⟩
  rw [restricted_der_X_sym2 (subModel p h ht hS) (Sum.inr rr)]
  have hdiag : ∑ k : SubIndex F S, (X k : subQ (K := K) F S) ^ 2 *
      C ((subModel p h ht hS).basis.coord (Sum.inr rr)
        ((subModel p h ht hS).squareMap ((subModel p h ht hS).basis k))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    cases k with
    | inl i =>
      have hsq : ((subModel p h ht hS).squareMap ((subModel p h ht hS).basis (Sum.inl i))).val ∈
          subgroupLie F.T.τ.range := by
        rw [subModel_squareMap_val, show ((subModel p h ht hS).basis (Sum.inl i) : G.lie) =
          toralVec F i from subBasis_apply p h hS.subset _, toralVec_rsq]
        exact toralVec_mem F i
      change X (Sum.inl i) ^ 2 *
        C ((subBasis p h hS.subset).coord (Sum.inr rr)
          ((subModel p h ht hS).squareMap ((subModel p h ht hS).basis (Sum.inl i)))) = 0
      rw [subBasis_coord_root_of_toral p h hS.subset rr hsq, map_zero, mul_zero]
    | inr a =>
      have hz : (subModel p h ht hS).squareMap ((subModel p h ht hS).basis (Sum.inr a)) = 0 := by
        apply Subtype.ext
        rw [subModel_squareMap_val, show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
          rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _, rootVec_rsq p h]
        rfl
      rw [hz, map_zero, map_zero, mul_zero]
  rw [hdiag, zero_add]
  let P_all := (Finset.univ : Finset (Sym2 (SubIndex F S))).filter (fun e => ¬e.IsDiag)
  let isToralRoot : Sym2 (SubIndex F S) → Prop :=
    fun e => e.lift ⟨fun k₁ k₂ => (k₁.isLeft ∧ k₂.isRight) ∨ (k₁.isRight ∧ k₂.isLeft),
      fun _ _ => by dsimp only; exact propext ⟨fun h => h.symm.imp And.symm And.symm,
        fun h => h.symm.imp And.symm And.symm⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not (s := P_all) (p := isToralRoot)]
  congr 1
  · unfold toralLin
    rw [Finset.sum_mul]
    refine (Finset.sum_bij_ne_zero
      (fun (i : Fin F.rank) _ _ => s(Sum.inl i, Sum.inr rr)) ?_ ?_ ?_ ?_).symm
    · intro i _ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        by simp [isToralRoot]⟩
    · intro i₁ _ _ i₂ _ _ h12
      simp only [Sym2.eq_iff, Sum.inl.injEq, reduceCtorEq, and_false, or_false] at h12
      exact h12.1
    · intro e he hne
      obtain ⟨_, he_tr⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ k₁ k₂ =>
        match k₁, k₂ with
        | Sum.inl _, Sum.inl _ => simp [isToralRoot] at he_tr
        | Sum.inr _, Sum.inr _ => simp [isToralRoot] at he_tr
        | Sum.inl i, Sum.inr a =>
          have hcoord : (subBasis p h hS.subset).coord (Sum.inr rr)
              ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inl i))
                ((subModel p h ht hS).basis (Sum.inr a))) =
              if a = rr then (Lattice.pair a.val (toralBasisZ F i) : K) else 0 := by
            have hneg : (Lattice.pair (-a.val) (toralBasisZ F i) : K) =
                (Lattice.pair a.val (toralBasisZ F i) : K) := by
              rw [neg_pair, Int.cast_neg, CharTwo.neg_eq]
            rw [← hneg]
            apply subBasis_coord_root_of_root p h hS.subset rr a
            rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inl i) : G.lie) =
              toralVec F i from subBasis_apply p h hS.subset _,
              show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
              rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
              toralVec_ad_weight F i (rootVec_weight p (hS.subset a.property))]
          by_cases har : a = rr
          · subst har
            refine ⟨i, Finset.mem_univ i, ?_, rfl⟩
            intro hzero; apply hne
            dsimp only [Sym2.lift_mk]
            change X (Sum.inl i) * X (Sum.inr rr) * C ((subBasis p h hS.subset).coord (Sum.inr rr) _) = 0
            rw [hcoord, ite_eq_left rfl]
            simpa only [mul_assoc, mul_left_comm, mul_comm] using hzero
          · exfalso; apply hne
            dsimp only [Sym2.lift_mk]
            change X (Sum.inl i) * X (Sum.inr a) * C ((subBasis p h hS.subset).coord (Sum.inr rr) _) = 0
            rw [hcoord, ite_eq_right har, map_zero, mul_zero]
        | Sum.inr a, Sum.inl i =>
          have hcoord : (subBasis p h hS.subset).coord (Sum.inr rr)
              ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                ((subModel p h ht hS).basis (Sum.inl i))) =
              if a = rr then (Lattice.pair a.val (toralBasisZ F i) : K) else 0 := by
            have hneg : (Lattice.pair (-a.val) (toralBasisZ F i) : K) =
                (Lattice.pair a.val (toralBasisZ F i) : K) := by
              rw [neg_pair, Int.cast_neg, CharTwo.neg_eq]
            rw [← hneg]
            apply subBasis_coord_root_of_root p h hS.subset rr a
            rw [subModel_ad_val, G.model.ad_symm,
              show ((subModel p h ht hS).basis (Sum.inl i) : G.lie) =
              toralVec F i from subBasis_apply p h hS.subset _,
              show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
              rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
              toralVec_ad_weight F i (rootVec_weight p (hS.subset a.property))]
          by_cases har : a = rr
          · subst har
            refine ⟨i, Finset.mem_univ i, ?_, Sym2.eq_swap⟩
            intro hzero; apply hne
            dsimp only [Sym2.lift_mk]
            change X (Sum.inr rr) * X (Sum.inl i) * C ((subBasis p h hS.subset).coord (Sum.inr rr) _) = 0
            rw [hcoord, ite_eq_left rfl]
            simpa only [mul_assoc, mul_left_comm, mul_comm] using hzero
          · exfalso; apply hne
            dsimp only [Sym2.lift_mk]
            change X (Sum.inr a) * X (Sum.inl i) * C ((subBasis p h hS.subset).coord (Sum.inr rr) _) = 0
            rw [hcoord, ite_eq_right har, map_zero, mul_zero]
    · intro i _ _
      dsimp only [Sym2.lift_mk]
      have hcoord : (subBasis p h hS.subset).coord (Sum.inr rr)
          ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inl i))
            ((subModel p h ht hS).basis (Sum.inr rr))) =
          (Lattice.pair r (toralBasisZ F i) : K) := by
        have hneg : (Lattice.pair (-r) (toralBasisZ F i) : K) =
            (Lattice.pair r (toralBasisZ F i) : K) := by
          rw [neg_pair, Int.cast_neg, CharTwo.neg_eq]
        rw [← hneg]
        have h1 := subBasis_coord_root_of_root p h hS.subset rr rr
          (Lattice.pair (-r) (toralBasisZ F i) : K)
          ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inl i))
            ((subModel p h ht hS).basis (Sum.inr rr)))
          (by
            rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inl i) : G.lie) =
              toralVec F i from subBasis_apply p h hS.subset _,
              show ((subModel p h ht hS).basis (Sum.inr rr) : G.lie) =
              rootVec p r (hS.subset hr) from subBasis_apply p h hS.subset _,
              toralVec_ad_weight F i (rootVec_weight p (hS.subset hr))])
        rw [ite_eq_left rfl] at h1
        exact h1
      change C (Lattice.pair r (toralBasisZ F i) : K) * hVar F S i * cVar F S r hr =
        X (Sum.inl i) * X (Sum.inr rr) * C ((subBasis p h hS.subset).coord (Sum.inr rr) _)
      rw [hcoord]; ring
  · refine (Finset.sum_bij_ne_zero (fun e _ _ => e.map Sum.inr) ?_ ?_ ?_ ?_).symm
    · intro e he _
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, _⟩ := mem_mixedPairs.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change ¬(s(Sum.inr a, Sum.inr b) : Sym2 (SubIndex F S)).IsDiag
          rw [Sym2.mk_isDiag_iff]
          exact fun h' => hab (Sum.inr.inj h')⟩,
          by simp [isToralRoot]⟩
    · intro e₁ _ _ e₂ _ _ h12
      exact Sym2.map.injective Sum.inr_injective h12
    · intro e he hne
      obtain ⟨he_all, he_ntr⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ k₁ k₂ =>
        have hk12 : k₁ ≠ k₂ := by
          have := (Finset.mem_filter.mp he_all).2; rwa [Sym2.mk_isDiag_iff] at this
        match k₁, k₂ with
        | Sum.inl _, Sum.inr _ => simp [isToralRoot] at he_ntr
        | Sum.inr _, Sum.inl _ => simp [isToralRoot] at he_ntr
        | Sum.inl j₁, Sum.inl j₂ =>
          exfalso; apply hne
          dsimp only [Sym2.lift_mk]
          have hz : (subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inl j₁))
              ((subModel p h ht hS).basis (Sum.inl j₂)) = 0 := by
            apply Subtype.ext
            rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inl j₁) : G.lie) =
              toralVec F j₁ from subBasis_apply p h hS.subset _,
              show ((subModel p h ht hS).basis (Sum.inl j₂) : G.lie) =
              toralVec F j₂ from subBasis_apply p h hS.subset _, toralVec_ad_toralVec]
            rfl
          rw [hz, map_zero, map_zero, mul_zero]
        | Sum.inr a, Sum.inr b =>
          have hab : a ≠ b := fun h' => hk12 (congrArg Sum.inr h')
          by_cases hsum : a.val + b.val = r
          · refine ⟨s(a, b), mem_mixedPairs.mpr ⟨hab, hsum⟩, ?_, rfl⟩
            intro hzero; apply hne
            dsimp only [Sym2.lift_mk]
            have hbr : (subBasis p h hS.subset).coord (Sum.inr rr)
                ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                  ((subModel p h ht hS).basis (Sum.inr b))) =
                pairBracket p h s(a, b) := by
              have habr : a.val + b.val ∈ d.signedRoots := hsum ▸ hS.subset hr
              have h1 := subBasis_coord_root_of_root p h hS.subset rr rr
                (bracketCoeff p h a.val b.val)
                ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                  ((subModel p h ht hS).basis (Sum.inr b)))
                (by
                  rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                    rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
                    show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                    rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _,
                    ad_rootVec_eq_bracketCoeff p h (hS.subset a.property) (hS.subset b.property) habr]
                  have aux : ∀ (x : F.P) (hx : x ∈ d.signedRoots), x = r →
                      rootVec p x hx = rootVec p r (hS.subset hr) := by rintro _ _ rfl; rfl
                  rw [aux (a.val + b.val) habr hsum])
              rw [ite_eq_left rfl] at h1
              exact h1
            change X (Sum.inr a) * X (Sum.inr b) * C ((subBasis p h hS.subset).coord (Sum.inr rr) _) = 0
            rw [hbr, mul_comm]; exact hzero
          · exfalso; apply hne
            dsimp only [Sym2.lift_mk]
            have hc0 : (subBasis p h hS.subset).coord (Sum.inr rr)
                ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                  ((subModel p h ht hS).basis (Sum.inr b))) = 0 := by
              by_cases hab0 : a.val + b.val = 0
              · apply subBasis_coord_root_of_toral p h hS.subset rr
                rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                  rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
                  show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                  rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _]
                have hw := (rootVec_weight p (hS.subset a.property)).ad (rootVec_weight p (hS.subset b.property))
                rw [← neg_add, hab0, neg_zero] at hw
                exact ht _ hw
              · by_cases habr : a.val + b.val ∈ d.signedRoots
                · have habS : a.val + b.val ∈ S := hS.add_mem a.val a.property b.val b.property habr
                  have h1 := subBasis_coord_root_of_root p h hS.subset rr ⟨a.val + b.val, habS⟩
                    (bracketCoeff p h a.val b.val)
                    ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                      ((subModel p h ht hS).basis (Sum.inr b)))
                    (by
                      rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                        rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
                        show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                        rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _,
                        ad_rootVec_eq_bracketCoeff p h (hS.subset a.property) (hS.subset b.property) habr])
                  rw [h1, ite_eq_right (fun he => hsum (congrArg Subtype.val he))]
                · have hz : (subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                      ((subModel p h ht hS).basis (Sum.inr b)) = 0 := by
                    apply Subtype.ext
                    rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                      rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
                      show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                      rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _,
                      ad_rootVec_eq_zero_of_not_mem p h (hS.subset a.property) (hS.subset b.property) hab0 habr]
                    rfl
                  rw [hz, map_zero]
            change _ * C ((subBasis p h hS.subset).coord (Sum.inr rr) _) = 0
            rw [hc0, map_zero, mul_zero]
    · intro e he _
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨_, hsum⟩ := mem_mixedPairs.mp he
        have habr : a.val + b.val ∈ d.signedRoots := hsum ▸ hS.subset hr
        have hbr : (subBasis p h hS.subset).coord (Sum.inr rr)
            ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
              ((subModel p h ht hS).basis (Sum.inr b))) =
            pairBracket p h s(a, b) := by
          have h1 := subBasis_coord_root_of_root p h hS.subset rr rr
            (bracketCoeff p h a.val b.val)
            ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
              ((subModel p h ht hS).basis (Sum.inr b)))
            (by
              rw [subModel_ad_val, show ((subModel p h ht hS).basis (Sum.inr a) : G.lie) =
                rootVec p a.val (hS.subset a.property) from subBasis_apply p h hS.subset _,
                show ((subModel p h ht hS).basis (Sum.inr b) : G.lie) =
                rootVec p b.val (hS.subset b.property) from subBasis_apply p h hS.subset _,
                ad_rootVec_eq_bracketCoeff p h (hS.subset a.property) (hS.subset b.property) habr]
              have aux : ∀ (x : F.P) (hx : x ∈ d.signedRoots), x = r →
                  rootVec p x hx = rootVec p r (hS.subset hr) := by rintro _ _ rfl; rfl
              rw [aux (a.val + b.val) habr hsum])
          rw [ite_eq_left rfl] at h1
          exact h1
        change C (pairBracket p h s(a, b)) * (X (Sum.inr a) * X (Sum.inr b)) =
          X (Sum.inr a) * X (Sum.inr b) *
            C ((subBasis p h hS.subset).coord (Sum.inr rr)
              ((subModel p h ht hS).ad ((subModel p h ht hS).basis (Sum.inr a))
                ((subModel p h ht hS).basis (Sum.inr b))))
        rw [hbr, mul_comm]

end SubalgebraModel

/-! ### Section 3: Functorial Restriction Maps and Group-Level `FirstExt` Bridge -/

section RestrictionAndBridge

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Restriction of polynomial cochains `Q(S₂) →ₐ[K] Q(S₁)` for `S₁ ⊆ S₂`. -/
def resQ (F : G.Flag) {S₁ S₂ : Finset F.P} (_hsub : S₁ ⊆ S₂) :
    subQ (K := K) F S₂ →ₐ[K] subQ (K := K) F S₁ :=
  MvPolynomial.aeval fun k =>
    match k with
    | Sum.inl i => hVar F S₁ i
    | Sum.inr a => if ha : a.val ∈ S₁ then cVar F S₁ a.val ha else 0

/-- Inclusion section `Q(S₁) →ₐ[K] Q(S₂)` for `S₁ ⊆ S₂`. -/
def inclQ (F : G.Flag) {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) :
    subQ (K := K) F S₁ →ₐ[K] subQ (K := K) F S₂ :=
  MvPolynomial.aeval fun k =>
    match k with
    | Sum.inl i => hVar F S₂ i
    | Sum.inr a => cVar F S₂ a.val (hsub a.property)

@[simp] theorem resQ_hVar {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) (i : Fin F.rank) :
    resQ (K := K) F hsub (hVar F S₂ i) = hVar F S₁ i :=
  MvPolynomial.aeval_X _ _

theorem resQ_cVar_mem {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) {a : F.P}
    (ha₂ : a ∈ S₂) (ha₁ : a ∈ S₁) :
    resQ (K := K) F hsub (cVar F S₂ a ha₂) = cVar F S₁ a ha₁ := by
  unfold resQ
  rw [MvPolynomial.aeval_X]
  exact dite_eq_left ha₁

theorem resQ_cVar_not_mem {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) {a : F.P}
    (ha₂ : a ∈ S₂) (ha₁ : a ∉ S₁) :
    resQ (K := K) F hsub (cVar F S₂ a ha₂) = 0 := by
  unfold resQ
  rw [MvPolynomial.aeval_X]
  exact dite_eq_right ha₁

@[simp] theorem inclQ_hVar {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) (i : Fin F.rank) :
    inclQ (K := K) F hsub (hVar F S₁ i) = hVar F S₂ i :=
  MvPolynomial.aeval_X _ _

@[simp] theorem inclQ_cVar {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) {a : F.P} (ha₁ : a ∈ S₁) :
    inclQ (K := K) F hsub (cVar F S₁ a ha₁) = cVar F S₂ a (hsub ha₁) :=
  MvPolynomial.aeval_X _ _

theorem resQ_inclQ {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) (f : subQ (K := K) F S₁) :
    resQ F hsub (inclQ F hsub f) = f := by
  have hcomp : (resQ (K := K) F hsub).comp (inclQ F hsub) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    rintro (i | ⟨a, ha⟩)
    · simp
    · rw [AlgHom.comp_apply, AlgHom.id_apply]
      change resQ F hsub (inclQ F hsub (cVar F S₁ a ha)) = cVar F S₁ a ha
      rw [inclQ_cVar, resQ_cVar_mem hsub (hsub ha) ha]
  exact AlgHom.congr_fun hcomp f

theorem resQ_surjective {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) :
    Function.Surjective (resQ (K := K) F hsub) :=
  fun f => ⟨inclQ F hsub f, resQ_inclQ hsub f⟩

theorem resQ_comp {S₁ S₂ S₃ : Finset F.P} (h12 : S₁ ⊆ S₂) (h23 : S₂ ⊆ S₃)
    (f : subQ (K := K) F S₃) :
    resQ F h12 (resQ F h23 f) = resQ F (h12.trans h23) f := by
  have hcomp : (resQ (K := K) F h12).comp (resQ F h23) = resQ F (h12.trans h23) := by
    apply MvPolynomial.algHom_ext
    rintro (i | ⟨a, ha⟩)
    · simp
    · change resQ F h12 (resQ F h23 (cVar F S₃ a ha)) = resQ F (h12.trans h23) (cVar F S₃ a ha)
      by_cases ha1 : a ∈ S₁
      · rw [resQ_cVar_mem h23 ha (h12 ha1), resQ_cVar_mem h12 (h12 ha1) ha1,
          resQ_cVar_mem (h12.trans h23) ha ha1]
      · by_cases ha2 : a ∈ S₂
        · rw [resQ_cVar_mem h23 ha ha2, resQ_cVar_not_mem h12 ha2 ha1,
            resQ_cVar_not_mem (h12.trans h23) ha ha1]
        · rw [resQ_cVar_not_mem h23 ha ha2, map_zero,
            resQ_cVar_not_mem (h12.trans h23) ha ha1]
  exact AlgHom.congr_fun hcomp f

private theorem weight_one_eq_sum {ι : Type*} (m : ι →₀ ℕ) :
    (Finsupp.weight 1) m = m.sum (fun _ n => n) := by
  simp [Finsupp.weight_apply]

private theorem algHom_homogeneous_of_linear {ι₁ ι₂ : Type}
    (φ : MvPolynomial ι₁ K →ₐ[K] MvPolynomial ι₂ K)
    (hX : ∀ k : ι₁, (φ (X k)).IsHomogeneous 1) (q : ℕ) {f : MvPolynomial ι₁ K}
    (hf : f ∈ homogeneousSubmodule ι₁ K q) :
    φ f ∈ homogeneousSubmodule ι₂ K q := by
  change (φ f).IsHomogeneous q
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : m.sum (fun _ n => n) = q := by
    rw [← weight_one_eq_sum]; exact hf (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, C_eq_algebraMap, AlgHom.commutes, ← C_eq_algebraMap,
    map_finsuppProd]
  simp_rw [map_pow]
  have hprod : (m.prod fun k n => (φ (X k)) ^ n).IsHomogeneous (m.sum fun _ n => n) := by
    rw [Finsupp.prod, Finsupp.sum]
    classical
    induction m.support using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using isHomogeneous_one ι₂ K
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      have hkp : ((φ (X k)) ^ m k).IsHomogeneous (m k) := by
        simpa only [one_mul] using (hX k).pow (m k)
      exact hkp.mul ih
  rw [hdeg] at hprod
  simpa only [zero_add] using (isHomogeneous_C ι₂ (f.coeff m)).mul hprod

theorem resQ_homogeneous {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) {q : ℕ}
    {f : subQ (K := K) F S₂} (hf : f ∈ homogeneousSubmodule (SubIndex F S₂) K q) :
    resQ F hsub f ∈ homogeneousSubmodule (SubIndex F S₁) K q :=
  algHom_homogeneous_of_linear (resQ F hsub) (fun k => by
    cases k with
    | inl i => rw [resQ_hVar]; exact isHomogeneous_X K _
    | inr a =>
      by_cases ha : a.val ∈ S₁
      · rw [resQ_cVar_mem hsub a.property ha]; exact isHomogeneous_X K _
      · rw [resQ_cVar_not_mem hsub a.property ha]; exact isHomogeneous_zero _ K 1) q hf

theorem inclQ_homogeneous {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) {q : ℕ}
    {f : subQ (K := K) F S₁} (hf : f ∈ homogeneousSubmodule (SubIndex F S₁) K q) :
    inclQ F hsub f ∈ homogeneousSubmodule (SubIndex F S₂) K q :=
  algHom_homogeneous_of_linear (inclQ F hsub) (fun k => by
    cases k with
    | inl i => rw [inclQ_hVar]; exact isHomogeneous_X K _
    | inr a => rw [inclQ_cVar]; exact isHomogeneous_X K _) q hf

/-- **PBW-free naturality of `Restricted.D` under linear substitution**:
given any two `Restricted` models `P₁, P₂`, a nonunital algebra hom `Φ : V₁ →ₙₐ[K] V₂`,
and a linear map `ψ : W₁ →ₗ[K] W₂` intertwining `incl`, the polynomial pullback
`Bar.substitute c` along the matrix `c i j = P₂.basis.repr (ψ (P₁.basis i)) j` is a chain map. -/
theorem restricted_substitute_d [CharP K 2] {W₁ W₂ V₁ V₂ ι₁ ι₂ : Type}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [NonUnitalRing V₁] [Module K V₁] [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalRing V₂] [Module K V₂] [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    [Fintype ι₁] [Fintype ι₂]
    (P₁ : Restricted K W₁ V₁ ι₁) (P₂ : Restricted K W₂ V₂ ι₂)
    (Φ : V₁ →ₙₐ[K] V₂) (ψ : W₁ →ₗ[K] W₂)
    (hcomm : ∀ x : W₁, Φ (P₁.incl x) = P₂.incl (ψ x))
    (p : MvPolynomial ι₂ K) :
    let c : ι₁ → ι₂ → K := fun i j => P₂.basis.repr (ψ (P₁.basis i)) j
    P₁.D.d (Bar.substitute c p) = Bar.substitute c (P₂.D.d p) := by
  intro c
  have hΦv (i : ι₁) : Φ (P₁.v i) = ∑ j, c i j • P₂.v j := by
    rw [Restricted.v, hcomm, ← P₂.expand]
  let Φlin : V₁ →ₗ[K] V₂ :=
    { toFun := Φ
      map_add' := map_add Φ
      map_smul' := fun r x => map_smul Φ r x }
  have hgen (k : ι₂) : P₁.D.d (Bar.substitute c (X k)) = Bar.substitute c (P₂.D.d (X k)) := by
    let f : V₁ →ₗ[K] K := (P₂.coord k).comp Φlin
    have hL : P₁.D.d (Bar.substitute c (X k)) = P₁.quad f := by
      rw [Bar.substitute_X]
      change P₁.der (∑ i, X i * C (c i k)) = P₁.quad f
      rw [map_sum, ← P₁.compatible f]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [P₁.der_mul, P₁.der_C, mul_zero, zero_add]
      have hfv : f (P₁.v i) = c i k := by
        change P₂.coord k (Φ (P₁.incl (P₁.basis i))) = _
        rw [hcomm]
        change P₂.basis.coord k (P₂.proj (P₂.incl (ψ (P₁.basis i)))) = _
        rw [P₂.proj_incl, Module.Basis.coord_apply]
      rw [hfv, mul_comm]
    have hR : Bar.substitute c (P₂.D.d (X k)) = P₁.quad f := by
      change Bar.substitute c (P₂.der (X k)) = _
      rw [P₂.der_X, Restricted.quad, Restricted.quad, map_sum]
      simp only [map_sum, map_mul, Bar.substitute_X, Bar.substitute_C]
      have hre : ∀ a b : ι₂,
          (∑ i, X i * C (c i a)) * (∑ j, X j * C (c j b)) * C (P₂.coord k (P₂.v a * P₂.v b)) =
          ∑ i, ∑ j, X i * X j * C (c i a * c j b * P₂.coord k (P₂.v a * P₂.v b)) := fun a b => by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul]; ring
      simp_rw [hre]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hff : f (P₁.v i * P₁.v j) =
          ∑ b : ι₂, ∑ a : ι₂, c i a * c j b * P₂.coord k (P₂.v a * P₂.v b) := by
        change P₂.coord k (Φ (P₁.v i * P₁.v j)) = _
        rw [map_mul, hΦv i, hΦv j, Finset.sum_mul, map_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc]
      rw [hff, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_sum, Finset.mul_sum]
    exact hL.trans hR.symm
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [Bar.substitute_C]
    change P₁.der (C a) = Bar.substitute c (P₂.der (C a))
    rw [P₁.der_C, P₂.der_C, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul_X x k hx =>
    rw [map_mul, P₁.D.product, P₂.D.product, map_add, map_mul, map_mul, hx, hgen k]

/-- Change-of-basis `AlgEquiv` between two `Restricted` models linked by an isomorphism `ψ : W₁ ≃ₗ[K] W₂`. -/
def restrictedEquivQ {W₁ W₂ V₁ V₂ ι₁ ι₂ : Type}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [NonUnitalRing V₁] [Module K V₁] [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalRing V₂] [Module K V₂] [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    [Fintype ι₁] [Fintype ι₂]
    (P₁ : Restricted K W₁ V₁ ι₁) (P₂ : Restricted K W₂ V₂ ι₂)
    (ψ : W₁ ≃ₗ[K] W₂) :
    MvPolynomial ι₂ K ≃ₐ[K] MvPolynomial ι₁ K :=
  let c : ι₁ → ι₂ → K := fun i j => P₂.basis.repr (ψ (P₁.basis i)) j
  let cInv : ι₂ → ι₁ → K := fun j i => P₁.basis.repr (ψ.symm (P₂.basis j)) i
  AlgEquiv.ofAlgHom (Bar.substitute c) (Bar.substitute cInv)
    (by
      classical
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply, Bar.substitute_X, map_sum]
      simp only [map_mul, Bar.substitute_X, Bar.substitute_C, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ k : ι₁, X k * C (∑ j : ι₂, c k j * cInv j i)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      · have hid : ∀ k : ι₁, ∑ j : ι₂, c k j * cInv j i = if k = i then 1 else 0 := by
          intro k
          have h1 := congrArg (fun v => P₁.basis.repr (ψ.symm v) i)
            (P₂.basis.sum_repr (ψ (P₁.basis k)))
          rw [LinearEquiv.symm_apply_apply, map_sum, map_sum, Finsupp.finsetSum_apply] at h1
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
          have h2 : P₁.basis.repr (P₁.basis k) i = if k = i then 1 else 0 := by
            rw [Module.Basis.repr_self, Finsupp.single_apply]
          exact h1.trans h2
        simp_rw [hid]
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp
        · intro k _ hki; simp [hki])
    (by
      classical
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, AlgHom.id_apply, Bar.substitute_X, map_sum]
      simp only [map_mul, Bar.substitute_X, Bar.substitute_C, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ l : ι₂, X l * C (∑ i : ι₁, cInv l i * c i j)
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      · have hid : ∀ l : ι₂, ∑ i : ι₁, cInv l i * c i j = if l = j then 1 else 0 := by
          intro l
          have h1 := congrArg (fun v => P₂.basis.repr (ψ v) j)
            (P₁.basis.sum_repr (ψ.symm (P₂.basis l)))
          rw [LinearEquiv.apply_symm_apply, map_sum, map_sum, Finsupp.finsetSum_apply] at h1
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
          have h2 : P₂.basis.repr (P₂.basis l) j = if l = j then 1 else 0 := by
            rw [Module.Basis.repr_self, Finsupp.single_apply]
          exact h1.trans h2
        simp_rw [hid]
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp
        · intro l _ hlj; simp [hlj])

theorem restrictedEquivQ_X {W₁ W₂ V₁ V₂ ι₁ ι₂ : Type}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [NonUnitalRing V₁] [Module K V₁] [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalRing V₂] [Module K V₂] [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    [Fintype ι₁] [Fintype ι₂]
    (P₁ : Restricted K W₁ V₁ ι₁) (P₂ : Restricted K W₂ V₂ ι₂)
    (ψ : W₁ ≃ₗ[K] W₂) (j : ι₂) :
    restrictedEquivQ P₁ P₂ ψ (X j) = ∑ i : ι₁, X i * C (P₂.basis.repr (ψ (P₁.basis i)) j) :=
  Bar.substitute_X _ _

theorem restrictedEquivQ_C {W₁ W₂ V₁ V₂ ι₁ ι₂ : Type}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [NonUnitalRing V₁] [Module K V₁] [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalRing V₂] [Module K V₂] [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    [Fintype ι₁] [Fintype ι₂]
    (P₁ : Restricted K W₁ V₁ ι₁) (P₂ : Restricted K W₂ V₂ ι₂)
    (ψ : W₁ ≃ₗ[K] W₂) (a : K) :
    restrictedEquivQ P₁ P₂ ψ (C a) = C a :=
  Bar.substitute_C _ _

theorem restrictedEquivQ_homogeneous {W₁ W₂ V₁ V₂ ι₁ ι₂ : Type}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [NonUnitalRing V₁] [Module K V₁] [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalRing V₂] [Module K V₂] [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    [Fintype ι₁] [Fintype ι₂]
    (P₁ : Restricted K W₁ V₁ ι₁) (P₂ : Restricted K W₂ V₂ ι₂)
    (ψ : W₁ ≃ₗ[K] W₂) (q : ℕ) {f : MvPolynomial ι₂ K}
    (hf : f ∈ homogeneousSubmodule ι₂ K q) :
    restrictedEquivQ P₁ P₂ ψ f ∈ homogeneousSubmodule ι₁ K q :=
  algHom_homogeneous_of_linear (restrictedEquivQ P₁ P₂ ψ).toAlgHom (fun k => by
    rw [AlgEquiv.coe_toAlgHom, restrictedEquivQ_X]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa only [add_zero] using (isHomogeneous_X K i).mul (isHomogeneous_C ι₁ _)) q hf

/-- Induced graded cohomology isomorphism `P₂.D.H ≃ₐ[K] P₁.D.H` from `restrictedEquivQ`. -/
def restrictedEquivH [CharP K 2] {W₁ W₂ V₁ V₂ ι₁ ι₂ : Type}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [NonUnitalRing V₁] [Module K V₁] [IsScalarTower K V₁ V₁] [SMulCommClass K V₁ V₁]
    [NonUnitalRing V₂] [Module K V₂] [IsScalarTower K V₂ V₂] [SMulCommClass K V₂ V₂]
    [Fintype ι₁] [Fintype ι₂]
    (P₁ : Restricted K W₁ V₁ ι₁) (P₂ : Restricted K W₂ V₂ ι₂)
    (Φ : V₁ →ₙₐ[K] V₂) (ΦInv : V₂ →ₙₐ[K] V₁) (ψ : W₁ ≃ₗ[K] W₂)
    (hcomm : ∀ x : W₁, Φ (P₁.incl x) = P₂.incl (ψ x))
    (hcommInv : ∀ y : W₂, ΦInv (P₂.incl y) = P₁.incl (ψ.symm y)) :
    P₂.D.H ≃ₐ[K] P₁.D.H :=
  let eQ := restrictedEquivQ P₁ P₂ ψ
  let hd : ∀ p, P₁.D.d (eQ p) = eQ (P₂.D.d p) :=
    restricted_substitute_d P₁ P₂ Φ ψ.toLinearMap hcomm
  let hdInv : ∀ p, P₂.D.d (eQ.symm p) = eQ.symm (P₁.D.d p) :=
    restricted_substitute_d P₂ P₁ ΦInv ψ.symm.toLinearMap hcommInv
  AlgEquiv.ofAlgHom (P₂.D.map P₁.D eQ.toAlgHom hd) (P₁.D.map P₂.D eQ.symm.toAlgHom hdInv)
    (by
      apply AlgHom.ext; intro x
      obtain ⟨z, rfl⟩ := P₁.D.cls_surjective x
      change P₁.D.cls ⟨eQ (eQ.symm z.val), _⟩ = P₁.D.cls z
      exact congrArg P₁.D.cls (Subtype.ext (eQ.apply_symm_apply z.val)))
    (by
      apply AlgHom.ext; intro x
      obtain ⟨z, rfl⟩ := P₂.D.cls_surjective x
      change P₂.D.cls ⟨eQ.symm (eQ z.val), _⟩ = P₂.D.cls z
      exact congrArg P₂.D.cls (Subtype.ext (eQ.symm_apply_apply z.val)))

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

/-- `resQ` is a chain map between `subD S₂` and `subD S₁` for closed root subsets `S₁ ⊆ S₂`. -/
theorem resQ_d (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S₁ S₂ : Finset F.P} (hS₁ : IsClosedRootSet d S₁) (hS₂ : IsClosedRootSet d S₂)
    (hsub : S₁ ⊆ S₂) (f : subQ (K := K) F S₂) :
    (subD p h ht hS₁).d (resQ F hsub f) = resQ F hsub ((subD p h ht hS₂).d f) := by
  classical
  let ψ : subLie p hS₁.subset →ₗ[K] subLie p hS₂.subset :=
    Submodule.inclusion (subLie_mono p hS₂.subset hsub)
  let c : SubIndex F S₁ → SubIndex F S₂ → K :=
    fun i j => (subModel p h ht hS₂).basis.repr (ψ ((subModel p h ht hS₁).basis i)) j
  have hres_eq : resQ (K := K) F hsub = Bar.substitute c := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [Bar.substitute_X]
    have hc_apply (i : SubIndex F S₁) :
        ψ ((subModel p h ht hS₁).basis i) =
          (subModel p h ht hS₂).basis (match i with
            | Sum.inl idx => Sum.inl idx
            | Sum.inr a => Sum.inr ⟨a.val, hsub a.property⟩) := by
      apply Subtype.ext
      cases i with
      | inl idx =>
        change ((subBasis p h hS₁.subset (Sum.inl idx)) : G.lie) =
          (subBasis p h hS₂.subset (Sum.inl idx) : G.lie)
        simp [subBasis_apply, subFrame]
      | inr a =>
        change ((subBasis p h hS₁.subset (Sum.inr a)) : G.lie) =
          (subBasis p h hS₂.subset (Sum.inr ⟨a.val, hsub a.property⟩) : G.lie)
        simp [subBasis_apply, subFrame]
    cases k with
    | inl j =>
      rw [resQ_hVar, Finset.sum_eq_single_of_mem (Sum.inl j) (Finset.mem_univ _)]
      · dsimp only [c]
        rw [hc_apply (Sum.inl j), Module.Basis.repr_self, Finsupp.single_eq_same, map_one, mul_one]
      · intro i _ hij
        dsimp only [c]
        rw [hc_apply i, Module.Basis.repr_self, Finsupp.single_eq_of_ne, map_zero, mul_zero]
        cases i with
        | inl j' => exact fun he => hij (congrArg Sum.inl (Sum.inl.inj he.symm))
        | inr _ => simp
    | inr a =>
      by_cases ha₁ : a.val ∈ S₁
      · rw [resQ_cVar_mem hsub a.property ha₁,
          Finset.sum_eq_single_of_mem (Sum.inr ⟨a.val, ha₁⟩) (Finset.mem_univ _)]
        · dsimp only [c]
          rw [hc_apply (Sum.inr ⟨a.val, ha₁⟩), Module.Basis.repr_self, Finsupp.single_eq_same,
            map_one, mul_one]
        · intro i _ hia
          dsimp only [c]
          rw [hc_apply i, Module.Basis.repr_self, Finsupp.single_eq_of_ne, map_zero, mul_zero]
          cases i with
          | inl _ => simp
          | inr b' =>
            dsimp only
            intro he
            have hval : b'.val = a.val := congrArg Subtype.val (Sum.inr.inj he.symm)
            exact hia (congrArg Sum.inr (Subtype.ext hval))
      · rw [resQ_cVar_not_mem hsub a.property ha₁]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [c]
        rw [hc_apply i, Module.Basis.repr_self, Finsupp.single_eq_of_ne, map_zero, mul_zero]
        cases i with
        | inl _ => simp
        | inr b' =>
          dsimp only
          intro he
          have hb : a.val = b'.val := congrArg Subtype.val (Sum.inr.inj he)
          exact ha₁ (hb ▸ b'.property)
  rw [hres_eq]
  exact restricted_substitute_d (subModel p h ht hS₁) (subModel p h ht hS₂)
    (NonUnitalAlgHom.id K G.Aug) ψ (fun _ => rfl) f

/-- Induced graded algebra restriction map on polynomial cohomology `(subD S₂).H →ₐ[K] (subD S₁).H`. -/
def resH (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S₁ S₂ : Finset F.P} (hS₁ : IsClosedRootSet d S₁) (hS₂ : IsClosedRootSet d S₂)
    (hsub : S₁ ⊆ S₂) :
    (subD p h ht hS₂).H →ₐ[K] (subD p h ht hS₁).H :=
  (subD p h ht hS₂).map (subD p h ht hS₁) (resQ F hsub) (resQ_d p h ht hS₁ hS₂ hsub)

theorem resH_comp (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S₁ S₂ S₃ : Finset F.P} (hS₁ : IsClosedRootSet d S₁) (hS₂ : IsClosedRootSet d S₂)
    (hS₃ : IsClosedRootSet d S₃) (h12 : S₁ ⊆ S₂) (h23 : S₂ ⊆ S₃)
    (x : (subD p h ht hS₃).H) :
    resH p h ht hS₁ hS₂ h12 (resH p h ht hS₂ hS₃ h23 x) =
      resH p h ht hS₁ hS₃ (h12.trans h23) x := by
  obtain ⟨z, rfl⟩ := (subD p h ht hS₃).cls_surjective x
  change (subD p h ht hS₁).cls ⟨resQ F h12 (resQ F h23 z.val), _⟩ =
    (subD p h ht hS₁).cls ⟨resQ F (h12.trans h23) z.val, _⟩
  exact congrArg (subD p h ht hS₁).cls (Subtype.ext (resQ_comp h12 h23 z.val))

/-- Full-group polynomial coordinate equivalence `G.Q ≃ₐ[K] subQ F Φ`. -/
def fullModelEquivQ (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) :
    G.Q ≃ₐ[K] subQ (K := K) F d.signedRoots :=
  restrictedEquivQ (subModel p h ht (signedRoots_isClosedRootSet d)) G.model
    (LinearEquiv.ofTop _ (subLie_signedRoots_eq_top p h ht))

/-- Full-group cohomology equivalence `G.FirstExt ≃ₐ[K] (subD Φ).H`. -/
def fullModelEquivH (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) :
    G.FirstExt ≃ₐ[K] (subD p h ht (signedRoots_isClosedRootSet d)).H :=
  G.barExt.symm.trans <| G.comparison.trans <|
    restrictedEquivH (subModel p h ht (signedRoots_isClosedRootSet d)) G.model
      (NonUnitalAlgHom.id K G.Aug) (NonUnitalAlgHom.id K G.Aug)
      (LinearEquiv.ofTop _ (subLie_signedRoots_eq_top p h ht))
      (fun _ => rfl) (fun _ => rfl)

/-- **Group-level `FirstExt` bridge**: for ANY finite-type subgroup scheme `ι : P.Hom G` whose
differential `ι.tangent : P.lie →ₗ[K] G.lie` is injective with range `subLie p S`, we obtain
exact degree-preserving `K`-algebra isomorphisms `G.FirstExt ≃ₐ[K] (subD Φ).H` and
`P.FirstExt ≃ₐ[K] (subD S).H` intertwining `ι.pullExt` with `resH`. -/
theorem subgroup_pullExt_bridge {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} (ι : P.Hom G)
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S)
    (hinj : Function.Injective ι.tangent)
    (hrange : LinearMap.range ι.tangent = subLie p hS.subset) :
    ∃ (eP : P.FirstExt ≃ₐ[K] (subD p h ht hS).H),
      (∀ q x, x ∈ G.FirstExtq q ↔
        fullModelEquivH p h ht x ∈
          (subD p h ht (signedRoots_isClosedRootSet d)).piece
            (homogeneousSubmodule (SubIndex F d.signedRoots) K q)) ∧
      (∀ q x, x ∈ P.FirstExtq q ↔
        eP x ∈ (subD p h ht hS).piece (homogeneousSubmodule (SubIndex F S) K q)) ∧
      (∀ x : G.FirstExt,
        eP (ι.pullExt x) =
          resH p h ht hS (signedRoots_isClosedRootSet d) hS.subset (fullModelEquivH p h ht x)) := by
  let ψP_inv : P.lie ≃ₗ[K] subLie p hS.subset :=
    (LinearEquiv.ofInjective ι.tangent hinj).trans (LinearEquiv.ofEq _ _ hrange)
  let ψP : subLie p hS.subset ≃ₗ[K] P.lie := ψP_inv.symm
  have hP_comm : ∀ x : P.lie,
      ι.augMap (P.model.incl x) = (subModel p h ht hS).incl (ψP_inv x) := by
    intro x
    change ι.augMap (P.generator x) = G.generator (ι.tangent x)
    exact ι.augMap_generator x
  let ePQ_inv := restrictedEquivQ P.model (subModel p h ht hS) ψP_inv
  have hd_inv : ∀ q, P.polyD.d (ePQ_inv q) = ePQ_inv ((subD p h ht hS).d q) :=
    restricted_substitute_d P.model (subModel p h ht hS) ι.augMap ψP_inv.toLinearMap hP_comm
  have hd_fwd : ∀ q, (subD p h ht hS).d (ePQ_inv.symm q) = ePQ_inv.symm (P.polyD.d q) := by
    intro q
    apply ePQ_inv.injective
    rw [ePQ_inv.apply_symm_apply, ← hd_inv, ePQ_inv.apply_symm_apply]
  let eH_poly : P.polyD.H ≃ₐ[K] (subD p h ht hS).H :=
    AlgEquiv.ofAlgHom (P.polyD.map (subD p h ht hS) ePQ_inv.symm.toAlgHom hd_fwd)
      ((subD p h ht hS).map P.polyD ePQ_inv.toAlgHom hd_inv)
      (by
        apply AlgHom.ext; intro x
        obtain ⟨z, rfl⟩ := (subD p h ht hS).cls_surjective x
        change (subD p h ht hS).cls ⟨ePQ_inv.symm (ePQ_inv z.val), _⟩ = _
        exact congrArg (subD p h ht hS).cls (Subtype.ext (ePQ_inv.symm_apply_apply z.val)))
      (by
        apply AlgHom.ext; intro x
        obtain ⟨z, rfl⟩ := P.polyD.cls_surjective x
        change P.polyD.cls ⟨ePQ_inv (ePQ_inv.symm z.val), _⟩ = _
        exact congrArg P.polyD.cls (Subtype.ext (ePQ_inv.apply_symm_apply z.val)))
  let eP : P.FirstExt ≃ₐ[K] (subD p h ht hS).H := P.barExt.symm.trans (P.comparison.trans eH_poly)
  have hsqQ : ∀ f : G.Q,
      ePQ_inv (resQ F hS.subset (fullModelEquivQ p h ht f)) = ι.pullQ f := by
    have hcomp :
        (ePQ_inv.toAlgHom.comp ((resQ F hS.subset).comp (fullModelEquivQ p h ht).toAlgHom)) =
          ι.pullQ := by
      apply MvPolynomial.algHom_ext
      intro k
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
        ι.pullQ_X, fullModelEquivQ, restrictedEquivQ_X, map_sum, map_sum]
      let coeffP (j : P.Index) (m : SubIndex F d.signedRoots) : K :=
        match m with
        | Sum.inl idx => (subBasis p h hS.subset).repr (ψP_inv (P.lieBasis j)) (Sum.inl idx)
        | Sum.inr a =>
            if ha : a.val ∈ S then
              (subBasis p h hS.subset).repr (ψP_inv (P.lieBasis j)) (Sum.inr ⟨a.val, ha⟩)
            else 0
      have hterm (m : SubIndex F d.signedRoots) :
          ePQ_inv (resQ F hS.subset (X m)) = ∑ j : P.Index, X j * C (coeffP j m) := by
        cases m with
        | inl idx =>
          rw [resQ_hVar]
          exact restrictedEquivQ_X P.model (subModel p h ht hS) ψP_inv (Sum.inl idx)
        | inr a =>
          by_cases ha : a.val ∈ S
          · rw [resQ_cVar_mem hS.subset a.property ha]
            rw [restrictedEquivQ_X P.model (subModel p h ht hS) ψP_inv (Sum.inr ⟨a.val, ha⟩)]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [coeffP]
            rw [dite_eq_left ha]; rfl
          · rw [resQ_cVar_not_mem hS.subset a.property ha, map_zero]
            symm
            refine Finset.sum_eq_zero fun j _ => ?_
            dsimp only [coeffP]
            rw [dite_eq_right ha, map_zero, mul_zero]
      have hresC (a : K) : ePQ_inv (resQ F hS.subset (C a)) = C a := by
        rw [C_eq_algebraMap, AlgHom.commutes, ← C_eq_algebraMap, restrictedEquivQ_C]
      have hterm2 (m : SubIndex F d.signedRoots) :
          ePQ_inv (resQ F hS.subset (X m * C (G.model.basis.repr
              ((LinearEquiv.ofTop _ (subLie_signedRoots_eq_top p h ht))
                ((subModel p h ht (signedRoots_isClosedRootSet d)).basis m)) k))) =
            ∑ j : P.Index, X j * C (coeffP j m *
              G.lieBasis.repr ((subBasis p h (Finset.Subset.refl d.signedRoots) m : G.lie)) k) := by
        rw [map_mul, map_mul, hterm m, hresC, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← map_mul]; rfl
      trans ∑ m : SubIndex F d.signedRoots, ∑ j : P.Index, X j * C (coeffP j m *
          G.lieBasis.repr ((subBasis p h (Finset.Subset.refl d.signedRoots) m : G.lie)) k)
      · exact Finset.sum_congr rfl fun m _ => hterm2 m
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hscal :
          ∑ m : SubIndex F d.signedRoots,
            coeffP j m *
              G.lieBasis.repr ((subBasis p h (Finset.Subset.refl d.signedRoots) m : G.lie)) k =
          ι.matrix j k := by
        have hv : ι.tangent (P.lieBasis j) =
            ∑ m : SubIndex F S,
              (subBasis p h hS.subset).repr (ψP_inv (P.lieBasis j)) m • (subBasis p h hS.subset m : G.lie) := by
          have h1 := (subBasis p h hS.subset).sum_repr (ψP_inv (P.lieBasis j))
          have h2 := congrArg Subtype.val h1
          rw [Submodule.coe_sum] at h2
          have hval : (ψP_inv (P.lieBasis j) : G.lie) = ι.tangent (P.lieBasis j) := by
            simp [ψP_inv]
          rw [hval] at h2
          simpa only [SetLike.val_smul] using h2.symm
        have hrepr := congrArg (fun v => G.lieBasis.repr v k) hv
        rw [map_sum, Finsupp.finsetSum_apply] at hrepr
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hrepr
        change _ = G.lieBasis.repr (ι.tangent (P.lieBasis j)) k
        rw [hrepr, Fintype.sum_sum_type, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun idx _ => ?_
          dsimp only [coeffP]
          rw [subBasis_apply, subBasis_apply]; rfl
        · refine (Finset.sum_bij_ne_zero
            (fun (a : ↥S) _ _ => (⟨a.val, hS.subset a.property⟩ : ↥d.signedRoots))
            (fun _ _ _ => Finset.mem_univ _)
            (fun _ _ _ _ _ _ he => Subtype.ext (Subtype.mk.inj he)) ?_ ?_).symm
          · intro a _ hne
            by_cases ha : a.val ∈ S
            · refine ⟨⟨a.val, ha⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
              dsimp only [coeffP] at hne
              rw [dite_eq_left ha] at hne
              simpa only [subBasis_apply, subFrame] using hne
            · exfalso
              dsimp only [coeffP] at hne
              rw [dite_eq_right ha, zero_mul] at hne
              exact hne rfl
          · intro a _ _
            dsimp only [coeffP]
            rw [dite_eq_left a.property, subBasis_apply, subBasis_apply]; rfl
      rw [← hscal, map_sum, Finset.mul_sum]
    exact fun f => AlgHom.congr_fun hcomp f
  have hfull_d : ∀ f : G.Q,
      (subD p h ht (signedRoots_isClosedRootSet d)).d (fullModelEquivQ p h ht f) =
        fullModelEquivQ p h ht (G.polyD.d f) :=
    restricted_substitute_d (subModel p h ht (signedRoots_isClosedRootSet d)) G.model
      (NonUnitalAlgHom.id K G.Aug)
      (LinearEquiv.ofTop _ (subLie_signedRoots_eq_top p h ht)).toLinearMap (fun _ => rfl)
  have hfull_d_inv : ∀ f : subQ (K := K) F d.signedRoots,
      G.polyD.d ((fullModelEquivQ p h ht).symm f) =
        (fullModelEquivQ p h ht).symm ((subD p h ht (signedRoots_isClosedRootSet d)).d f) :=
    restricted_substitute_d G.model (subModel p h ht (signedRoots_isClosedRootSet d))
      (NonUnitalAlgHom.id K G.Aug)
      (LinearEquiv.ofTop _ (subLie_signedRoots_eq_top p h ht)).symm.toLinearMap (fun _ => rfl)
  refine ⟨eP, ?_, ?_, ?_⟩
  · intro q x
    rw [show x ∈ G.FirstExtq q ↔ G.barExt.symm x ∈ G.Hq q from by
      rw [← G.barExt_degree q]
      exact ⟨fun ⟨y, hy, he⟩ => by simpa [← he] using hy,
        fun hy => ⟨G.barExt.symm x, hy, G.barExt.apply_symm_apply x⟩⟩]
    rw [← G.comparison_mem_iff q (G.barExt.symm x)]
    change G.comparison (G.barExt.symm x) ∈ _ ↔
      restrictedEquivH (subModel p h ht (signedRoots_isClosedRootSet d)) G.model
        (NonUnitalAlgHom.id K G.Aug) (NonUnitalAlgHom.id K G.Aug)
        (LinearEquiv.ofTop _ (subLie_signedRoots_eq_top p h ht))
        (fun _ => rfl) (fun _ => rfl) (G.comparison (G.barExt.symm x)) ∈ _
    constructor
    · intro hx
      obtain ⟨z, hz, he⟩ := G.polyD.mem_piece.mp hx
      rw [← he]
      refine (subD p h ht (signedRoots_isClosedRootSet d)).mem_piece.mpr
        ⟨⟨fullModelEquivQ p h ht z.val, ?_⟩, restrictedEquivQ_homogeneous _ _ _ q hz, rfl⟩
      change (subD p h ht (signedRoots_isClosedRootSet d)).d (fullModelEquivQ p h ht z.val) = 0
      rw [hfull_d, G.polyD.d_cycle z, map_zero]
    · intro hx
      obtain ⟨z, hz, he⟩ := (subD p h ht (signedRoots_isClosedRootSet d)).mem_piece.mp hx
      have he' : G.comparison (G.barExt.symm x) =
          (restrictedEquivH (subModel p h ht (signedRoots_isClosedRootSet d)) G.model
            (NonUnitalAlgHom.id K G.Aug) (NonUnitalAlgHom.id K G.Aug)
            (LinearEquiv.ofTop _ (subLie_signedRoots_eq_top p h ht))
            (fun _ => rfl) (fun _ => rfl)).symm
            ((subD p h ht (signedRoots_isClosedRootSet d)).cls z) := by
        rw [he, AlgEquiv.symm_apply_apply]
      rw [he']
      refine G.polyD.mem_piece.mpr
        ⟨⟨(fullModelEquivQ p h ht).symm z.val, ?_⟩,
          restrictedEquivQ_homogeneous G.model _ _ q hz, rfl⟩
      change G.polyD.d ((fullModelEquivQ p h ht).symm z.val) = 0
      rw [hfull_d_inv, (subD p h ht (signedRoots_isClosedRootSet d)).d_cycle z, map_zero]
  · intro q x
    rw [show x ∈ P.FirstExtq q ↔ P.barExt.symm x ∈ P.Hq q from by
      rw [← P.barExt_degree q]
      exact ⟨fun ⟨y, hy, he⟩ => by simpa [← he] using hy,
        fun hy => ⟨P.barExt.symm x, hy, P.barExt.apply_symm_apply x⟩⟩]
    rw [← P.comparison_mem_iff q (P.barExt.symm x)]
    change P.comparison (P.barExt.symm x) ∈ _ ↔ eH_poly (P.comparison (P.barExt.symm x)) ∈ _
    constructor
    · intro hx
      obtain ⟨z, hz, he⟩ := P.polyD.mem_piece.mp hx
      rw [← he]
      refine (subD p h ht hS).mem_piece.mpr
        ⟨⟨ePQ_inv.symm z.val, by
            change (subD p h ht hS).d (ePQ_inv.symm z.val) = 0
            rw [hd_fwd, P.polyD.d_cycle z, map_zero]⟩,
          restrictedEquivQ_homogeneous (subModel p h ht hS) P.model ψP q hz, rfl⟩
    · intro hx
      obtain ⟨z, hz, he⟩ := (subD p h ht hS).mem_piece.mp hx
      have he' : P.comparison (P.barExt.symm x) = eH_poly.symm ((subD p h ht hS).cls z) := by
        rw [he, AlgEquiv.symm_apply_apply]
      rw [he']
      refine P.polyD.mem_piece.mpr
        ⟨⟨ePQ_inv z.val, by
            change P.polyD.d (ePQ_inv z.val) = 0
            rw [hd_inv, (subD p h ht hS).d_cycle z, map_zero]⟩,
          restrictedEquivQ_homogeneous P.model (subModel p h ht hS) ψP_inv q hz, rfl⟩
  · intro x
    obtain ⟨y, rfl⟩ := G.barExt.surjective x
    rw [ι.pullExt_barExt]
    dsimp only [eP, fullModelEquivH, AlgEquiv.trans_apply]
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, ι.comparison_natural]
    obtain ⟨z, hz⟩ := G.polyD.cls_surjective (G.comparison y)
    rw [← hz]
    apply eH_poly.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    change P.polyD.cls ⟨ι.pullQ z.val, _⟩ =
      P.polyD.cls ⟨ePQ_inv (resQ F hS.subset (fullModelEquivQ p h ht z.val)), _⟩
    exact congrArg P.polyD.cls (Subtype.ext (hsqQ z.val).symm)

end RestrictionAndBridge

/-! ### Section 4: Weight Grading and Toral Homotopy (`H^q(Q(S))_μ = 0` for `μ ∉ 2P`) -/

section WeightAndToralHomotopy

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

private theorem coeff_zero' {ι : Type*} (m : ι →₀ ℕ) : (0 : MvPolynomial ι K).coeff m = 0 := by
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private theorem coeff_add' {ι : Type*} (f g : MvPolynomial ι K) (m : ι →₀ ℕ) :
    (f + g).coeff m = f.coeff m + g.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- Weight attached to a single generator index `k : SubIndex F S`: `0` on `h_i`, `a` on `c_a`. -/
def idxWeight (S : Finset F.P) : SubIndex F S → F.P
  | Sum.inl _ => 0
  | Sum.inr a => a.val

/-- Torus weight of a monomial `∏_i h_i^{m_i} ∏_{a ∈ S} c_a^{n_a}`: `∑_{a ∈ S} n_a • a`. -/
def monomialWeight (S : Finset F.P) (m : SubIndex F S →₀ ℕ) : F.P :=
  ∑ a : ↥S, (m (Sum.inr a) : ℤ) • a.val

theorem monomialWeight_zero (S : Finset F.P) : monomialWeight S 0 = 0 := by
  simp [monomialWeight]

theorem monomialWeight_add (S : Finset F.P) (m₁ m₂ : SubIndex F S →₀ ℕ) :
    monomialWeight S (m₁ + m₂) = monomialWeight S m₁ + monomialWeight S m₂ := by
  simp only [monomialWeight, Finsupp.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib]

theorem monomialWeight_single_inl (S : Finset F.P) (i : Fin F.rank) (n : ℕ) :
    monomialWeight S (Finsupp.single (Sum.inl i) n) = 0 := by
  simp [monomialWeight]

theorem monomialWeight_single_inr (S : Finset F.P) (a : ↥S) (n : ℕ) :
    monomialWeight S (Finsupp.single (Sum.inr a) n) = (n : ℤ) • a.val := by
  simp only [monomialWeight]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Finsupp.single_eq_same]
  · intro b _ hba
    rw [Finsupp.single_eq_of_ne (fun h => hba (Sum.inr.inj h)), Nat.cast_zero, zero_smul]

theorem monomialWeight_eq_sum_support (S : Finset F.P) (m : SubIndex F S →₀ ℕ) :
    monomialWeight S m = ∑ k ∈ m.support, (m k : ℤ) • idxWeight S k := by
  unfold monomialWeight
  rw [← Finset.sum_subset (Finset.subset_univ (m.support.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)))
    (fun a _ ha => by
      have : m (Sum.inr a) = 0 := by
        by_contra hne
        exact ha (Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr hne))
      rw [this, Nat.cast_zero, zero_smul])]
  rw [← Finset.sum_filter_add_sum_filter_not (s := m.support) (p := fun k => k.isLeft = true)]
  have hl : ∑ k ∈ m.support.filter (fun k => k.isLeft = true), (m k : ℤ) • idxWeight S k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    cases k with
    | inl _ => simp [idxWeight]
    | inr _ => simp at hk
  rw [hl, zero_add]
  refine Finset.sum_bij (fun a _ => Sum.inr a)
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp ha, by simp⟩)
    (fun _ _ _ _ he => Sum.inr.inj he) ?_ (fun _ _ => rfl)
  intro k hk
  obtain ⟨hkm, hnl⟩ := Finset.mem_filter.mp hk
  cases k with
  | inl _ => simp at hnl
  | inr a => exact ⟨a, Finset.mem_preimage.mpr hkm, rfl⟩

/-- The weight-`μ` subspace `Q(S)_μ ≤ Q(S)`. -/
def weightPart (F : G.Flag) (S : Finset F.P) (μ : F.P) : Submodule K (subQ (K := K) F S) where
  carrier := {f | ∀ m, f.coeff m ≠ 0 → monomialWeight S m = μ}
  zero_mem' := fun m hm => (hm (coeff_zero' m)).elim
  add_mem' := fun {f g} hf hg m hm => by
    rw [coeff_add'] at hm
    by_cases hfm : f.coeff m = 0
    · rw [hfm, zero_add] at hm; exact hg m hm
    · exact hf m hfm
  smul_mem' := fun c {f} hf m hm => by
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hm
    exact hf m (right_ne_zero_of_mul hm)

theorem mem_weightPart {S : Finset F.P} {μ : F.P} {f : subQ (K := K) F S} :
    f ∈ weightPart F S μ ↔ ∀ m, f.coeff m ≠ 0 → monomialWeight S m = μ := Iff.rfl

theorem C_mem_weightPart_zero (S : Finset F.P) (c : K) :
    (C c : subQ (K := K) F S) ∈ weightPart F S 0 := by
  intro m hm
  rw [MvPolynomial.coeff_C] at hm
  split_ifs at hm with h0
  · rw [← h0, monomialWeight_zero]
  · exact (hm rfl).elim

theorem hVar_mem_weightPart (S : Finset F.P) (i : Fin F.rank) :
    hVar (K := K) F S i ∈ weightPart F S 0 := by
  intro m hm
  rw [MvPolynomial.coeff_X] at hm
  split_ifs at hm with h0
  · rw [← h0, monomialWeight_single_inl]
  · exact (hm rfl).elim

theorem cVar_mem_weightPart (S : Finset F.P) {a : F.P} (ha : a ∈ S) :
    cVar (K := K) F S a ha ∈ weightPart F S a := by
  intro m hm
  rw [MvPolynomial.coeff_X] at hm
  split_ifs at hm with h0
  · rw [← h0, monomialWeight_single_inr, Nat.cast_one, one_smul]
  · exact (hm rfl).elim

theorem weightPart_mul {S : Finset F.P} {μ ν : F.P} {f g : subQ (K := K) F S}
    (hf : f ∈ weightPart F S μ) (hg : g ∈ weightPart F S ν) :
    f * g ∈ weightPart F S (μ + ν) := by
  intro m hm
  rw [MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hsum : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem
  rw [← hsum, monomialWeight_add, hf m₁ (left_ne_zero_of_mul hne),
    hg m₂ (right_ne_zero_of_mul hne)]

theorem monomial_mem_weightPart {S : Finset F.P} (m : SubIndex F S →₀ ℕ) (c : K) :
    (MvPolynomial.monomial m c : subQ (K := K) F S) ∈ weightPart F S (monomialWeight S m) := by
  intro m' hm'
  rw [MvPolynomial.coeff_monomial] at hm'
  split_ifs at hm' with h
  · rw [← h]
  · exact (hm' rfl).elim

private theorem coeff_filter_monomial_sum (S : Finset F.P) (μ : F.P) (p : subQ (K := K) F S)
    (m : SubIndex F S →₀ ℕ) :
    (∑ m' ∈ p.support.filter (fun m' => monomialWeight S m' = μ),
      MvPolynomial.monomial m' (p.coeff m')).coeff m =
      if monomialWeight S m = μ then p.coeff m else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : monomialWeight S m = μ
  · rw [ite_eq_left hm]
    by_cases hms : m ∈ p.support
    · rw [Finset.sum_eq_single_of_mem m (Finset.mem_filter.mpr ⟨hms, hm⟩)]
      · simp
      · intro m' _ hne; exact ite_eq_right hne
    · rw [MvPolynomial.notMem_support_iff.mp hms]
      refine Finset.sum_eq_zero fun m' hm' => ?_
      exact ite_eq_right (fun (he : m' = m) => hms (he ▸ (Finset.mem_filter.mp hm').1))
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    exact ite_eq_right (fun (he : m' = m) => hm (he ▸ (Finset.mem_filter.mp hm').2))

/-- Projection `weightProjQ S μ : Q(S) →ₗ[K] Q(S)` onto weight `μ`. -/
def weightProjQ (F : G.Flag) (S : Finset F.P) (μ : F.P) :
    subQ (K := K) F S →ₗ[K] subQ (K := K) F S where
  toFun := fun f =>
    ∑ m ∈ f.support.filter (fun m => monomialWeight S m = μ), MvPolynomial.monomial m (f.coeff m)
  map_add' := fun f g => by
    apply MvPolynomial.ext; intro m
    rw [coeff_add', coeff_filter_monomial_sum, coeff_filter_monomial_sum,
      coeff_filter_monomial_sum, coeff_add']
    split_ifs <;> simp
  map_smul' := fun c f => by
    apply MvPolynomial.ext; intro m
    rw [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul,
      coeff_filter_monomial_sum, coeff_filter_monomial_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs <;> simp

theorem coeff_weightProjQ (S : Finset F.P) (μ : F.P) (f : subQ (K := K) F S)
    (m : SubIndex F S →₀ ℕ) :
    (weightProjQ F S μ f).coeff m = if monomialWeight S m = μ then f.coeff m else 0 :=
  coeff_filter_monomial_sum S μ f m

theorem weightProjQ_mem (S : Finset F.P) (μ : F.P) (f : subQ (K := K) F S) :
    weightProjQ F S μ f ∈ weightPart F S μ := by
  intro m hm
  rw [coeff_weightProjQ] at hm
  split_ifs at hm with h
  · exact h
  · exact (hm rfl).elim

theorem weightProjQ_homogeneous (S : Finset F.P) (μ : F.P) {q : ℕ}
    {f : subQ (K := K) F S} (hf : f ∈ homogeneousSubmodule (SubIndex F S) K q) :
    weightProjQ F S μ f ∈ homogeneousSubmodule (SubIndex F S) K q := by
  intro m hm
  rw [coeff_weightProjQ] at hm
  split_ifs at hm with h
  · exact hf hm
  · exact (hm rfl).elim

theorem sum_weightProjQ (S : Finset F.P) (f : subQ (K := K) F S) :
    ∑ μ ∈ f.support.image (monomialWeight S), weightProjQ F S μ f = f := by
  apply MvPolynomial.ext; intro m
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_weightProjQ]
  by_cases hms : m ∈ f.support
  · rw [Finset.sum_eq_single_of_mem (monomialWeight S m) (Finset.mem_image_of_mem _ hms)]
    · rw [ite_eq_left rfl]
    · intro μ _ hne; exact ite_eq_right hne.symm
  · rw [MvPolynomial.notMem_support_iff.mp hms]
    refine Finset.sum_eq_zero fun μ _ => ?_
    split_ifs <;> rfl

private theorem algHom_weightPart {S₁ S₂ : Finset F.P}
    (φ : subQ (K := K) F S₁ →ₐ[K] subQ (K := K) F S₂)
    (hX : ∀ k : SubIndex F S₁, φ (X k) ∈ weightPart F S₂ (idxWeight S₁ k))
    {μ : F.P} {f : subQ (K := K) F S₁} (hf : f ∈ weightPart F S₁ μ) :
    φ f ∈ weightPart F S₂ μ := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmw : monomialWeight S₁ m = μ := hf m (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, C_eq_algebraMap, AlgHom.commutes, ← C_eq_algebraMap,
    map_finsuppProd]
  simp_rw [map_pow]
  have hprod : (m.prod fun k n => (φ (X k)) ^ n) ∈ weightPart F S₂ (monomialWeight S₁ m) := by
    rw [Finsupp.prod, monomialWeight_eq_sum_support]
    induction m.support using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      simpa only [map_one] using C_mem_weightPart_zero S₂ 1
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      have hk_pow : ∀ n : ℕ, (φ (X k)) ^ n ∈ weightPart F S₂ ((n : ℤ) • idxWeight S₁ k) := by
        intro n
        induction n with
        | zero =>
          simp only [pow_zero, Nat.cast_zero, zero_smul]
          simpa only [map_one] using C_mem_weightPart_zero S₂ 1
        | succ n ihn =>
          have hadd : ((n + 1 : ℕ) : ℤ) • idxWeight S₁ k =
              (n : ℤ) • idxWeight S₁ k + idxWeight S₁ k := by
            push_cast; rw [add_smul, one_smul]
          rw [pow_succ, hadd]
          exact weightPart_mul ihn (hX k)
      exact weightPart_mul (hk_pow (m k)) ih
  rw [hmw] at hprod
  simpa only [zero_add] using weightPart_mul (C_mem_weightPart_zero S₂ (f.coeff m)) hprod

theorem resQ_weightPart {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) {μ : F.P}
    {f : subQ (K := K) F S₂} (hf : f ∈ weightPart F S₂ μ) :
    resQ F hsub f ∈ weightPart F S₁ μ :=
  algHom_weightPart (resQ F hsub) (fun k => by
    cases k with
    | inl i => rw [resQ_hVar]; exact hVar_mem_weightPart S₁ i
    | inr a =>
      by_cases ha : a.val ∈ S₁
      · rw [resQ_cVar_mem hsub a.property ha]; exact cVar_mem_weightPart S₁ ha
      · rw [resQ_cVar_not_mem hsub a.property ha]; exact Submodule.zero_mem _) hf

theorem inclQ_weightPart {S₁ S₂ : Finset F.P} (hsub : S₁ ⊆ S₂) {μ : F.P}
    {f : subQ (K := K) F S₁} (hf : f ∈ weightPart F S₁ μ) :
    inclQ F hsub f ∈ weightPart F S₂ μ :=
  algHom_weightPart (inclQ F hsub) (fun k => by
    cases k with
    | inl i => rw [inclQ_hVar]; exact hVar_mem_weightPart S₂ i
    | inr a => rw [inclQ_cVar]; exact cVar_mem_weightPart S₂ (hsub a.property)) hf

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

/-- `subD.d` preserves every weight space `weightPart F S μ`. -/
theorem subD_weightPart (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {μ : F.P} {f : subQ (K := K) F S}
    (hf : f ∈ weightPart F S μ) :
    (subD p h ht hS).d f ∈ weightPart F S μ := by
  have hgen (k : SubIndex F S) :
      (subD p h ht hS).d (X k) ∈ weightPart F S (idxWeight S k) := by
    cases k with
    | inl i =>
      dsimp only [idxWeight]
      rw [subD_hVar p h ht hS i]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun e he => ?_)
      · rw [pow_two]; simpa only [add_zero] using weightPart_mul (hVar_mem_weightPart S i) (hVar_mem_weightPart S i)
      · induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨_, hsum⟩ := mem_mixedPairs.mp he
          rw [pairProd_mk]
          have h1 := weightPart_mul (cVar_mem_weightPart S a.property) (cVar_mem_weightPart S b.property)
          rw [hsum] at h1
          simpa only [zero_add] using weightPart_mul (C_mem_weightPart_zero S _) h1
    | inr r =>
      dsimp only [idxWeight]
      rw [subD_cVar p h ht hS r.property]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun e he => ?_)
      · have htl : toralLin (K := K) F S r.val ∈ weightPart F S 0 :=
          Submodule.sum_mem _ fun i _ => by
            simpa only [zero_add] using weightPart_mul (C_mem_weightPart_zero S _) (hVar_mem_weightPart S i)
        simpa only [zero_add] using weightPart_mul htl (cVar_mem_weightPart S r.property)
      · induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨_, hsum⟩ := mem_mixedPairs.mp he
          rw [pairProd_mk]
          have h1 := weightPart_mul (cVar_mem_weightPart S a.property) (cVar_mem_weightPart S b.property)
          rw [hsum] at h1
          simpa only [zero_add] using weightPart_mul (C_mem_weightPart_zero S _) h1
  have hXk_wt (k : SubIndex F S) :
      (X k : subQ (K := K) F S) ∈ weightPart F S (idxWeight S k) := by
    cases k with
    | inl i => exact hVar_mem_weightPart S i
    | inr a => exact cVar_mem_weightPart S a.property
  have hpow_wt (k : SubIndex F S) (n : ℕ) :
      ((X k : subQ (K := K) F S) ^ n) ∈ weightPart F S ((n : ℤ) • idxWeight S k) ∧
      (subD p h ht hS).d ((X k : subQ (K := K) F S) ^ n) ∈ weightPart F S ((n : ℤ) • idxWeight S k) := by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_smul, Derivation.map_one_eq_zero]
      exact ⟨by simpa only [map_one] using C_mem_weightPart_zero S 1, Submodule.zero_mem _⟩
    | succ n ih =>
      have hadd : ((n + 1 : ℕ) : ℤ) • idxWeight S k = (n : ℤ) • idxWeight S k + idxWeight S k := by
        push_cast; rw [add_smul, one_smul]
      rw [pow_succ, hadd]
      refine ⟨weightPart_mul ih.1 (hXk_wt k), ?_⟩
      rw [(subD p h ht hS).product]
      refine Submodule.add_mem _ (weightPart_mul ih.1 (hgen k)) ?_
      rw [add_comm]
      exact weightPart_mul (hXk_wt k) ih.2
  have hmono : ∀ m : SubIndex F S →₀ ℕ,
      (subD p h ht hS).d (MvPolynomial.monomial m 1) ∈ weightPart F S (monomialWeight S m) := by
    intro m
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, monomialWeight_eq_sum_support]
    suffices ∀ s : Finset (SubIndex F S),
        (∏ k ∈ s, (X k : subQ (K := K) F S) ^ m k) ∈
          weightPart F S (∑ k ∈ s, (m k : ℤ) • idxWeight S k) ∧
        (subD p h ht hS).d (∏ k ∈ s, (X k : subQ (K := K) F S) ^ m k) ∈
          weightPart F S (∑ k ∈ s, (m k : ℤ) • idxWeight S k) from
      (this m.support).2
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Derivation.map_one_eq_zero]
      exact ⟨by simpa only [map_one] using C_mem_weightPart_zero S 1, Submodule.zero_mem _⟩
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      refine ⟨weightPart_mul (hpow_wt k (m k)).1 ih.1, ?_⟩
      rw [(subD p h ht hS).product]
      refine Submodule.add_mem _ (weightPart_mul (hpow_wt k (m k)).1 ih.2) ?_
      rw [add_comm]
      exact weightPart_mul ih.1 (hpow_wt k (m k)).2
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmw : monomialWeight S m = μ := hf m (MvPolynomial.mem_support_iff.mp hm)
  rw [show MvPolynomial.monomial m (f.coeff m) = f.coeff m • MvPolynomial.monomial m 1 by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  change (subD p h ht hS).d.toLinearMap (f.coeff m • MvPolynomial.monomial m 1) ∈ _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hmw ▸ hmono m)

theorem weightProjQ_d (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (μ : F.P) (f : subQ (K := K) F S) :
    (subD p h ht hS).d (weightProjQ F S μ f) = weightProjQ F S μ ((subD p h ht hS).d f) := by
  have hdecomp := sum_weightProjQ S f
  conv_rhs => rw [← hdecomp, map_sum, map_sum]
  by_cases hmem : μ ∈ f.support.image (monomialWeight S)
  · symm
    rw [Finset.sum_eq_single_of_mem μ hmem]
    · apply MvPolynomial.ext; intro m
      rw [coeff_weightProjQ]
      split_ifs with hm
      · rfl
      · by_contra hne
        exact hm (subD_weightPart p h ht hS (weightProjQ_mem S μ f) m (Ne.symm hne))
    · intro ν _ hνμ
      apply MvPolynomial.ext; intro m
      rw [coeff_weightProjQ, coeff_zero']
      split_ifs with hm
      · by_contra hne
        exact hνμ ((subD_weightPart p h ht hS (weightProjQ_mem S ν f) m hne).symm.trans hm)
      · rfl
  · have hz : weightProjQ F S μ f = 0 := by
      apply MvPolynomial.ext; intro m
      rw [coeff_weightProjQ, coeff_zero']
      split_ifs with hm
      · by_contra hne
        exact hmem (Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr hne, hm⟩)
      · rfl
    rw [hz, map_zero]
    symm
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hνμ : ν ≠ μ := fun he => hmem (he ▸ hν)
    apply MvPolynomial.ext; intro m
    rw [coeff_weightProjQ, coeff_zero']
    split_ifs with hm
    · by_contra hne
      exact hνμ ((subD_weightPart p h ht hS (weightProjQ_mem S ν f) m hne).symm.trans hm)
    · rfl

/-- Degree-`q`, weight-`μ` cohomology subspace `H^q(Q(S))_μ ≤ (subD S).H`. -/
def Hqw (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (q : ℕ) (μ : F.P) :
    Submodule K (subD p h ht hS).H :=
  (subD p h ht hS).piece (homogeneousSubmodule (SubIndex F S) K q ⊓ weightPart F S μ)

theorem Hqw_le_degree (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (q : ℕ) (μ : F.P) :
    Hqw p h ht hS q μ ≤ (subD p h ht hS).piece (homogeneousSubmodule (SubIndex F S) K q) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
  exact (subD p h ht hS).mem_piece.mpr ⟨z, hz.1, rfl⟩

theorem resH_maps_Hqw (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S₁ S₂ : Finset F.P} (hS₁ : IsClosedRootSet d S₁) (hS₂ : IsClosedRootSet d S₂)
    (hsub : S₁ ⊆ S₂) (q : ℕ) (μ : F.P) {x : (subD p h ht hS₂).H}
    (hx : x ∈ Hqw p h ht hS₂ q μ) :
    resH p h ht hS₁ hS₂ hsub x ∈ Hqw p h ht hS₁ q μ := by
  obtain ⟨z, hz, rfl⟩ := (subD p h ht hS₂).mem_piece.mp hx
  exact (subD p h ht hS₁).mem_piece.mpr
    ⟨⟨resQ F hsub z.val, by
        change (subD p h ht hS₁).d (resQ F hsub z.val) = 0
        rw [resQ_d p h ht hS₁ hS₂ hsub, (subD p h ht hS₂).d_cycle z, map_zero]⟩,
      ⟨resQ_homogeneous hsub hz.1, resQ_weightPart hsub hz.2⟩, rfl⟩

/-- Surjectivity of `resH` on degree `q` follows from weightwise surjectivity on `Hqw _ q μ`. -/
theorem resH_surj_degree_of_weightwise (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) {S₁ S₂ : Finset F.P}
    (hS₁ : IsClosedRootSet d S₁) (hS₂ : IsClosedRootSet d S₂) (hsub : S₁ ⊆ S₂) (q : ℕ)
    (hwt : ∀ μ : F.P, ∀ y ∈ Hqw p h ht hS₁ q μ,
      ∃ x ∈ Hqw p h ht hS₂ q μ, resH p h ht hS₁ hS₂ hsub x = y) :
    ∀ y ∈ (subD p h ht hS₁).piece (homogeneousSubmodule (SubIndex F S₁) K q),
      ∃ x ∈ (subD p h ht hS₂).piece (homogeneousSubmodule (SubIndex F S₂) K q),
        resH p h ht hS₁ hS₂ hsub x = y := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (subD p h ht hS₁).mem_piece.mp hy
  let zμ (μ : F.P) : (subD p h ht hS₁).cycles :=
    ⟨weightProjQ F S₁ μ z.val, by
      change (subD p h ht hS₁).d (weightProjQ F S₁ μ z.val) = 0
      rw [weightProjQ_d, (subD p h ht hS₁).d_cycle z, map_zero]⟩
  have hsum : (subD p h ht hS₁).cls z =
      ∑ μ ∈ z.val.support.image (monomialWeight S₁), (subD p h ht hS₁).cls (zμ μ) := by
    rw [← map_sum]
    refine congrArg (subD p h ht hS₁).cls (Subtype.ext ?_)
    change z.val = ((subD p h ht hS₁).cycles.val) (∑ x ∈ z.val.support.image (monomialWeight S₁), zμ x)
    rw [map_sum]
    exact (sum_weightProjQ S₁ z.val).symm
  have hmem (μ : F.P) : (subD p h ht hS₁).cls (zμ μ) ∈ Hqw p h ht hS₁ q μ :=
    (subD p h ht hS₁).mem_piece.mpr ⟨zμ μ, ⟨weightProjQ_homogeneous S₁ μ hz, weightProjQ_mem S₁ μ z.val⟩, rfl⟩
  choose lift hlift_mem hlift_eq using fun μ => hwt μ _ (hmem μ)
  refine ⟨∑ μ ∈ z.val.support.image (monomialWeight S₁), lift μ,
    Submodule.sum_mem _ fun μ _ => Hqw_le_degree p h ht hS₂ q μ (hlift_mem μ), ?_⟩
  rw [map_sum, hsum]
  exact Finset.sum_congr rfl fun μ _ => hlift_eq μ

/-- **Toral homotopy (Cartan magic formula in char 2)**:
for every `f ∈ Q(S)_μ` and every toral coordinate index `i : Fin F.rank`,
`d_Q (∂_{h_i} f) + ∂_{h_i} (d_Q f) = ⟨μ, B_i⟩ • f`. -/
theorem toralHomotopy (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (i : Fin F.rank)
    {μ : F.P} {f : subQ (K := K) F S} (hf : f ∈ weightPart F S μ) :
    (subD p h ht hS).d (pderiv (Sum.inl i) f) + pderiv (Sum.inl i) ((subD p h ht hS).d f) =
      (Lattice.pair μ (toralBasisZ F i) : K) • f := by
  let L : subQ (K := K) F S →ₗ[K] subQ (K := K) F S :=
    (subD p h ht hS).d.toLinearMap.comp (pderiv (Sum.inl i)).toLinearMap +
    (pderiv (Sum.inl i)).toLinearMap.comp (subD p h ht hS).d.toLinearMap
  change L f = _
  have hLeib : ∀ a b : subQ (K := K) F S, L (a * b) = a * L b + b * L a := by
    intro a b
    change (subD p h ht hS).d (pderiv (Sum.inl i) (a * b)) +
        pderiv (Sum.inl i) ((subD p h ht hS).d (a * b)) =
      a * ((subD p h ht hS).d (pderiv (Sum.inl i) b) + pderiv (Sum.inl i) ((subD p h ht hS).d b)) +
      b * ((subD p h ht hS).d (pderiv (Sum.inl i) a) + pderiv (Sum.inl i) ((subD p h ht hS).d a))
    rw [Derivation.leibniz, (subD p h ht hS).product, map_add, map_add,
      smul_eq_mul, smul_eq_mul, (subD p h ht hS).product, (subD p h ht hS).product,
      Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hcross : pderiv (Sum.inl i) b * (subD p h ht hS).d a +
        pderiv (Sum.inl i) a * (subD p h ht hS).d b +
        ((subD p h ht hS).d b * pderiv (Sum.inl i) a +
         (subD p h ht hS).d a * pderiv (Sum.inl i) b) = 0 := by
      have h1 : pderiv (Sum.inl i) b * (subD p h ht hS).d a +
          (subD p h ht hS).d a * pderiv (Sum.inl i) b = 0 := by
        rw [mul_comm ((subD p h ht hS).d a), twice K]
      have h2 : pderiv (Sum.inl i) a * (subD p h ht hS).d b +
          (subD p h ht hS).d b * pderiv (Sum.inl i) a = 0 := by
        rw [mul_comm ((subD p h ht hS).d b), twice K]
      calc _ = (pderiv (Sum.inl i) b * (subD p h ht hS).d a +
                (subD p h ht hS).d a * pderiv (Sum.inl i) b) +
               (pderiv (Sum.inl i) a * (subD p h ht hS).d b +
                (subD p h ht hS).d b * pderiv (Sum.inl i) a) := by ring
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := add_zero 0
    calc _ = a * ((subD p h ht hS).d (pderiv (Sum.inl i) b) + pderiv (Sum.inl i) ((subD p h ht hS).d b)) +
             b * ((subD p h ht hS).d (pderiv (Sum.inl i) a) + pderiv (Sum.inl i) ((subD p h ht hS).d a)) +
             (pderiv (Sum.inl i) b * (subD p h ht hS).d a +
              pderiv (Sum.inl i) a * (subD p h ht hS).d b +
              ((subD p h ht hS).d b * pderiv (Sum.inl i) a +
               (subD p h ht hS).d a * pderiv (Sum.inl i) b)) := by ring
      _ = _ := by rw [hcross, add_zero]
  have hL_h (j : Fin F.rank) : L (hVar F S j) = 0 := by
    change (subD p h ht hS).d (pderiv (Sum.inl i) (X (Sum.inl j))) +
      pderiv (Sum.inl i) ((subD p h ht hS).d (X (Sum.inl j))) = 0
    have h1 : (subD p h ht hS).d (pderiv (Sum.inl i) (X (Sum.inl j) : subQ (K := K) F S)) = 0 := by
      by_cases hji : j = i
      · subst hji; rw [pderiv_X_self, Derivation.map_one_eq_zero]
      · rw [pderiv_X_of_ne (fun he => hji (Sum.inl.inj he)), map_zero]
    rw [h1, zero_add, subD_hVar p h ht hS j, map_add, pow_two, Derivation.leibniz,
      twice K, zero_add, map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      rw [pairProd_mk, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_of_ne (by simp),
        pderiv_X_of_ne (by simp), mul_zero, mul_zero, add_zero, mul_zero]
  have hL_c (r : ↥S) : L (cVar F S r.val r.property) =
      (Lattice.pair r.val (toralBasisZ F i) : K) • cVar F S r.val r.property := by
    change (subD p h ht hS).d (pderiv (Sum.inl i) (X (Sum.inr r))) +
      pderiv (Sum.inl i) ((subD p h ht hS).d (X (Sum.inr r))) = _
    rw [pderiv_X_of_ne (by simp), map_zero, zero_add, subD_cVar p h ht hS r.property, map_add]
    have h2 : pderiv (Sum.inl i)
        (∑ e ∈ mixedPairs S r.val, C (pairBracket p h e) * pairProd F S e) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      induction e using Sym2.ind with
      | _ a b =>
        rw [pairProd_mk, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
          Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_of_ne (by simp),
          pderiv_X_of_ne (by simp), mul_zero, mul_zero, add_zero, mul_zero]
    rw [h2, add_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_of_ne (by simp),
      mul_zero, zero_add]
    have htl : pderiv (Sum.inl i) (toralLin (K := K) F S r.val) =
        C (Lattice.pair r.val (toralBasisZ F i) : K) := by
      unfold toralLin
      rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
          pderiv_X_self, mul_one]
      · intro j _ hji
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
          pderiv_X_of_ne (fun he => hji (Sum.inl.inj he)), mul_zero]
    rw [htl, mul_comm, C_mul']
  have hL_mono : ∀ m : SubIndex F S →₀ ℕ,
      L (MvPolynomial.monomial m 1) =
        (Lattice.pair (monomialWeight S m) (toralBasisZ F i) : K) • MvPolynomial.monomial m 1 := by
    intro m
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, monomialWeight_eq_sum_support,
      sum_pair, Int.cast_sum]
    have hpow : ∀ (k : SubIndex F S) (n : ℕ),
        L ((X k : subQ (K := K) F S) ^ n) =
          (Lattice.pair ((n : ℤ) • idxWeight S k) (toralBasisZ F i) : K) • (X k : subQ (K := K) F S) ^ n := by
      intro k n
      induction n with
      | zero =>
        simp only [pow_zero, Nat.cast_zero, zero_smul, zero_pair, Int.cast_zero, zero_smul]
        change (subD p h ht hS).d (pderiv (Sum.inl i) 1) +
          pderiv (Sum.inl i) ((subD p h ht hS).d 1) = 0
        rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, map_zero, map_zero, add_zero]
      | succ n ih =>
        rw [pow_succ, hLeib, ih]
        have hXk : L (X k) = (Lattice.pair (idxWeight S k) (toralBasisZ F i) : K) • X k := by
          cases k with
          | inl j => rw [hL_h j, idxWeight, zero_pair, Int.cast_zero, zero_smul]
          | inr a => exact hL_c a
        rw [hXk, mul_smul_comm, mul_smul_comm, mul_comm (X k), ← add_smul]
        congr 1
        rw [smul_pair, smul_pair]
        push_cast; ring
    suffices ∀ s : Finset (SubIndex F S),
        L (∏ k ∈ s, (X k : subQ (K := K) F S) ^ m k) =
          (∑ k ∈ s, (Lattice.pair ((m k : ℤ) • idxWeight S k) (toralBasisZ F i) : K)) •
            ∏ k ∈ s, (X k : subQ (K := K) F S) ^ m k from
      this m.support
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, zero_smul]
      change (subD p h ht hS).d (pderiv (Sum.inl i) 1) +
        pderiv (Sum.inl i) ((subD p h ht hS).d 1) = 0
      rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, map_zero, map_zero, add_zero]
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, hLeib, ih, hpow,
        mul_smul_comm, mul_smul_comm, mul_comm (∏ _ ∈ s, _), ← add_smul, add_comm]
  rw [f.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmw : monomialWeight S m = μ := hf m (MvPolynomial.mem_support_iff.mp hm)
  rw [show MvPolynomial.monomial m (f.coeff m) = f.coeff m • MvPolynomial.monomial m 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, hL_mono m, hmw, smul_comm]

/-- **Toral homotopy vanishing**: `H^q(Q(S))_μ = 0` for ALL `q ≥ 0` and ALL `μ ∉ 2P`. -/
theorem Hqw_eq_bot_of_not_two_mul (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) {S : Finset F.P} (hS : IsClosedRootSet d S)
    (q : ℕ) {μ : F.P} (hnot : ¬ ∃ lam : F.P, μ = 2 • lam) :
    Hqw p h ht hS q μ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
  have hex : ∃ i : Fin F.rank, (Lattice.pair μ (toralBasisZ F i) : K) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨fun i => μ i / 2, funext fun i => ?_⟩
    have h0 : ((μ i : ℤ) : K) = 0 := by
      have hi := hall i
      rwa [toralBasisZ_pair] at hi
    have heven : (2 : ℤ) ∣ μ i := by
      have hcast : ((μ i % 2 : ℤ) : K) = 0 := by
        have hdiv : μ i = 2 * (μ i / 2) + μ i % 2 := (Int.mul_ediv_add_emod (μ i) 2).symm
        have h1 := congrArg (fun n : ℤ => (n : K)) hdiv
        push_cast at h1
        rw [h0, CharTwo.two_eq_zero, zero_mul, zero_add] at h1
        exact h1.symm
      have hmod_lt := Int.emod_lt_of_pos (μ i) (by decide : (0 : ℤ) < 2)
      have hmod_nn := Int.emod_nonneg (μ i) (by decide : (2 : ℤ) ≠ 0)
      have hmod0 : μ i % 2 = 0 := by
        by_contra hne
        have h1 : μ i % 2 = 1 := by omega
        rw [h1, Int.cast_one] at hcast
        exact one_ne_zero hcast
      exact Int.dvd_of_emod_eq_zero hmod0
    rcases heven with ⟨k, hk⟩
    change μ i = 2 * (μ i / 2)
    omega
  obtain ⟨i, hi⟩ := hex
  have hhom := toralHomotopy p h ht hS i hz.2
  rw [(subD p h ht hS).d_cycle z, map_zero, add_zero] at hhom
  rw [(subD p h ht hS).cls_eq_zero_iff]
  refine ⟨(Lattice.pair μ (toralBasisZ F i) : K)⁻¹ • pderiv (Sum.inl i) z.val, ?_⟩
  change (subD p h ht hS).d.toLinearMap _ = z.val
  rw [map_smul]
  exact (congrArg _ hhom).trans (inv_smul_smul₀ hi z.val)

end WeightAndToralHomotopy

/-! ### Section 5: Weight-Zero Reduction and Low-Degree Weight-Zero Theorems -/

section WeightZeroReduction

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [Infinite K] in
private theorem X_mul_X_eq_monomial {ι : Type*} (a b : ι) :
    (X a : MvPolynomial ι K) * X b =
      MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  change MvPolynomial.monomial (Finsupp.single a 1) (1 : K) *
    MvPolynomial.monomial (Finsupp.single b 1) 1 = _
  rw [MvPolynomial.monomial_mul_monomial, mul_one]

omit [Infinite K] in
private theorem X_sq_eq_monomial {ι : Type*} (a : ι) :
    (X a : MvPolynomial ι K) ^ 2 = MvPolynomial.monomial (Finsupp.single a 2) 1 := by
  rw [pow_two, X_mul_X_eq_monomial, ← Finsupp.single_add]

/-- Any weight-zero monomial in `Q(S_J)` only involves Levi root variables `a ∈ Φ(L_J)`. -/
theorem mem_leviRoots_of_parabolic_weight_zero (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    {m : SubIndex F (parabolicRoots d J) →₀ ℕ}
    (hm : monomialWeight (parabolicRoots d J) m = 0)
    {a : ↥(parabolicRoots d J)} (ha : m (Sum.inr a) ≠ 0) :
    a.val ∈ leviRoots d J := by
  have hpair := congrArg (fun x => Lattice.pair x (leviCochar d J)) hm
  rw [zero_pair, monomialWeight, sum_pair] at hpair
  have hnonneg : ∀ b : ↥(parabolicRoots d J),
      0 ≤ Lattice.pair ((m (Sum.inr b) : ℤ) • b.val) (leviCochar d J) := fun b => by
    rw [smul_pair]
    have hb := (mem_parabolicRoots_iff_pair_nonneg hs hd hJ
      (parabolicRoots_subset_signedRoots d J b.property)).mp b.property
    exact mul_nonneg (Int.natCast_nonneg _) hb
  have ha0 : Lattice.pair ((m (Sum.inr a) : ℤ) • a.val) (leviCochar d J) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnonneg b)).mp hpair a (Finset.mem_univ a)
  rw [smul_pair] at ha0
  have hpos : (m (Sum.inr a) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha
  have hpair0 : Lattice.pair a.val (leviCochar d J) = 0 := (mul_eq_zero.mp ha0).resolve_left hpos
  exact (mem_leviRoots_iff_pair_eq_zero hs hd hJ
    (parabolicRoots_subset_signedRoots d J a.property)).mpr hpair0

/-- On weight zero, `inclQ ∘ resQ = id` between `Q(S_J)_0` and `Q(Φ(L_J))_0`. -/
theorem inclQ_resQ_of_weight_zero (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    {f : subQ (K := K) F (parabolicRoots d J)}
    (hf : f ∈ weightPart F (parabolicRoots d J) 0) :
    inclQ F (leviRoots_subset_parabolicRoots d J)
      (resQ F (leviRoots_subset_parabolicRoots d J) f) = f := by
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmw : monomialWeight (parabolicRoots d J) m = 0 := hf m (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, C_eq_algebraMap, AlgHom.commutes,
    AlgHom.commutes, ← C_eq_algebraMap, map_finsuppProd, map_finsuppProd]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [map_pow, map_pow]
  congr 1
  cases k with
  | inl i => simp
  | inr a =>
    have hma : m (Sum.inr a) ≠ 0 := Finsupp.mem_support_iff.mp hk
    have haL : a.val ∈ leviRoots d J := mem_leviRoots_of_parabolic_weight_zero hs hd hJ hmw hma
    change inclQ F _ (resQ F _ (cVar F _ a.val a.property)) = cVar F _ a.val a.property
    rw [resQ_cVar_mem (leviRoots_subset_parabolicRoots d J) a.property haL, inclQ_cVar]

variable [CharP K 2] [Algebra.FiniteType K A]

/-- **Weight-zero cochain isomorphism**: for every `q ≥ 0`, restriction `resH` induces a
bijection `H^q(Q(S_J))_0 ≃ H^q(Q(Φ(L_J)))_0` (matching `cohomology.tex` L3490–3492). -/
theorem resH_parabolic_to_levi_weight_zero_bijective
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) (q : ℕ) :
    let hSJ := parabolicRoots_isClosedRootSet h.support hd hJ
    let hLJ := leviRoots_isClosedRootSet h.support hd hJ
    let hsub := leviRoots_subset_parabolicRoots d J
    (∀ x ∈ Hqw p h ht hSJ q 0, resH p h ht hLJ hSJ hsub x = 0 → x = 0) ∧
    (∀ y ∈ Hqw p h ht hLJ q 0, ∃ x ∈ Hqw p h ht hSJ q 0, resH p h ht hLJ hSJ hsub x = y) := by
  intro hSJ hLJ hsub
  have hincl_d : ∀ g ∈ weightPart (K := K) F (leviRoots d J) 0,
      (subD p h ht hSJ).d (inclQ F hsub g) = inclQ F hsub ((subD p h ht hLJ).d g) := by
    intro g hg
    have hd_wt : (subD p h ht hSJ).d (inclQ F hsub g) ∈ weightPart F (parabolicRoots d J) 0 :=
      subD_weightPart p h ht hSJ (inclQ_weightPart hsub hg)
    rw [← inclQ_resQ_of_weight_zero h.support hd hJ hd_wt,
      ← resQ_d p h ht hLJ hSJ hsub, resQ_inclQ]
  constructor
  · intro x hx hres0
    obtain ⟨z, hz, rfl⟩ := (subD p h ht hSJ).mem_piece.mp hx
    change (subD p h ht hLJ).cls ⟨resQ F hsub z.val, _⟩ = 0 at hres0
    rw [(subD p h ht hLJ).cls_eq_zero_iff] at hres0
    obtain ⟨w, hw⟩ := hres0
    let w0 := weightProjQ F (leviRoots d J) 0 w
    have hw0 : (subD p h ht hLJ).d w0 = resQ F hsub z.val := by
      rw [show w0 = weightProjQ F (leviRoots d J) 0 w from rfl,
        weightProjQ_d p h ht hLJ 0 w, hw]
      apply MvPolynomial.ext; intro m
      rw [coeff_weightProjQ]
      split_ifs with hm
      · rfl
      · by_contra hne
        exact hm (resQ_weightPart hsub hz.2 m (Ne.symm hne))
    rw [(subD p h ht hSJ).cls_eq_zero_iff]
    refine ⟨inclQ F hsub w0, ?_⟩
    rw [hincl_d w0 (weightProjQ_mem _ 0 w), hw0,
      inclQ_resQ_of_weight_zero h.support hd hJ hz.2]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (subD p h ht hLJ).mem_piece.mp hy
    have hdz : inclQ F hsub z.val ∈ (subD p h ht hSJ).cycles := by
      change (subD p h ht hSJ).d (inclQ F hsub z.val) = 0
      rw [hincl_d z.val hz.2, (subD p h ht hLJ).d_cycle z, map_zero]
    refine ⟨(subD p h ht hSJ).cls ⟨inclQ F hsub z.val, hdz⟩,
      (subD p h ht hSJ).mem_piece.mpr
        ⟨_, ⟨inclQ_homogeneous hsub hz.1, inclQ_weightPart hsub hz.2⟩, rfl⟩, ?_⟩
    change (subD p h ht hLJ).cls ⟨resQ F hsub (inclQ F hsub z.val), _⟩ = _
    exact congrArg (subD p h ht hLJ).cls (Subtype.ext (resQ_inclQ hsub z.val))

/-- **Exact equivalence at weight zero**: restriction `H^q(G_1)_0 → H^q((P_J^-)_1)_0` is
surjective IF AND ONLY IF Levi restriction `H^q(G_1)_0 → H^q((L_J)_1)_0` is surjective. -/
theorem surj_parabolic_weight_zero_iff_levi
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) (q : ℕ) :
    let hΦ := signedRoots_isClosedRootSet d
    let hSJ := parabolicRoots_isClosedRootSet h.support hd hJ
    let hLJ := leviRoots_isClosedRootSet h.support hd hJ
    (∀ y ∈ Hqw p h ht hSJ q 0, ∃ x ∈ Hqw p h ht hΦ q 0,
      resH p h ht hSJ hΦ (parabolicRoots_subset_signedRoots d J) x = y) ↔
    (∀ y ∈ Hqw p h ht hLJ q 0, ∃ x ∈ Hqw p h ht hΦ q 0,
      resH p h ht hLJ hΦ (leviRoots_subset_signedRoots d J) x = y) := by
  intro hΦ hSJ hLJ
  obtain ⟨hinj, hsurj⟩ := resH_parabolic_to_levi_weight_zero_bijective p h ht hd hJ q
  constructor
  · intro hP y hy
    obtain ⟨z, hz, rfl⟩ := hsurj y hy
    obtain ⟨x, hx, rfl⟩ := hP z hz
    refine ⟨x, hx, ?_⟩
    exact (resH_comp p h ht hLJ hSJ hΦ (leviRoots_subset_parabolicRoots d J)
      (parabolicRoots_subset_signedRoots d J) x).symm
  · intro hL y hy
    have hLy : resH p h ht hLJ hSJ (leviRoots_subset_parabolicRoots d J) y ∈
        Hqw p h ht hLJ q 0 := resH_maps_Hqw p h ht hLJ hSJ _ q 0 hy
    obtain ⟨x, hx, hxeq⟩ := hL _ hLy
    refine ⟨x, hx, ?_⟩
    have hdiff : resH p h ht hSJ hΦ (parabolicRoots_subset_signedRoots d J) x - y ∈
        Hqw p h ht hSJ q 0 :=
      Submodule.sub_mem _ (resH_maps_Hqw p h ht hSJ hΦ _ q 0 hx) hy
    apply sub_eq_zero.mp
    apply hinj _ hdiff
    rw [map_sub, resH_comp p h ht hLJ hSJ hΦ, hxeq, sub_self]

/-- **Unconditional degree-0 surjectivity**: for ALL closed root subsets `S ⊆ Φ`,
`resH : H^0(Q(Φ)) → H^0(Q(S))` is surjective. -/
theorem resH_surj_degree_zero (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) {S : Finset F.P} (hS : IsClosedRootSet d S) :
    ∀ y ∈ (subD p h ht hS).piece (homogeneousSubmodule (SubIndex F S) K 0),
      ∃ x ∈ (subD p h ht (signedRoots_isClosedRootSet d)).piece
          (homogeneousSubmodule (SubIndex F d.signedRoots) K 0),
        resH p h ht hS (signedRoots_isClosedRootSet d) hS.subset x = y := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hy
  have hzC : z.val = C (z.val.coeff 0) := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C]
    split_ifs with h0
    · rw [h0]
    · by_contra hne
      have hdeg : m.sum (fun _ n => n) = 0 := by rw [← weight_one_eq_sum]; exact hz hne
      have hne0 : ∃ k, m k ≠ 0 := by
        by_contra hall; push Not at hall
        exact h0 (Finsupp.ext fun k => hall k).symm
      obtain ⟨k, hk⟩ := hne0
      have hpos : 0 < m.sum (fun _ n => n) := by
        rw [Finsupp.sum]
        have hmem : k ∈ m.support := Finsupp.mem_support_iff.mpr hk
        exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk)
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
      omega
  let c0 : (subD p h ht (signedRoots_isClosedRootSet d)).cycles :=
    ⟨C (z.val.coeff 0), by
      change (subModel p h ht _).der (C _) = 0
      exact (subModel p h ht _).der_C _⟩
  refine ⟨(subD p h ht (signedRoots_isClosedRootSet d)).cls c0,
    (subD p h ht (signedRoots_isClosedRootSet d)).mem_piece.mpr
      ⟨c0, isHomogeneous_C _ (z.val.coeff 0), rfl⟩, ?_⟩
  change (subD p h ht hS).cls ⟨resQ F hS.subset (C (z.val.coeff 0)), _⟩ = (subD p h ht hS).cls z
  refine congrArg (subD p h ht hS).cls (Subtype.ext ?_)
  change resQ F hS.subset (C (z.val.coeff 0)) = z.val
  rw [C_eq_algebraMap, AlgHom.commutes, ← C_eq_algebraMap, ← hzC]

/-- **Unconditional vanishing of `H^1(Q(S))_0`**: for ALL closed root subsets `S ⊆ Φ`,
there are no nonzero degree-1 weight-0 cycles. -/
theorem Hqw_one_zero_eq_bot (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) {S : Finset F.P} (hS : IsClosedRootSet d S) :
    Hqw p h ht hS 1 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
  have hz_toral : z.val = ∑ i : Fin F.rank, C (z.val.coeff (Finsupp.single (Sum.inl i) 1)) * hVar F S i := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_sum]
    by_cases h1 : ∃ i : Fin F.rank, m = Finsupp.single (Sum.inl i) 1
    · obtain ⟨i, rfl⟩ := h1
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
      · intro j _ hji
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right (fun he => hji (Sum.inl.inj (Finsupp.single_left_injective one_ne_zero he))),
          mul_zero]
    · push Not at h1
      have hR : ∑ i : Fin F.rank, (C (z.val.coeff (Finsupp.single (Sum.inl i) 1)) * hVar F S i).coeff m = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right (Ne.symm (h1 i)), mul_zero]
      rw [hR]
      by_contra hne
      have hdeg : m.sum (fun _ n => n) = 1 := by rw [← weight_one_eq_sum]; exact hz.1 hne
      have hwt : monomialWeight S m = 0 := hz.2 m hne
      obtain ⟨k, hk⟩ : ∃ k, m = Finsupp.single k 1 := by
        have hne0 : m ≠ 0 := fun h0 => by rw [h0, Finsupp.sum_zero_index] at hdeg; exact zero_ne_one hdeg
        obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hne0
        have hkpos : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr hk
        have hle : m k ≤ m.sum (fun _ n => n) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hk)
        have hmk1 : m k = 1 := by omega
        refine ⟨k, Finsupp.ext fun l => ?_⟩
        by_cases hlk : l = k
        · subst hlk; rw [Finsupp.single_eq_same, hmk1]
        · rw [Finsupp.single_eq_of_ne hlk]
          by_contra hml
          have hmem_k : k ∈ m.support := Finsupp.mem_support_iff.mpr hk
          have hmem_l : l ∈ m.support := Finsupp.mem_support_iff.mpr hml
          have hsub : ({k, l} : Finset _) ⊆ m.support := by
            intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hmem_k
            · exact (Finset.mem_singleton.mp hu') ▸ hmem_l
          have hsum2 : m k + m l ≤ m.sum (fun _ n => n) := by
            rw [← Finset.sum_pair (Ne.symm hlk)]
            exact Finset.sum_le_sum_of_subset hsub
          omega
      cases k with
      | inl i => exact h1 i hk
      | inr a =>
        rw [hk, monomialWeight_single_inr, Nat.cast_one, one_smul] at hwt
        exact d.signedRoot_ne ⟨a.val, hS.subset a.property⟩ hwt
  have hdz := (subD p h ht hS).d_cycle z
  rw [hz_toral, map_sum] at hdz
  have hzero_coeff : ∀ i : Fin F.rank, z.val.coeff (Finsupp.single (Sum.inl i) 1) = 0 := by
    intro i
    have hc := congrArg (fun f : subQ (K := K) F S => f.coeff (Finsupp.single (Sum.inl i) 2)) hdz
    rw [coeff_zero', MvPolynomial.coeff_sum] at hc
    have hterm : ∀ j : Fin F.rank,
        ((subD p h ht hS).d (C (z.val.coeff (Finsupp.single (Sum.inl j) 1)) * hVar F S j)).coeff
          (Finsupp.single (Sum.inl i) 2) =
        if j = i then z.val.coeff (Finsupp.single (Sum.inl i) 1) else 0 := by
      intro j
      rw [(subD p h ht hS).product, show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
        mul_zero, add_zero, subD_hVar p h ht hS j, mul_add, coeff_add',
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
      have hroot0 : (∑ e ∈ mixedPairs S 0, C (pairToralCoeff p hS.subset j e) * pairProd F S e).coeff
          (Finsupp.single (Sum.inl i) 2) = 0 := by
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun e _ => ?_
        induction e using Sym2.ind with
        | _ a b =>
          rw [pairProd_mk, MvPolynomial.coeff_C_mul, X_mul_X_eq_monomial,
            MvPolynomial.coeff_monomial, ite_eq_right]
          · ring
          · intro he
            have h1 := congrArg (fun m => m (Sum.inr a)) he
            simp [Finsupp.single_apply] at h1
      rw [hroot0, mul_zero, add_zero, X_sq_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · subst h2; exact mul_one _
      · exfalso; exact h2 (Sum.inl.inj (Finsupp.single_left_injective (by decide : (2 : ℕ) ≠ 0) h1))
      · subst h2; exact (h1 rfl).elim
      · exact mul_zero _
    simp_rw [hterm] at hc
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hc
    · rw [ite_eq_left rfl] at hc; exact hc
    · intro j _ hji; exact ite_eq_right hji
  have hz0 : z.val = 0 := by
    rw [hz_toral]
    refine Finset.sum_eq_zero fun i _ => by rw [hzero_coeff i, map_zero, zero_mul]
  rw [show z = 0 from Subtype.ext hz0, map_zero]

/-- **Unconditional vanishing of `H^2(Q(∅))_0`** (purely toral `S = ∅`, hence `H^2(B^-_1)_0 = 0`). -/
theorem Hqw_empty_two_zero_eq_bot (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) :
    let hE : IsClosedRootSet d ∅ := ⟨Finset.empty_subset _, fun _ ha => (Finset.notMem_empty _ ha).elim⟩
    Hqw p h ht hE 2 0 = ⊥ := by
  intro hE
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨z, hz, rfl⟩ := (subD p h ht hE).mem_piece.mp hx
  have hdh (i : Fin F.rank) : (subD p h ht hE).d (hVar F ∅ i) = (hVar F ∅ i) ^ 2 := by
    rw [subD_hVar p h ht hE i]
    have hemp : mixedPairs (F := F) ∅ 0 = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with | _ a _ => exact (Finset.notMem_empty _ a.property).elim
    rw [hemp, Finset.sum_empty, add_zero]
  have hoff_zero : ∀ i j : Fin F.rank, i ≠ j →
      z.val.coeff (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1) = 0 := by
    intro i j hij
    let m0 : SubIndex F ∅ →₀ ℕ := Finsupp.single (Sum.inl i) 2 + Finsupp.single (Sum.inl j) 1
    have hdz := congrArg (fun f : subQ (K := K) F ∅ => f.coeff m0) ((subD p h ht hE).d_cycle z)
    rw [coeff_zero'] at hdz
    conv_lhs at hdz => rw [z.val.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hmon_d (m : SubIndex F ∅ →₀ ℕ) (hm : m ∈ z.val.support) :
        ((subD p h ht hE).d (MvPolynomial.monomial m (z.val.coeff m))).coeff m0 =
          if m = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1 then z.val.coeff m else 0 := by
      have hdeg : m.sum (fun _ n => n) = 2 := by
        rw [← weight_one_eq_sum]; exact hz.1 (MvPolynomial.mem_support_iff.mp hm)
      have hsum_fin : ∑ k : Fin F.rank, m (Sum.inl k) = 2 := by
        rw [← hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have he : ∑ a : ↥(∅ : Finset F.P), m (Sum.inr a) = 0 :=
          Finset.sum_eq_zero fun a _ => (Finset.notMem_empty _ a.property).elim
        rw [he, add_zero]
      by_cases hsq : ∃ a : Fin F.rank, m = Finsupp.single (Sum.inl a) 2
      · obtain ⟨a, rfl⟩ := hsq
        have hne_pair : Finsupp.single (Sum.inl a : SubIndex F ∅) 2 ≠
            Finsupp.single (Sum.inl i : SubIndex F ∅) 1 + Finsupp.single (Sum.inl j : SubIndex F ∅) 1 := by
          intro he
          have h1 := congrArg (fun f => f (Sum.inl i)) he
          simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, ite_true] at h1
          have hji : j ≠ i := hij.symm
          rw [ite_eq_right hji] at h1
          split_ifs at h1; omega
        rw [ite_eq_right hne_pair]
        have hmeq : MvPolynomial.monomial (Finsupp.single (Sum.inl a : SubIndex F ∅) 2)
            (z.val.coeff (Finsupp.single (Sum.inl a) 2)) =
            C (z.val.coeff (Finsupp.single (Sum.inl a) 2)) * (hVar F ∅ a) ^ 2 := by
          rw [X_sq_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
        rw [hmeq, (subD p h ht hE).product, show (subD p h ht hE).d (C _) = 0 from (subModel p h ht hE).der_C _,
          mul_zero, add_zero, pow_two, (subD p h ht hE).product, twice K, mul_zero, coeff_zero']
      · have hex1 : ∃ a : Fin F.rank, m (Sum.inl a) = 1 := by
          by_contra hall; push Not at hall
          have hexpos : ∃ a : Fin F.rank, m (Sum.inl a) ≠ 0 := by
            by_contra h0; push Not at h0
            rw [Finset.sum_eq_zero (fun k _ => h0 k)] at hsum_fin; omega
          obtain ⟨a, ha⟩ := hexpos
          have ha2 : 2 ≤ m (Sum.inl a) := by have := hall a; omega
          have hle : m (Sum.inl a) ≤ 2 :=
            hsum_fin ▸ Finset.single_le_sum (f := fun k => m (Sum.inl k))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          have haeq : m (Sum.inl a) = 2 := by omega
          apply hsq; refine ⟨a, Finsupp.ext fun k => ?_⟩
          cases k with
          | inr r => exact (Finset.notMem_empty _ r.property).elim
          | inl b =>
            by_cases hba : b = a
            · subst hba; rw [Finsupp.single_eq_same, haeq]
            · rw [Finsupp.single_eq_of_ne (fun h => hba (Sum.inl.inj h))]
              have hpair : m (Sum.inl a) + m (Sum.inl b) ≤ 2 := by
                rw [← Finset.sum_pair (f := fun k => m (Sum.inl k)) (Ne.symm hba), ← hsum_fin]
                exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              omega
        obtain ⟨a, ha1⟩ := hex1
        have hrest : ∑ k ∈ Finset.univ.erase a, m (Sum.inl k) = 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha1] at hsum_fin; omega
        obtain ⟨b, hb_er, hb1⟩ : ∃ b ∈ Finset.univ.erase a, m (Sum.inl b) = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∀ b ∈ Finset.univ.erase a, m (Sum.inl b) = 0 := fun b hb => by
            have hle : m (Sum.inl b) ≤ 1 :=
              hrest ▸ Finset.single_le_sum (f := fun k => m (Sum.inl k))
                (fun _ _ => Nat.zero_le _) hb
            have hne := hall b hb
            omega
          rw [Finset.sum_eq_zero h0] at hrest; omega
        have hab : a ≠ b := (Finset.mem_erase.mp hb_er).1.symm
        have hm_eq : m = Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 1 := by
          ext k
          cases k with
          | inr r => exact (Finset.notMem_empty _ r.property).elim
          | inl c =>
            rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
            by_cases hca : c = a
            · subst hca; simp [ha1, hab.symm]
            · by_cases hcb : c = b
              · subst hcb; simp [hb1, hab]
              · simp only [Sum.inl.injEq, Ne.symm hca, Ne.symm hcb, ite_false, add_zero]
                have hc_mem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩
                have hpair : m (Sum.inl b) + m (Sum.inl c) ≤ 1 := by
                  rw [← Finset.sum_pair (f := fun k => m (Sum.inl k)) (Ne.symm hcb), ← hrest]
                  refine Finset.sum_le_sum_of_subset fun u hu => ?_
                  rcases Finset.mem_insert.mp hu with rfl | hu'
                  · exact hb_er
                  · exact (Finset.mem_singleton.mp hu') ▸ hc_mem
                omega
        have hmeq : MvPolynomial.monomial m (z.val.coeff m) =
            C (z.val.coeff m) * (hVar F ∅ a * hVar F ∅ b) := by
          rw [hm_eq, X_mul_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
        rw [hmeq, (subD p h ht hE).product, show (subD p h ht hE).d (C _) = 0 from (subModel p h ht hE).der_C _,
          mul_zero, add_zero, (subD p h ht hE).product, hdh a, hdh b, mul_add,
          coeff_add', MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
        have ht1 : (hVar (K := K) F ∅ a * (hVar F ∅ b) ^ 2).coeff m0 =
            if a = j ∧ b = i then 1 else 0 := by
          rw [X_sq_eq_monomial, show hVar (K := K) F ∅ a = MvPolynomial.monomial (Finsupp.single (Sum.inl a) 1) 1 from rfl,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 2 = m0 ↔
              a = j ∧ b = i := by
            constructor
            · intro he
              have hi2 := congrArg (fun f => f (Sum.inl i)) he
              have hj1 := congrArg (fun f => f (Sum.inl j)) he
              simp only [m0, Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, ite_true] at hi2 hj1
              have hbi : b = i := by by_contra hne; split_ifs at hi2; all_goals omega
              have haj : a = j := by by_contra hne; split_ifs at hj1; omega
              exact ⟨haj, hbi⟩
            · rintro ⟨rfl, rfl⟩; exact add_comm _ _
          split_ifs with h1 h2 h2
          · rfl
          · exact (h2 (hiff.mp h1)).elim
          · exact (h1 (hiff.mpr h2)).elim
          · rfl
        have ht2 : (hVar (K := K) F ∅ b * (hVar F ∅ a) ^ 2).coeff m0 =
            if b = j ∧ a = i then 1 else 0 := by
          rw [X_sq_eq_monomial, show hVar (K := K) F ∅ b = MvPolynomial.monomial (Finsupp.single (Sum.inl b) 1) 1 from rfl,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inl a) 2 = m0 ↔
              b = j ∧ a = i := by
            constructor
            · intro he
              have hi2 := congrArg (fun f => f (Sum.inl i)) he
              have hj1 := congrArg (fun f => f (Sum.inl j)) he
              simp only [m0, Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, ite_true] at hi2 hj1
              have hai : a = i := by by_contra hne; split_ifs at hi2; all_goals omega
              have hbj : b = j := by by_contra hne; split_ifs at hj1; omega
              exact ⟨hbj, hai⟩
            · rintro ⟨rfl, rfl⟩; exact add_comm _ _
          split_ifs with h1 h2 h2
          · rfl
          · exact (h2 (hiff.mp h1)).elim
          · exact (h1 (hiff.mpr h2)).elim
          · rfl
        rw [ht1, ht2]
        have hpair_iff : m = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1 ↔
            (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
          rw [hm_eq]
          constructor
          · intro he
            have hi1 := congrArg (fun f => f (Sum.inl i)) he
            have hj1 := congrArg (fun f => f (Sum.inl j)) he
            simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, ite_true] at hi1 hj1
            by_cases hai : a = i
            · have hbj : b = j := by by_contra hne; split_ifs at hj1; omega
              exact Or.inl ⟨hai, hbj⟩
            · have hbi : b = i := by by_contra hne; split_ifs at hi1
              have haj : a = j := by by_contra hne; split_ifs at hj1; omega
              exact Or.inr ⟨haj, hbi⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · rfl
            · exact add_comm _ _
        by_cases h1 : a = i ∧ b = j
        · have hne' : ¬ (a = j ∧ b = i) := fun h' => hij (h1.1.symm.trans h'.1)
          rw [ite_eq_right hne', ite_eq_left ⟨h1.2, h1.1⟩,
            ite_eq_left (hpair_iff.mpr (Or.inl h1)), mul_zero, zero_add, mul_one]
        · by_cases h2 : a = j ∧ b = i
          · have hne' : ¬ (b = j ∧ a = i) := fun h' => hij (h'.2.symm.trans h2.1)
            rw [ite_eq_left h2, ite_eq_right hne',
              ite_eq_left (hpair_iff.mpr (Or.inr h2)), mul_one, mul_zero, add_zero]
          · have hnot : m ≠ Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1 :=
              fun he => (hpair_iff.mp he).elim h1 h2
            rw [ite_eq_right h2, ite_eq_right (fun h' => h1 ⟨h'.2, h'.1⟩), ite_eq_right hnot,
              mul_zero, add_zero]
    rw [Finset.sum_congr rfl hmon_d] at hdz
    by_cases hmem : Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1 ∈ z.val.support
    · rw [Finset.sum_eq_single_of_mem _ hmem] at hdz
      · rw [ite_eq_left rfl] at hdz; exact hdz
      · intro m _ hne; exact ite_eq_right hne
    · exact MvPolynomial.notMem_support_iff.mp hmem
  let w : subQ (K := K) F ∅ :=
    ∑ i : Fin F.rank, C (z.val.coeff (Finsupp.single (Sum.inl i) 2)) * hVar F ∅ i
  rw [(subD p h ht hE).cls_eq_zero_iff]
  refine ⟨w, ?_⟩
  have hdw : (subD p h ht hE).d w =
      ∑ i : Fin F.rank, C (z.val.coeff (Finsupp.single (Sum.inl i) 2)) * (hVar F ∅ i) ^ 2 := by
    unfold w
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(subD p h ht hE).product, show (subD p h ht hE).d (C _) = 0 from (subModel p h ht hE).der_C _,
      mul_zero, add_zero, hdh i]
  rw [hdw]
  apply MvPolynomial.ext; intro m
  rw [MvPolynomial.coeff_sum]
  by_cases hsq : ∃ i : Fin F.rank, m = Finsupp.single (Sum.inl i) 2
  · obtain ⟨i, rfl⟩ := hsq
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [MvPolynomial.coeff_C_mul, X_sq_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_left rfl, mul_one]
    · intro j _ hji
      rw [MvPolynomial.coeff_C_mul, X_sq_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right (fun he => hji (Sum.inl.inj (Finsupp.single_left_injective (by decide) he))),
        mul_zero]
  · push Not at hsq
    have hL : ∑ i : Fin F.rank, (C (z.val.coeff (Finsupp.single (Sum.inl i) 2)) * (hVar F ∅ i) ^ 2).coeff m = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MvPolynomial.coeff_C_mul, X_sq_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right (Ne.symm (hsq i)), mul_zero]
    rw [hL]
    symm
    by_contra hne
    have hdeg : m.sum (fun _ n => n) = 2 := by rw [← weight_one_eq_sum]; exact hz.1 hne
    have hsum_fin : ∑ k : Fin F.rank, m (Sum.inl k) = 2 := by
      rw [← hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have he : ∑ a : ↥(∅ : Finset F.P), m (Sum.inr a) = 0 :=
        Finset.sum_eq_zero fun a _ => (Finset.notMem_empty _ a.property).elim
      rw [he, add_zero]
    obtain ⟨a, ha1⟩ : ∃ a : Fin F.rank, m (Sum.inl a) = 1 := by
      by_contra hall; push Not at hall
      have hexpos : ∃ a : Fin F.rank, m (Sum.inl a) ≠ 0 := by
        by_contra h0; push Not at h0
        rw [Finset.sum_eq_zero (fun k _ => h0 k)] at hsum_fin; omega
      obtain ⟨a, ha⟩ := hexpos
      have ha2 : 2 ≤ m (Sum.inl a) := by have := hall a; omega
      have hle : m (Sum.inl a) ≤ 2 :=
        hsum_fin ▸ Finset.single_le_sum (f := fun k => m (Sum.inl k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      have haeq : m (Sum.inl a) = 2 := by omega
      apply hsq a; ext k
      cases k with
      | inr r => exact (Finset.notMem_empty _ r.property).elim
      | inl b =>
        by_cases hba : b = a
        · subst hba; rw [Finsupp.single_eq_same, haeq]
        · rw [Finsupp.single_eq_of_ne (fun h => hba (Sum.inl.inj h))]
          have hpair : m (Sum.inl a) + m (Sum.inl b) ≤ 2 := by
            rw [← Finset.sum_pair (f := fun k => m (Sum.inl k)) (Ne.symm hba), ← hsum_fin]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          omega
    have hrest : ∑ k ∈ Finset.univ.erase a, m (Sum.inl k) = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha1] at hsum_fin; omega
    obtain ⟨b, hb_er, hb1⟩ : ∃ b ∈ Finset.univ.erase a, m (Sum.inl b) = 1 := by
      by_contra hall; push Not at hall
      have h0 : ∀ b ∈ Finset.univ.erase a, m (Sum.inl b) = 0 := fun b hb => by
        have hle : m (Sum.inl b) ≤ 1 :=
          hrest ▸ Finset.single_le_sum (f := fun k => m (Sum.inl k))
            (fun _ _ => Nat.zero_le _) hb
        have hne' := hall b hb
        omega
      rw [Finset.sum_eq_zero h0] at hrest; omega
    have hab : a ≠ b := (Finset.mem_erase.mp hb_er).1.symm
    have hm_eq : m = Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 1 := by
      ext k
      cases k with
      | inr r => exact (Finset.notMem_empty _ r.property).elim
      | inl c =>
        rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hca : c = a
        · subst hca; simp [ha1, hab.symm]
        · by_cases hcb : c = b
          · subst hcb; simp [hb1, hab]
          · simp only [Sum.inl.injEq, Ne.symm hca, Ne.symm hcb, ite_false, add_zero]
            have hc_mem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩
            have hpair : m (Sum.inl b) + m (Sum.inl c) ≤ 1 := by
              rw [← Finset.sum_pair (f := fun k => m (Sum.inl k)) (Ne.symm hcb), ← hrest]
              refine Finset.sum_le_sum_of_subset fun u hu => ?_
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hb_er
              · exact (Finset.mem_singleton.mp hu') ▸ hc_mem
            omega
    exact hne (hm_eq ▸ hoff_zero a b hab)

/-- **Unconditional vanishing of `H^2(B^-_1)_0`**: for the negative Borel `J = ∅`,
the weight-zero degree-2 cohomology vanishes identically. -/
theorem Hqw_borel_two_zero_eq_bot (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble) :
    Hqw p h ht (parabolicRoots_isClosedRootSet h.support hd (Finset.empty_subset _)) 2 0 = ⊥ := by
  let hSJ := parabolicRoots_isClosedRootSet h.support hd (Finset.empty_subset _)
  let hLJ := leviRoots_isClosedRootSet h.support hd (Finset.empty_subset _)
  have hbi := resH_parabolic_to_levi_weight_zero_bijective p h ht hd (Finset.empty_subset _) 2
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply hbi.1 x hx
  have hmem : resH p h ht hLJ hSJ (leviRoots_subset_parabolicRoots d ∅) x ∈ Hqw p h ht hLJ 2 0 :=
    resH_maps_Hqw p h ht hLJ hSJ (leviRoots_subset_parabolicRoots d ∅) 2 0 hx
  have aux : ∀ (S : Finset F.P) (hS : IsClosedRootSet d S), S = ∅ → Hqw p h ht hS 2 0 = ⊥ := by
    rintro S hS rfl; exact Hqw_empty_two_zero_eq_bot p h ht
  have hbot : Hqw p h ht hLJ 2 0 = ⊥ := aux (leviRoots d ∅) hLJ (leviRoots_empty d)
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

end WeightZeroReduction

end
end CharTwo.Extension2C.ParabolicSubalgebra
