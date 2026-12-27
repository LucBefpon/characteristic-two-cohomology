import CharTwo.FlagComparison
import CharTwo.CartanDense
import CharTwo.VertexTraceOne
import CharTwo.VertexInducedAction
import CharTwo.SymbolIndexRoots
import CharTwo.Untwist
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Minuscule Weight Dimension Theorem on `AffineGroup.Flag.Data`

For any connected reductive affine algebraic group `G` over an algebraically closed
field `K` of characteristic two, any flag `F : G.Flag`, any root data `d : F.Data`,
and any dominant weight `lam : F.P` that is minuscule (or more generally admits no
strictly smaller dominant weight `μ < lam` in the positive-root order):

1. Every weight `μ` occurring in `d.nabla lam` satisfies `lam - μ ∈ AddSubmonoid.closure d.roots`
   (proved directly via the polynomial chart `p.upperChart` and torus covariance).
2. Every weight `μ` is `W`-conjugate to a dominant weight `μ' ∈ weylOrbit d μ`, and
   `W`-action via normalizer representatives gives `weightSpace d lam μ ≃ₗ[K] weightSpace d lam (w μ)`.
3. The highest weight space `(d.nabla lam)_lam` has dimension `≤ 1`, and whenever
   `d.nabla lam ≠ ⊥`, every weight `μ ∈ weylOrbit d lam` occurs with multiplicity exact `1`
   and no other weight occurs.
4. Consequently `Module.finrank K (d.nabla lam) = (weylOrbit d lam).card`, and
   any nonzero highest-weight vector's Weyl translates form an explicit `K`-basis.
-/

namespace CharTwo.Spin
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
noncomputable section
set_option autoImplicit false

section GeneralMinuscule

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

/-- The Weyl orbit of a character `μ : F.P` under the finite reflection monoid `d.reflections`. -/
def weylOrbit [Infinite K] (μ : F.P) : Finset F.P :=
  Finset.univ.image (fun w : d.reflections => w.val μ)

theorem reflections_inv {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) :
    ∃ w' ∈ d.reflections, w' * w = 1 ∧ w * w' = 1 := by
  induction hw using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨a, ha, rfl⟩ := hs
    exact ⟨d.rootReflection a, d.reflection_mem a ha,
      d.reflection_involution a ha, d.reflection_involution a ha⟩
  | one => exact ⟨1, d.reflections.one_mem, mul_one 1, mul_one 1⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨u', hu', hu1, hu2⟩ := ihu
    obtain ⟨v', hv', hv1, hv2⟩ := ihv
    refine ⟨v' * u', d.reflections.mul_mem hv' hu', ?_, ?_⟩
    · calc
        v' * u' * (u * v) = v' * (u' * u) * v := by simp only [mul_assoc]
        _ = 1 := by rw [hu1, mul_one, hv1]
    · calc
        u * v * (v' * u') = u * (v * v') * u' := by simp only [mul_assoc]
        _ = 1 := by rw [hv2, mul_one, hu2]

theorem reflections_injective {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) :
    Function.Injective w := by
  obtain ⟨w', _, h1, _⟩ := reflections_inv d hw
  intro x y hxy
  have := congrArg w' hxy
  simpa only [← mul_apply_eq_comp, h1, one_apply_eq_self] using this

theorem reflections_equiv {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) :
    ∃ e : F.P ≃ₗ[ℤ] F.P, e.toLinearMap = w ∧ e.symm.toLinearMap ∈ d.reflections := by
  obtain ⟨w', hw', h1, h2⟩ := reflections_inv d hw
  exact ⟨LinearEquiv.ofLinearMap w w' h2 h1, rfl, hw'⟩

/-- Minuscule dominant weight: every positive coroot pairs to `0` or `1` with `lam`. -/
def IsMinuscule (lam : F.P) : Prop :=
  ∀ α ∈ d.roots, Lattice.pair lam (d.coroot α) = 0 ∨ Lattice.pair lam (d.coroot α) = 1

/-- No strictly smaller dominant weight lies below `lam` in the positive-root order. -/
def NoSmallerDominant (lam : F.P) : Prop :=
  ∀ μ : F.P, d.Dominant μ → lam - μ ∈ AddSubmonoid.closure (d.roots : Set F.P) → μ = lam

/-- Any element in `AddSubmonoid.closure S` for a finite set `S` is a `ℕ`-linear combination. -/
theorem exists_nat_coeffs_of_mem_closure {S : Finset F.P} {z : F.P}
    (hz : z ∈ AddSubmonoid.closure (S : Set F.P)) :
    ∃ c : ↥S → ℕ, z = ∑ a : ↥S, (c a : ℤ) • a.val := by
  classical
  induction hz using AddSubmonoid.closure_induction with
  | mem x hx =>
    refine ⟨fun a => if a = ⟨x, hx⟩ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro a _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simp
  | add x y _ _ ihx ihy =>
    obtain ⟨cx, rfl⟩ := ihx
    obtain ⟨cy, rfl⟩ := ihy
    refine ⟨fun a => cx a + cy a, ?_⟩
    simp only [Nat.cast_add, add_smul, Finset.sum_add_distrib]

variable [Infinite K]

theorem mem_weylOrbit_iff {μ ν : F.P} :
    ν ∈ weylOrbit d μ ↔ ∃ w ∈ d.reflections, w μ = ν := by
  simp only [weylOrbit, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop]

theorem mem_weylOrbit_self (μ : F.P) : μ ∈ weylOrbit d μ :=
  (mem_weylOrbit_iff d).mpr ⟨1, d.reflections.one_mem, rfl⟩

theorem apply_mem_weylOrbit {μ ν : F.P} (hν : ν ∈ weylOrbit d μ)
    {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) :
    w ν ∈ weylOrbit d μ := by
  obtain ⟨u, hu, rfl⟩ := (mem_weylOrbit_iff d).mp hν
  exact (mem_weylOrbit_iff d).mpr ⟨w * u, d.reflections.mul_mem hw hu, rfl⟩

theorem mem_weylOrbit_symm {μ ν : F.P} (h : ν ∈ weylOrbit d μ) :
    μ ∈ weylOrbit d ν := by
  obtain ⟨w, hw, rfl⟩ := (mem_weylOrbit_iff d).mp h
  obtain ⟨w', hw', h1, _⟩ := reflections_inv d hw
  refine (mem_weylOrbit_iff d).mpr ⟨w', hw', ?_⟩
  change (w' * w) μ = μ
  rw [h1, one_apply_eq_self]

theorem weylOrbit_eq_of_mem {μ ν : F.P} (h : ν ∈ weylOrbit d μ) :
    weylOrbit d ν = weylOrbit d μ := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := (mem_weylOrbit_iff d).mp hx
    exact apply_mem_weylOrbit d h hu
  · intro hx
    obtain ⟨u, hu, rfl⟩ := (mem_weylOrbit_iff d).mp hx
    exact apply_mem_weylOrbit d (mem_weylOrbit_symm d h) hu

theorem metric_reflections_inv {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) (x y : F.P) :
    d.metric (w x) (w y) = d.metric x y := by
  induction hw using Submonoid.closure_induction generalizing x y with
  | mem s hs =>
    obtain ⟨a, ha, rfl⟩ := hs
    exact d.metric_invariant ha x y
  | one => rfl
  | mul u v _ _ ihu ihv =>
    change d.metric (u (v x)) (u (v y)) = d.metric x y
    rw [ihu, ihv]

theorem reflections_coroot_pair (hs : d.Signed) {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) :
    ∀ α ∈ d.roots, ∃ β ∈ d.roots,
      (∀ x : F.P, Lattice.pair (w x) (d.coroot α) = Lattice.pair x (d.coroot β)) ∨
      (∀ x : F.P, Lattice.pair (w x) (d.coroot α) = -Lattice.pair x (d.coroot β)) := by
  induction hw using Submonoid.closure_induction with
  | mem s hmem =>
    obtain ⟨a, ha, rfl⟩ := hmem
    intro α hα
    rcases hs a ha α hα with hp | hn
    · refine ⟨d.rootReflection a α, hp, Or.inl fun x => ?_⟩
      have hsym := (d.reflectionSymmetry a ha).pair hα hp rfl (d.rootReflection a x)
      have hinv : d.rootReflection a (d.rootReflection a x) = x :=
        DFunLike.congr_fun (d.reflection_involution a ha) x
      change Lattice.pair (d.rootReflection a (d.rootReflection a x)) (d.coroot (d.rootReflection a α)) =
        Lattice.pair (d.rootReflection a x) (d.coroot α) at hsym
      rw [hinv] at hsym
      exact hsym.symm
    · refine ⟨-d.rootReflection a α, hn, Or.inr fun x => ?_⟩
      have hsym := (d.reflectionSymmetry a ha).neg.pair hα hn rfl (d.rootReflection a x)
      have hinv : d.rootReflection a (d.rootReflection a x) = x :=
        DFunLike.congr_fun (d.reflection_involution a ha) x
      change Lattice.pair (-d.rootReflection a (d.rootReflection a x)) (d.coroot (-d.rootReflection a α)) =
        Lattice.pair (d.rootReflection a x) (d.coroot α) at hsym
      rw [hinv, neg_pair] at hsym
      exact hsym.symm
  | one =>
    intro α hα
    exact ⟨α, hα, Or.inl fun _ => rfl⟩
  | mul u v _ _ ihu ihv =>
    intro α hα
    obtain ⟨γ, hγ, h1 | h1⟩ := ihu α hα
    · obtain ⟨β, hβ, h2 | h2⟩ := ihv γ hγ
      · exact ⟨β, hβ, Or.inl fun x => by change Lattice.pair (u (v x)) _ = _; rw [h1, h2]⟩
      · exact ⟨β, hβ, Or.inr fun x => by change Lattice.pair (u (v x)) _ = _; rw [h1, h2]⟩
    · obtain ⟨β, hβ, h2 | h2⟩ := ihv γ hγ
      · exact ⟨β, hβ, Or.inr fun x => by change Lattice.pair (u (v x)) _ = _; rw [h1, h2]⟩
      · exact ⟨β, hβ, Or.inl fun x => by change Lattice.pair (u (v x)) _ = _; rw [h1, h2, neg_neg]⟩

theorem metric_nonneg_of_dominant_closure {μ z : F.P}
    (hμ : d.Dominant μ) (hz : z ∈ AddSubmonoid.closure (d.roots : Set F.P)) :
    0 ≤ d.metric z μ := by
  induction hz using AddSubmonoid.closure_induction with
  | mem a ha =>
    exact (metric_nonneg_iff ha μ).mpr (hμ a ha)
  | zero =>
    simp [Data.metric]
  | add x y _ _ hx hy =>
    rw [d.index_metric_add]
    exact add_nonneg hx hy

section Reductive

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
include red

/-- Every weight `μ : F.P` is `W`-conjugate to a dominant weight `μ' ∈ weylOrbit d μ`. -/
theorem exists_dominant_in_weylOrbit (μ : F.P) :
    ∃ μ' ∈ weylOrbit d μ, d.Dominant μ' := by
  have hne : (weylOrbit d μ).Nonempty := ⟨μ, mem_weylOrbit_self d μ⟩
  obtain ⟨μ', hμ', hmax⟩ := Finset.exists_max_image (weylOrbit d μ) d.height hne
  refine ⟨μ', hμ', (d.dominant_iff_simple red μ').mpr fun α hα => ?_⟩
  have hαR : α ∈ d.roots := (mem_simpleRoots.mp hα).1
  have hmem : d.rootReflection α μ' ∈ weylOrbit d μ :=
    apply_mem_weylOrbit d hμ' (d.reflection_mem α hαR)
  have hle := hmax _ hmem
  have hht : d.height (d.rootReflection α μ') = d.height μ' - 2 * Lattice.pair μ' (d.coroot α) := by
    rw [Data.reflection_apply, Data.height, sub_pair, smul_pair]
    change d.height μ' - Lattice.pair μ' (d.coroot α) * d.height α = _
    rw [d.simple_height red hα]
    ring
  omega

/-- Every minuscule weight satisfies `NoSmallerDominant`: no strictly smaller dominant weight
lies below `lam` in the positive-root order. -/
theorem IsMinuscule.noSmallerDominant {lam : F.P} (hmin : IsMinuscule d lam) :
    NoSmallerDominant d lam := by
  classical
  have hsupp := (d.index_geometry red).1
  have hpos := hsupp.positive
  have hsing := hsupp.signed
  intro μ hμ hle
  let U : Finset F.P := (weylOrbit d lam).filter
    (fun ν => ν - μ ∈ AddSubmonoid.closure (d.roots : Set F.P))
  have hU_ne : U.Nonempty := ⟨lam, Finset.mem_filter.mpr ⟨mem_weylOrbit_self d lam, hle⟩⟩
  obtain ⟨ν, hνU, hmin_ht⟩ := Finset.exists_min_image U d.height hU_ne
  obtain ⟨hν_orb, hν_cl⟩ := Finset.mem_filter.mp hνU
  have hν_eq : ν = μ := by
    by_contra hne
    have hcl_s : ν - μ ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
      rwa [← hpos.simple_closure (Finset.Subset.refl _)]
    obtain ⟨c, hc⟩ := exists_nat_coeffs_of_mem_closure hcl_s
    have hz_pos : 0 < d.metric (ν - μ) (ν - μ) := d.metric_pos (sub_ne_zero.mpr hne)
    have hsum_met : d.metric (ν - μ) (ν - μ) =
        ∑ a : ↥(simpleRoots d.roots), (c a : ℤ) * d.metric a.val (ν - μ) := by
      have aux : ∀ (S : Finset ↥(simpleRoots d.roots)),
          d.metric (∑ a ∈ S, (c a : ℤ) • a.val) (ν - μ) =
            ∑ a ∈ S, (c a : ℤ) * d.metric a.val (ν - μ) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [Data.metric]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, d.index_metric_add, d.metric_smul, ih]
      exact (congrArg (fun x => d.metric x (ν - μ)) hc).trans (aux Finset.univ)
    rw [hsum_met] at hz_pos
    have hex : ∃ a : ↥(simpleRoots d.roots), 0 < c a ∧ 0 < d.metric a.val (ν - μ) := by
      by_contra! hall
      have hle0 : ∑ a : ↥(simpleRoots d.roots), (c a : ℤ) * d.metric a.val (ν - μ) ≤ 0 := by
        refine Finset.sum_nonpos fun a _ => ?_
        by_cases hca : c a = 0
        · simp [hca]
        · exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hall a (Nat.pos_of_ne_zero hca))
      omega
    obtain ⟨a, hca_pos, hma_pos⟩ := hex
    have haR : a.val ∈ d.roots := (mem_simpleRoots.mp a.property).1
    have hpair_pos : 0 < Lattice.pair (ν - μ) (d.coroot a.val) := by
      have hmp := d.metric_pair haR (ν - μ)
      have hmaa := d.metric_pos ((d.positive _).mp haR).1
      rw [d.metric_symm (ν - μ) a.val] at hmp
      nlinarith
    have hμ_ge : 0 ≤ Lattice.pair μ (d.coroot a.val) := hμ a.val haR
    obtain ⟨w, hw, rfl⟩ := (mem_weylOrbit_iff d).mp hν_orb
    have hν_le : Lattice.pair (w lam) (d.coroot a.val) ≤ 1 := by
      obtain ⟨β, hβ, hp | hp⟩ := reflections_coroot_pair d hsing hw a.val haR
      · rw [hp lam]; rcases hmin β hβ with h0 | h1 <;> omega
      · rw [hp lam]; rcases hmin β hβ with h0 | h1 <;> omega
    rw [sub_pair] at hpair_pos
    have hν_eq1 : Lattice.pair (w lam) (d.coroot a.val) = 1 := by omega
    let ν' := d.rootReflection a.val (w lam)
    have hν'_eq : ν' = w lam - a.val := by
      rw [show ν' = d.rootReflection a.val (w lam) from rfl, Data.reflection_apply, hν_eq1, one_smul]
    have hν'_orb : ν' ∈ weylOrbit d lam := apply_mem_weylOrbit d hν_orb (d.reflection_mem a.val haR)
    have hν'_cl : ν' - μ ∈ AddSubmonoid.closure (d.roots : Set F.P) := by
      rw [hpos.simple_closure (Finset.Subset.refl _)]
      have hdecomp : ν' - μ =
          ((c a - 1 : ℕ) : ℤ) • a.val + ∑ b ∈ Finset.univ.erase a, (c b : ℤ) • b.val := by
        have h1 : w lam - μ = (c a : ℤ) • a.val + ∑ b ∈ Finset.univ.erase a, (c b : ℤ) • b.val := by
          rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hsub : ν' - μ = (w lam - μ) - a.val := by rw [hν'_eq]; abel
        rw [hsub, h1]
        have hca1 : ((c a - 1 : ℕ) : ℤ) + 1 = (c a : ℤ) := by omega
        rw [← hca1, add_smul, one_smul]
        abel
      rw [hdecomp]
      refine AddSubmonoid.add_mem _ ?_ ?_
      · rw [natCast_zsmul]
        exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure a.property) _
      · refine AddSubmonoid.sum_mem _ fun b _ => ?_
        rw [natCast_zsmul]
        exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure b.property) _
    have hν'_U : ν' ∈ U := Finset.mem_filter.mpr ⟨hν'_orb, hν'_cl⟩
    have hlt : d.height ν' < d.height (w lam) := by
      rw [hν'_eq, Data.height, sub_pair]
      change d.height (w lam) - d.height a.val < d.height (w lam)
      rw [d.simple_height red a.property]
      omega
    exact absurd (hmin_ht ν' hν'_U) (not_le.mpr hlt)
  -- Now μ = ν ∈ weylOrbit d lam, so metric μ μ = metric lam lam; expand lam = μ + (lam - μ)
  subst hν_eq
  obtain ⟨w, hw, hw_eq⟩ := (mem_weylOrbit_iff d).mp hν_orb
  have hmet_eq : d.metric (w lam) (w lam) = d.metric lam lam := metric_reflections_inv d hw lam lam
  rw [hw_eq] at hmet_eq
  have hsum : lam = ν + (lam - ν) := by abel
  have hexp : d.metric lam lam = d.metric ν ν + 2 * d.metric (lam - ν) ν + d.metric (lam - ν) (lam - ν) := by
    conv_lhs => rw [hsum]
    rw [d.index_metric_add, d.metric_symm ν (ν + (lam - ν)), d.index_metric_add,
      d.metric_symm (lam - ν) (ν + (lam - ν)), d.index_metric_add, d.metric_symm (lam - ν) ν]
    ring
  have hnonneg1 : 0 ≤ d.metric (lam - ν) ν := metric_nonneg_of_dominant_closure d hμ hle
  have hnonneg2 : 0 ≤ d.metric (lam - ν) (lam - ν) := d.metric_nonneg (lam - ν)
  have hz0 : d.metric (lam - ν) (lam - ν) = 0 := by omega
  by_contra hne
  have hpos' := d.metric_pos (sub_ne_zero.mpr (Ne.symm hne))
  omega

/-- Weight space of the induced module `d.nabla lam` for a weight `μ : F.P`. -/
abbrev weightSpace (lam μ : F.P) : Submodule K ↥(d.nabla lam) :=
  d.weights.eig (inducedAct d.weights lam) μ

/-- Every weight `μ` occurring in `d.nabla lam` satisfies `lam - μ ∈ AddSubmonoid.closure d.roots`. -/
theorem nabla_weight_le {lam μ : F.P} {f : ↥(d.nabla lam)}
    (hf : f ∈ weightSpace d lam μ) (hne : f ≠ 0) :
    lam - μ ∈ AddSubmonoid.closure (d.roots : Set F.P) := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have h : p.RootSpaces := rank.spaces hr
  have sep : G.separating := G.separating_of_smooth red.smooth
  let x : A := Induced.coordinate sep d.weights lam f
  have hreg : G.regular x = f.val := Induced.regular_coordinate sep d.weights lam f
  have hx_ind : x ∈ d.inducedSpace lam := d.mem_inducedSpace.mpr (hreg.symm ▸ f.property)
  have hx_ne : x ≠ 0 := fun hz => hne (Subtype.ext (by rw [← hreg, hz, map_zero]; rfl))
  have hx_eig : x ∈ d.weights.eig G.regularL μ := by
    intro t ht
    apply Induced.regular_inj sep
    change G.regular (G.regularL t x) = G.regular (d.weights.χ μ t • x)
    rw [map_smul, hreg]
    funext g
    rw [G.regular_left, hreg, Pi.smul_apply]
    have hft := (d.weights.mem_eig _).mp hf t ht
    exact congrFun (congrArg Subtype.val hft) g
  have hchart_ne : p.upperChart x ≠ 0 := fun hz => hx_ne (h.chart_detect rank.central hx_ind hz)
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hchart_ne
  have hcov : Polar.Covariant (fun i : ↥d.roots => i.val) (lam - μ) (p.upperChart x) :=
    p.upper_homogeneous hx_ind hx_eig
  have hwt : Polar.weight (fun i : ↥d.roots => i.val) u = lam - μ := hcov.support hu
  rw [← hwt]
  unfold Polar.weight
  refine AddSubmonoid.sum_mem _ fun i _ => ?_
  rw [natCast_zsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure i.property) _

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] red in
/-- Normalizer translation gives a `K`-linear equivalence between weight spaces of `d.nabla lam`. -/
def nabla_weightSpace_equiv_of_implements (lam μ : F.P) {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) :
    ↥(weightSpace d lam μ) ≃ₗ[K] ↥(weightSpace d lam (w μ)) := by
  have hmap : ∀ (g : G.Point K) (v : F.P ≃ₗ[ℤ] F.P), F.Implements g v.toLinearMap →
      ∀ (ν : F.P) (f : ↥(d.nabla lam)), f ∈ weightSpace d lam ν →
        inducedAct d.weights lam g f ∈ weightSpace d lam (v ν) := by
    intro g v hg ν f hf
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, heq⟩ := hg t
    have hm : F.T.τ t * g = g * F.T.τ u := by
      rw [← hu, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    change inducedAct d.weights lam (F.T.τ t) (inducedAct d.weights lam g f) =
      F.T.χ (v ν) (F.T.τ t) • inducedAct d.weights lam g f
    rw [← mul_apply_eq_comp, ← map_mul, hm, map_mul, mul_apply_eq_comp,
      (d.weights.mem_eig _).mp hf _ ⟨u, rfl⟩, map_smul, F.T.χ_apply]
    rw [show d.weights.χ ν (F.T.τ u) = (character ν u : K) from F.T.χ_apply ν u]
    rw [show v ν = v.toLinearMap ν from rfl, heq ν]
  have hn_inv : F.Implements n⁻¹ w.symm.toLinearMap := Implements.inv_equiv hn
  refine LinearEquiv.ofLinearMap
    { toFun := fun f => ⟨inducedAct d.weights lam n f.val, hmap n w hn μ f.val f.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    { toFun := fun f => ⟨inducedAct d.weights lam n⁻¹ f.val, by
        have := hmap n⁻¹ w.symm hn_inv (w μ) f.val f.property
        rwa [w.symm_apply_apply] at this⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (LinearMap.ext fun f => Subtype.ext (by
      change inducedAct d.weights lam n (inducedAct d.weights lam n⁻¹ f.val) = f.val
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]))
    (LinearMap.ext fun f => Subtype.ext (by
      change inducedAct d.weights lam n⁻¹ (inducedAct d.weights lam n f.val) = f.val
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] red in
/-- Weight spaces of `d.nabla lam` are `W`-invariant up to `K`-linear isomorphism. -/
theorem nabla_weightSpace_weyl_equiv (lam μ : F.P) {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) :
    Nonempty (↥(weightSpace d lam μ) ≃ₗ[K] ↥(weightSpace d lam (w μ))) := by
  obtain ⟨e, he, _⟩ := reflections_equiv d hw
  obtain ⟨n, hn⟩ := d.reflections_normalize hw
  have hn' : F.Implements n e.toLinearMap := he.symm ▸ hn
  have hEq := nabla_weightSpace_equiv_of_implements d lam μ hn'
  exact ⟨he ▸ hEq⟩

/-- The highest weight space `(d.nabla lam)_lam` has dimension at most `1`. -/
theorem nabla_highest_finrank_le_one (lam : F.P) :
    Module.Finite K ↥(weightSpace d lam lam) ∧ Module.finrank K ↥(weightSpace d lam lam) ≤ 1 := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have h : p.RootSpaces := rank.spaces hr
  have sep : G.separating := G.separating_of_smooth red.smooth
  let ev : ↥(weightSpace d lam lam) →ₗ[K] K :=
    (MvPolynomial.lcoeff K (0 : ↥d.roots →₀ ℕ)).comp
      (p.upperChart.toLinearMap.comp
        ((Induced.coordinate sep d.weights lam).comp (weightSpace d lam lam).subtype))
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    let x : A := Induced.coordinate sep d.weights lam f.val
    have hreg : G.regular x = f.val.val := Induced.regular_coordinate sep d.weights lam f.val
    have hx_ind : x ∈ d.inducedSpace lam := d.mem_inducedSpace.mpr (hreg.symm ▸ f.val.property)
    have hx_eig : x ∈ d.weights.eig G.regularL lam := by
      intro t ht
      apply Induced.regular_inj sep
      change G.regular (G.regularL t x) = G.regular (d.weights.χ lam t • x)
      rw [map_smul, hreg]
      funext g
      rw [G.regular_left, hreg, Pi.smul_apply]
      exact congrFun (congrArg Subtype.val ((d.weights.mem_eig _).mp f.property t ht)) g
    have hcov : Polar.Covariant (fun i : ↥d.roots => i.val) 0 (p.upperChart x) := by
      simpa only [sub_self] using p.upper_homogeneous hx_ind hx_eig
    have hchart0 : p.upperChart x = 0 := by
      ext u
      rw [AddMonoidAlgebra.coeff_zero]
      by_cases hu : u = 0
      · subst hu
        exact hf
      · by_contra hne
        have hwt := hcov.support (MvPolynomial.mem_support_iff.mpr hne)
        have hht := congrArg d.height hwt
        rw [d.height_zero] at hht
        have hsum : d.height (Polar.weight (fun i : ↥d.roots => i.val) u) =
            ∑ i : ↥d.roots, (u i : ℤ) * d.height i.val := by
          unfold Polar.weight Data.height
          rw [Lattice.sum_pair]
          refine Finset.sum_congr rfl fun i _ => Lattice.smul_pair _ _ _
        rw [hsum] at hht
        have hex : ∃ i : ↥d.roots, u i ≠ 0 := by
          by_contra! hz; exact hu (Finsupp.ext hz)
        obtain ⟨i, hi⟩ := hex
        have hpos_sum : 0 < ∑ j : ↥d.roots, (u j : ℤ) * d.height j.val :=
          Finset.sum_pos' (fun j _ => mul_nonneg (Int.natCast_nonneg _)
            (h.support.positive j.val j.property).le)
            ⟨i, Finset.mem_univ i, mul_pos (by omega) (h.support.positive i.val i.property)⟩
        omega
    have hx0 : x = 0 := h.chart_detect rank.central hx_ind hchart0
    apply Subtype.ext
    apply Subtype.ext
    rw [← hreg, hx0, map_zero]
    rfl
  have hfin : Module.Finite K ↥(weightSpace d lam lam) := Module.Finite.of_injective ev hinj
  refine ⟨hfin, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_self] at hle

/-- Under `NoSmallerDominant d lam`, every occurring weight of `d.nabla lam` lies in `weylOrbit d lam`. -/
theorem minuscule_weight_mem_weylOrbit {lam μ : F.P} (hnsd : NoSmallerDominant d lam)
    {f : ↥(d.nabla lam)} (hf : f ∈ weightSpace d lam μ) (hne : f ≠ 0) :
    μ ∈ weylOrbit d lam := by
  obtain ⟨μ', hμ'_orb, hμ'_dom⟩ := exists_dominant_in_weylOrbit d red μ
  obtain ⟨w, hw, rfl⟩ := (mem_weylOrbit_iff d).mp hμ'_orb
  obtain ⟨e⟩ := nabla_weightSpace_weyl_equiv d lam μ hw
  have hne' : (e ⟨f, hf⟩).val ≠ 0 := by
    intro hz
    have h0 : e ⟨f, hf⟩ = 0 := Subtype.ext hz
    exact hne (congrArg Subtype.val (e.injective (h0.trans (map_zero e).symm)))
  have hle := nabla_weight_le d red (e ⟨f, hf⟩).property hne'
  have heq : w μ = lam := hnsd (w μ) hμ'_dom hle
  rw [← heq]
  exact mem_weylOrbit_symm d hμ'_orb

/-- General weight-space direct sum decomposition of `d.nabla lam` over any finite set `S`
containing all occurring weights. -/
def nabla_weightSum_equiv (lam : F.P) (S : Finset F.P)
    (hS : ∀ μ : F.P, ∀ f : ↥(d.nabla lam), f ∈ weightSpace d lam μ → f ≠ 0 → μ ∈ S) :
    (∀ μ : ↥S, ↥(weightSpace d lam μ.val)) ≃ₗ[K] ↥(d.nabla lam) := by
  classical
  have sep : G.separating := G.separating_of_smooth red.smooth
  have hsp : d.weights.Split (inducedAct d.weights lam) := by
    simpa only [Induced.onPoints sep d.weights lam] using
      d.split (Induced.rep sep d.weights lam)
  let toFun : (∀ μ : ↥S, ↥(weightSpace d lam μ.val)) →ₗ[K] ↥(d.nabla lam) :=
    { toFun := fun v => ∑ μ : ↥S, (v μ).val
      map_add' := fun u v => by simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum] }
  have hinj : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext μ
    apply Subtype.ext
    have hproj := congrArg (hsp.proj μ.val) hv
    change hsp.proj μ.val (∑ ν : ↥S, (v ν).val) = hsp.proj μ.val 0 at hproj
    rw [map_zero, map_sum, Finset.sum_eq_single μ] at hproj
    · rwa [hsp.proj_same (v μ).property] at hproj
    · intro ν _ hν
      exact hsp.proj_other (fun he => hν (Subtype.ext he.symm)) (v ν).property
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsurj : Function.Surjective toFun := by
    intro f
    refine ⟨fun μ => ⟨hsp.proj μ.val f, hsp.weight_proj μ.val f⟩, ?_⟩
    change ∑ μ : ↥S, hsp.proj μ.val f = f
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun μ => hsp.proj μ f)]
    have hsub : (hsp.support f).filter (fun μ => hsp.proj μ f ≠ 0) ⊆ S := by
      intro μ hμ
      obtain ⟨_, hne⟩ := Finset.mem_filter.mp hμ
      exact hS μ (hsp.proj μ f) (hsp.weight_proj μ f) hne
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_filter]
      have hcongr : ∑ μ ∈ hsp.support f, (if hsp.proj μ f ≠ 0 then hsp.proj μ f else 0) =
          ∑ μ ∈ hsp.support f, hsp.proj μ f := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        split_ifs with h
        · rfl
        · push Not at h; exact h.symm
      rw [hcongr, hsp.sum_proj f]
    · intro μ _ hnot
      by_contra hne
      have hsupp : μ ∈ hsp.support f := by
        by_contra hns
        exact hne (hsp.zero_outside hns)
      exact hnot (Finset.mem_filter.mpr ⟨hsupp, hne⟩)
  exact LinearEquiv.ofBijective toFun ⟨hinj, hsurj⟩

/-- **General Minuscule Dimension Theorem (`NoSmallerDominant` form):**
For ANY connected reductive group `G` over algebraically closed char-2 `K`, ANY flag `F`,
ANY `d : F.Data`, and ANY weight `lam : F.P` with `NoSmallerDominant d lam` and `d.nabla lam ≠ ⊥`:
- Every weight `μ ∈ weylOrbit d lam` occurs in `d.nabla lam` with multiplicity `1`.
- `Module.Finite K ↥(d.nabla lam)` and **`Module.finrank K ↥(d.nabla lam) = (weylOrbit d lam).card`**! -/
theorem minuscule_finrank_nabla {lam : F.P} (hnsd : NoSmallerDominant d lam)
    (hne : d.nabla lam ≠ ⊥) :
    Module.Finite K ↥(d.nabla lam) ∧
    (∀ μ ∈ weylOrbit d lam, Module.finrank K ↥(weightSpace d lam μ) = 1) ∧
    Module.finrank K ↥(d.nabla lam) = (weylOrbit d lam).card := by
  have sep : G.separating := G.separating_of_smooth red.smooth
  have hsp : d.weights.Split (inducedAct d.weights lam) := by
    simpa only [Induced.onPoints sep d.weights lam] using
      d.split (Induced.rep sep d.weights lam)
  -- Nonvanishing of `d.nabla lam` produces a nonzero weight vector, hence a nonzero vector of weight `lam`
  have htop_ne : weightSpace d lam lam ≠ ⊥ := by
    have hex_f : ∃ f : ↥(d.nabla lam), f ≠ 0 := by
      by_contra! hall
      apply hne
      rw [eq_bot_iff]
      intro y hy
      exact congrArg Subtype.val (hall ⟨y, hy⟩)
    obtain ⟨f, hf⟩ := hex_f
    obtain ⟨μ, hμ⟩ := hsp.exists_proj hf
    have hμ_orb : μ ∈ weylOrbit d lam :=
      minuscule_weight_mem_weylOrbit d red hnsd (hsp.weight_proj μ f) hμ
    have hlam_orb : lam ∈ weylOrbit d μ := mem_weylOrbit_symm d hμ_orb
    obtain ⟨w, hw, hw_eq⟩ := (mem_weylOrbit_iff d).mp hlam_orb
    obtain ⟨e⟩ := nabla_weightSpace_weyl_equiv d lam μ hw
    intro hbot
    have hbot' : weightSpace d lam (w μ) = ⊥ := hw_eq.symm ▸ hbot
    have hv0 : e ⟨hsp.proj μ f, hsp.weight_proj μ f⟩ = 0 := by
      apply Subtype.ext
      have hm : (e ⟨hsp.proj μ f, hsp.weight_proj μ f⟩).val ∈ (⊥ : Submodule K ↥(d.nabla lam)) :=
        hbot' ▸ (e ⟨hsp.proj μ f, hsp.weight_proj μ f⟩).property
      rwa [Submodule.mem_bot] at hm
    exact hμ (congrArg Subtype.val (e.injective (hv0.trans (map_zero e).symm)))
  obtain ⟨hfin_top, hle_top⟩ := nabla_highest_finrank_le_one d red lam
  have hpos_top : 1 ≤ Module.finrank K ↥(weightSpace d lam lam) := by
    have hex : ∃ v : ↥(weightSpace d lam lam), v ≠ 0 := by
      by_contra! hall
      apply htop_ne
      rw [eq_bot_iff]
      intro y hy
      exact congrArg Subtype.val (hall ⟨y, hy⟩)
    obtain ⟨v, hv⟩ := hex
    let ι : K →ₗ[K] ↥(weightSpace d lam lam) := LinearMap.toSpanSingleton K _ v
    have hι : Function.Injective ι := by
      intro a b hab
      have h0 : (a - b) • v = 0 := by
        rw [sub_smul a b v]; exact sub_eq_zero.mpr hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv)
    let := hfin_top
    have hle := LinearMap.finrank_le_finrank_of_injective hι
    rwa [Module.finrank_self] at hle
  have hrank_top : Module.finrank K ↥(weightSpace d lam lam) = 1 := by omega
  have hfin_all : ∀ μ : ↥(weylOrbit d lam), Module.Finite K ↥(weightSpace d lam μ.val) := by
    intro μ
    obtain ⟨w, hw, hw_eq⟩ := (mem_weylOrbit_iff d).mp μ.property
    obtain ⟨e⟩ := nabla_weightSpace_weyl_equiv d lam lam hw
    exact Module.Finite.equiv (hw_eq ▸ e)
  have hrank_all : ∀ μ ∈ weylOrbit d lam, Module.finrank K ↥(weightSpace d lam μ) = 1 := by
    intro μ hμ
    obtain ⟨w, hw, hw_eq⟩ := (mem_weylOrbit_iff d).mp hμ
    obtain ⟨e⟩ := nabla_weightSpace_weyl_equiv d lam lam hw
    have he' : ↥(weightSpace d lam lam) ≃ₗ[K] ↥(weightSpace d lam μ) := hw_eq ▸ e
    rw [← he'.finrank_eq, hrank_top]
  let eSum := nabla_weightSum_equiv d red lam (weylOrbit d lam)
    (fun μ f hf hne => minuscule_weight_mem_weylOrbit d red hnsd hf hne)
  have : ∀ μ : ↥(weylOrbit d lam), Module.Finite K ↥(weightSpace d lam μ.val) := hfin_all
  have hfin_nabla : Module.Finite K ↥(d.nabla lam) := Module.Finite.equiv eSum
  have hrank_nabla : Module.finrank K ↥(d.nabla lam) = (weylOrbit d lam).card := by
    rw [← eSum.finrank_eq, Module.finrank_pi_fintype]
    calc
      ∑ μ : ↥(weylOrbit d lam), Module.finrank K ↥(weightSpace d lam μ.val)
        = ∑ _μ : ↥(weylOrbit d lam), 1 := Finset.sum_congr rfl fun μ _ => hrank_all μ.val μ.property
      _ = (weylOrbit d lam).card := by simp
  exact ⟨hfin_nabla, hrank_all, hrank_nabla⟩

/-- Minuscule Dimension Theorem for `IsMinuscule d lam`. -/
theorem isMinuscule_finrank_nabla {lam : F.P} (hmin : IsMinuscule d lam)
    (hne : d.nabla lam ≠ ⊥) :
    Module.Finite K ↥(d.nabla lam) ∧
    (∀ μ ∈ weylOrbit d lam, Module.finrank K ↥(weightSpace d lam μ) = 1) ∧
    Module.finrank K ↥(d.nabla lam) = (weylOrbit d lam).card :=
  minuscule_finrank_nabla d red (hmin.noSmallerDominant d red) hne

end Reductive

/-! ### Untwist `finrank` preservation and Weyl-translates basis criterion -/

omit [Infinite K] in
/-- Over an algebraically closed field of characteristic two, Frobenius is a ring equivalence
and `Untwist.sub V` has the same `K`-vector-space dimension as `V`. -/
theorem finrank_untwist_sub {B : Type} [CharP K 2] [IsAlgClosed K] [CommRing B] [Algebra K B]
    (V : Submodule K B) :
    Module.finrank K ↥(Untwist.sub V) = Module.finrank K ↥V := by
  let b := Module.Basis.ofVectorSpace K ↥V
  let v : Module.Basis.ofVectorSpaceIndex K ↥V → ↥(Untwist.sub V) :=
    fun i => ⟨Untwist.of K B (b i).val, (b i).property⟩
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hval := congrArg (fun x : ↥(Untwist.sub V) => (⟨Untwist.val x.val, x.property⟩ : ↥V)) hc
    have hsum : (⟨Untwist.val (∑ j ∈ s, c j • v j).val, (∑ j ∈ s, c j • v j).property⟩ : ↥V) =
        ∑ j ∈ s, (c j ^ 2) • b j := by
      apply Subtype.ext
      change Untwist.val (∑ j ∈ s, c j • v j).val = (∑ j ∈ s, (c j ^ 2) • b j).val
      rw [Submodule.coe_sum, Submodule.coe_sum]
      change (Untwist.of K B).symm (∑ j ∈ s, (c j • v j).val) = ∑ j ∈ s, (c j ^ 2 • b j).val
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change Untwist.val (c j • Untwist.of K B (b j).val) = c j ^ 2 • (b j).val
      rw [Untwist.val_smul, Untwist.val_of]
    rw [hsum] at hval
    have h0 : c i ^ 2 = 0 := linearIndependent_iff'.mp b.linearIndependent s (fun j => c j ^ 2) hval i hi
    exact sq_eq_zero_iff.mp h0
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    let y : ↥V := ⟨Untwist.val x.val, x.property⟩
    have hy : ∑ i ∈ (b.repr y).support, (b.repr y i) • b i = y := by
      have hlin := b.linearCombination_repr y
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (b.repr y i) (by decide : 0 < 2)
    have hx : x = ∑ i ∈ (b.repr y).support, r i • v i := by
      apply Subtype.ext
      apply (Untwist.of K B).symm.injective
      change Untwist.val x.val = Untwist.val (∑ i ∈ (b.repr y).support, r i • v i).val
      have h1 : Untwist.val (∑ i ∈ (b.repr y).support, r i • v i).val =
          (∑ i ∈ (b.repr y).support, (b.repr y i) • b i).val := by
        rw [Submodule.coe_sum, Submodule.coe_sum]
        change (Untwist.of K B).symm (∑ i ∈ (b.repr y).support, (r i • v i).val) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change Untwist.val (r i • Untwist.of K B (b i).val) = (b.repr y i) • (b i).val
        rw [Untwist.val_smul, Untwist.val_of, hr i]
      rw [h1, hy]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Module.Basis.ofVectorSpaceIndex K ↥V) K ↥(Untwist.sub V) :=
    Module.Basis.mk hli hspan
  unfold Module.finrank
  rw [← b'.mk_eq_rank'', ← b.mk_eq_rank'']

/-- Given a `G(K)`-module `M` of dimension `(weylOrbit d lam).card`, any nonzero eigenvector `v₀`
of weight `k • lam` (`k ≠ 0`), and any choice of normalizer representatives `rep μ` moving `lam ↦ μ`,
the Weyl translates `ρ (rep μ) v₀` form an explicit `K`-basis of `M`. -/
def weylTranslatesBasis {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (ρ : Action K (G.Point K) M) (lam : F.P) (k : ℤ) (hk : k ≠ 0)
    (hdim : Module.finrank K M = (weylOrbit d lam).card)
    (v₀ : M) (hv₀_ne : v₀ ≠ 0) (hv₀_wt : v₀ ∈ d.weights.eig ρ (k • lam))
    (rep : ↥(weylOrbit d lam) → G.Point K)
    (hrep : ∀ μ : ↥(weylOrbit d lam), ∃ w ∈ d.reflections,
      F.Implements (rep μ) w ∧ w lam = μ.val) :
    Module.Basis ↥(weylOrbit d lam) K M := by
  have hvec_wt : ∀ μ : ↥(weylOrbit d lam), ρ (rep μ) v₀ ∈ d.weights.eig ρ (k • μ.val) := by
    intro μ
    obtain ⟨w, _, himp, hμ⟩ := hrep μ
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, heq⟩ := himp t
    have hm : F.T.τ t * rep μ = rep μ * F.T.τ u := by
      rw [← hu, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    change ρ (F.T.τ t) (ρ (rep μ) v₀) = F.T.χ (k • μ.val) (F.T.τ t) • ρ (rep μ) v₀
    rw [← mul_apply_eq_comp, ← map_mul, hm, map_mul, mul_apply_eq_comp,
      (d.weights.mem_eig _).mp hv₀_wt _ ⟨u, rfl⟩, map_smul, F.T.χ_apply]
    rw [show d.weights.χ (k • lam) (F.T.τ u) = (character (k • lam) u : K) from F.T.χ_apply _ u]
    rw [← hμ, show k • w lam = w (k • lam) from (map_smul w k lam).symm, heq (k • lam)]
  have hvec_ne : ∀ μ : ↥(weylOrbit d lam), ρ (rep μ) v₀ ≠ 0 := by
    intro μ hz
    have hback := congrArg (ρ (rep μ)⁻¹) hz
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_zero] at hback
    exact hv₀_ne hback
  have hli : LinearIndependent K (fun μ : ↥(weylOrbit d lam) => ρ (rep μ) v₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc μ
    let s : List F.P := (Finset.univ.erase μ).toList.map (fun ν : ↥(weylOrbit d lam) => k • ν.val)
    have hact := congrArg (d.weights.extract ρ (k • μ.val) s) hc
    rw [map_zero, map_sum, Finset.sum_eq_single μ] at hact
    · rw [map_smul, Weights.extract_same (hvec_wt μ)] at hact
      exact (smul_eq_zero.mp hact).resolve_right (hvec_ne μ)
    · intro ν _ hν
      have hne_wt : k • μ.val ≠ k • ν.val := by
        intro heq
        exact hν (Subtype.ext (smul_right_injective F.P hk heq).symm)
      have hmem_s : k • ν.val ∈ s := List.mem_map.mpr
        ⟨ν, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hν, Finset.mem_univ ν⟩), rfl⟩
      rw [map_smul, Weights.extract_other hne_wt (hvec_wt ν) s hmem_s, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcard : Fintype.card ↥(weylOrbit d lam) = Module.finrank K M := by
    rw [Fintype.card_coe, hdim]
  haveI : Nonempty ↥(weylOrbit d lam) := ⟨⟨lam, mem_weylOrbit_self d lam⟩⟩
  exact basisOfLinearIndependentOfCardEqFinrank hli hcard

end GeneralMinuscule
end
end CharTwo.Spin
