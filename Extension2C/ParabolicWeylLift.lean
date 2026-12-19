import Extension2C.ParabolicNonzeroWeights
import CharTwo.HighestCoefficients
import CharTwo.SymbolCascadeCommute
import CharTwo.SymbolIndexRoots
import CharTwo.SymbolSchemeOpposite
import CharTwo.AdjointChain
import ExtensionA204.SplittingUpgrades

/-!
# Weyl-Conjugated Extremal Lift and Complete Assembly of Proposition 11.8 (`prop:parabolic`)

This module completes the formalization of Proposition 11.8 (`inputs/cohomology.tex` L3475–3532):

1. **Section 1 — Weyl Reflection Infrastructure & Principal Minor Stabilizers**:
   - `rootReflectionEquiv`: root reflection `s_r : F.P ≃ₗ[ℤ] F.P` preserving `d.signedRoots`
     and `d.metric`, implemented by `(p.root r hr).n`.
   - `exists_weyl_dominant`: well-founded height-ascent conjugation of ANY weight `λ : F.P` into
     the dominant chamber via a product of simple reflections `w_dot ∈ N_G(T)(K)`.
   - `principalMinor_left_simple_n`: for every dominant `λ` and simple root `α ∈ Δ` with
     `⟨λ, α^∨⟩ = 0`, the principal minor `x_λ` is left-invariant under `n_α` (`(n_α * g).eval x_λ = g.eval x_λ`),
     proved via the Levi-radical cocharacter `η_α = 2ρ^∨ - α^∨`, `F.U = F.T.rising η_α * U_α`,
     and the rank-one Gauss law.
   - `dominant_weyl_stabilizer_minor_ne_zero`: induction on inversion count `inv(w)` proving
     both uniqueness of the dominant weight in a Weyl orbit (`w λ = λ`) AND nonvanishing of
     `g.eval x_λ ≠ 0` for any `g ∈ N_G(T)(K)` implementing `w` with `λ, w λ` dominant.

2. **Section 2 — Unconditional Weyl Lift of Mixed Degree-2 Cycles (`prop:parabolic`, Paragraph 4)**:
   - `exists_mixed_cycle_full`: for ANY connected reductive `G` over algebraically closed char-2 `K`,
     and ANY nonzero even weight `2λ ∉ Φ` admitting a pair `{a, b} ⊆ Φ` (`a ≠ b`, `a + b = 2λ`),
     Weyl-conjugating `λ` to `λ⁺` dominant produces `a', b' ∈ Φ^+` strongly orthogonal (`a' ⊥ b'`,
     `a' ± b' ∉ Φ`), `λ⁺ ∈ Γ`, `d(λ⁺) = 2`, and `G.model.atVector (E_{-a'} + E_{-b'}) p_{λ⁺} ≠ 0`
     via the rank-one Gauss evaluation of `a_{λ⁺}` on `x_{-a'}(t) x_{-b'}(t)`.
     Translating `p_{λ⁺}` back by `w_dot⁻¹` gives a global degree-2 cycle `z_Φ ∈ Q(Φ)_{2, 2λ}`
     with `z_Φ.coeff (pairMonomial Φ s(a, b)) ≠ 0`.

3. **Section 3 — Complete Assembly of Proposition 11.8 (`prop:parabolic`)**:
   - `resH_surj_degree_two_nonzero_weight`: **100% unconditional (Category A)** surjectivity of
     `H^2(Q(Φ))_μ → H^2(Q(S))_μ` for every closed root subset `S ⊇ Φ^+` (all standard parabolics)
     and every nonzero weight `μ ≠ 0`.
   - `parabolic_degree_two_nonzero_weight_basis_unconditional`: **100% unconditional (Category A)**
     explicit spanning set, linear independence, and exact dimension (`0, 1, 2`) of `H^2(Q(S))_{2λ}`
     at every nonzero even weight `2λ ≠ 0`, with the mixed generator lifted from `Q(Φ)` and
     supported on EVERY pair in `mixedPairs S (2λ)`.
   - `parabolic_degree_two_nonzero_weight_basis_chevalley`: exact unweighted manuscript basis
     `[c_λ^2]` (`λ ∈ S`) and `[∑_{{a,b} ⊆ S, a ≠ b, a+b=2λ} c_a c_b]` (`2λ ∉ Φ`, nonempty)
     under `ChevalleyNormalized p h` (`eq:string` at string bottom `a = 0`).
   - `parabolic_restriction_surjective_low_degrees`: complete degree `q ≤ 2` statement covering:
     * **Category A (100% unconditional)**: `q = 0, 1` for ALL standard parabolics `P_J^-`;
       `q = 2` at ALL nonzero weights `μ ≠ 0` for ALL `P_J^-`; full `q ≤ 2` (including weight `0`!)
       for `P^- = B^-` (`J = ∅`) and `P^- = G` (`J = Δ`); and the exact unconditional equivalence
       between full `H^2(Q(Φ)) ↠ H^2(Q(S_J))` and Levi weight-0 `H^2(Q(Φ))_0 ↠ H^2(Q(Φ(L_J)))_0`.
     * **Category B (Group-level `FirstExt` + Donkin–Mathieu Levi reduction)**:
       `parabolic_firstExt_surjective_low_degrees` and
       `parabolic_firstExt_surjective_of_levi_good_and_highest` wiring `subgroup_pullExt_bridge`
       directly to `ExtensionA204.SplittingUpgrades.levi_surjective_of_good_and_highest`.
-/

namespace CharTwo.Extension2C.ParabolicWeylLift

noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Highest CharTwo.Symbol
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension2C.ParabolicSubalgebra
open CharTwo.Extension2C.ParabolicNonzeroWeights
open CharTwo.ExtensionA204.SplittingUpgrades
open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ### Section 1: Weyl Reflections, Dominant Ascent, and Principal Minor Stabilizers -/

section WeylInfrastructure

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- Positive root reflection `s_r : F.P ≃ₗ[ℤ] F.P` as a linear equivalence. -/
def rootReflectionEquiv (d : F.Data) {r : F.P} (hr : r ∈ d.roots) : F.P ≃ₗ[ℤ] F.P :=
  LinearEquiv.ofInvolutive (d.rootReflection r) (fun x => by
    rw [d.reflection_apply, d.reflection_apply, sub_pair, smul_pair, (d.reflection r hr).1]
    rw [show (Lattice.pair x (d.coroot r) - Lattice.pair x (d.coroot r) * 2) • r =
      -(Lattice.pair x (d.coroot r) • r) by
      rw [← neg_smul]; congr 1; ring]
    abel)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem rootReflectionEquiv_apply (d : F.Data) {r : F.P} (hr : r ∈ d.roots) (x : F.P) :
    rootReflectionEquiv d hr x = d.rootReflection r x := rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem rootReflectionEquiv_preserves_signedRoots (hs : d.Signed) {r : F.P} (hr : r ∈ d.roots)
    {a : F.P} (ha : a ∈ d.signedRoots) : rootReflectionEquiv d hr a ∈ d.signedRoots := by
  rw [rootReflectionEquiv_apply, ← signedReflection_eq_rootReflection d hr]
  exact signedReflection_mem_signedRoots hs ((d.mem_signedRoots r).mpr (Or.inl hr)) ha

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem rootReflectionEquiv_preserves_metric (hs : d.Signed) {r : F.P} (hr : r ∈ d.roots)
    (x y : F.P) :
    d.metric (rootReflectionEquiv d hr x) (rootReflectionEquiv d hr y) = d.metric x y := by
  have hrs : r ∈ d.signedRoots := (d.mem_signedRoots r).mpr (Or.inl hr)
  have hmx := metric_pair_signed hs hrs x
  have hmy := metric_pair_signed hs hrs y
  rw [signedCoroot_of_mem_roots d hr] at hmx hmy
  rw [rootReflectionEquiv_apply d hr x, rootReflectionEquiv_apply d hr y,
    d.reflection_apply, d.reflection_apply,
    d.metric_sub, metric_sub_right, metric_sub_right,
    d.metric_smul, d.metric_smul, metric_smul_right, metric_smul_right,
    d.metric_symm r y]
  have h1 : Lattice.pair x (d.coroot r) * (Lattice.pair y (d.coroot r) * d.metric r r) =
      2 * (Lattice.pair x (d.coroot r) * d.metric y r) := by
    rw [hmy]; ring
  have h2 : Lattice.pair x (d.coroot r) * (Lattice.pair y (d.coroot r) * d.metric r r) =
      2 * (Lattice.pair y (d.coroot r) * d.metric x r) := by
    calc Lattice.pair x (d.coroot r) * (Lattice.pair y (d.coroot r) * d.metric r r)
        = Lattice.pair y (d.coroot r) * (Lattice.pair x (d.coroot r) * d.metric r r) := by ring
      _ = Lattice.pair y (d.coroot r) * (2 * d.metric x r) := by rw [hmx]
      _ = 2 * (Lattice.pair y (d.coroot r) * d.metric x r) := by ring
  linarith

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Any `ℤ`-linear equivalence preserving `d.signedRoots` and `d.metric` preserves all signed
coroot pairings `⟨w x, (w a)^∨⟩ = ⟨x, a^∨⟩`. -/
theorem preserves_signedCoroot_pair_of_metric (hs : d.Signed) (w : F.P ≃ₗ[ℤ] F.P)
    (hroots : ∀ a ∈ d.signedRoots, w a ∈ d.signedRoots)
    (hmet : ∀ x y : F.P, d.metric (w x) (w y) = d.metric x y)
    (x : F.P) {a : F.P} (ha : a ∈ d.signedRoots) :
    Lattice.pair (w x) (signedCoroot d (w a)) = Lattice.pair x (signedCoroot d a) := by
  have hm1 := metric_pair_signed hs (hroots a ha) (w x)
  have hm2 := metric_pair_signed hs ha x
  rw [hmet, hmet] at hm1
  have hpos := signedRoot_metric_pos ha
  exact mul_right_cancel₀ hpos.ne' (hm1.trans hm2.symm)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- Any `ℤ`-linear equivalence preserving `d.signedRoots` maps `d.signedRoots` bijectively onto
itself, so its inverse also preserves `d.signedRoots`. -/
theorem symm_preserves_signedRoots (w : F.P ≃ₗ[ℤ] F.P)
    (hroots : ∀ a ∈ d.signedRoots, w a ∈ d.signedRoots) :
    ∀ a ∈ d.signedRoots, w.symm a ∈ d.signedRoots := by
  have hbij : d.signedRoots.image w = d.signedRoots := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hroots a ha
    · rw [Finset.card_image_of_injective _ w.injective]
  intro b hb
  have hb' : b ∈ d.signedRoots.image w := hbij.symm ▸ hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb'
  rwa [w.symm_apply_apply]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem symm_preserves_signedCoroot_pair (w : F.P ≃ₗ[ℤ] F.P)
    (hroots : ∀ a ∈ d.signedRoots, w a ∈ d.signedRoots)
    (hpair : ∀ (x : F.P) {a : F.P}, a ∈ d.signedRoots →
      Lattice.pair (w x) (signedCoroot d (w a)) = Lattice.pair x (signedCoroot d a))
    (x : F.P) {a : F.P} (ha : a ∈ d.signedRoots) :
    Lattice.pair (w.symm x) (signedCoroot d (w.symm a)) = Lattice.pair x (signedCoroot d a) := by
  have h1 := hpair (w.symm x) (symm_preserves_signedRoots w hroots a ha)
  rw [w.apply_symm_apply, w.apply_symm_apply] at h1
  exact h1.symm

omit [Algebra.FiniteType K A] in
/-- **Dominant-chamber Weyl conjugation (`prop:parabolic`, Paragraph 4)**:
every weight `lam : F.P` can be conjugated into the dominant chamber (`d.Dominant (w lam)`) by an
explicit normalizer element `g : G.Point K` implementing a product of simple reflections `w`. -/
theorem exists_weyl_dominant (p : d.RootGroups) (h : p.RootSpaces) (hd : d.NoDouble) (lam : F.P) :
    ∃ (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
      F.Implements g w.toLinearMap ∧
      (∀ a ∈ d.signedRoots, w a ∈ d.signedRoots) ∧
      (∀ x y : F.P, d.metric (w x) (w y) = d.metric x y) ∧
      d.Dominant (w lam) := by
  classical
  have hs := h.support.signed
  let B : ℕ := d.signedRoots.sup (fun s => (Lattice.pair lam (signedCoroot d s)).natAbs)
  let M : ℤ := (d.roots.card : ℤ) * (B : ℤ)
  have hbound : ∀ (w : F.P ≃ₗ[ℤ] F.P),
      (∀ a ∈ d.signedRoots, w a ∈ d.signedRoots) →
      (∀ x y : F.P, d.metric (w x) (w y) = d.metric x y) →
      d.height (w lam) ≤ M := by
    intro w hroots hmet
    have hsum : d.height (w lam) = ∑ r ∈ d.roots, Lattice.pair (w lam) (d.coroot r) := by
      rw [height, twiceRho]
      simp only [Lattice.pair, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum]
    calc ∑ r ∈ d.roots, Lattice.pair (w lam) (d.coroot r)
        ≤ ∑ _r ∈ d.roots, (B : ℤ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrs : r ∈ d.signedRoots := (d.mem_signedRoots r).mpr (Or.inl hr)
          have hwr : w.symm r ∈ d.signedRoots := symm_preserves_signedRoots w hroots r hrs
          have hpeq : Lattice.pair (w lam) (d.coroot r) = Lattice.pair lam (signedCoroot d (w.symm r)) := by
            rw [← signedCoroot_of_mem_roots d hr]
            have h1 := preserves_signedCoroot_pair_of_metric hs w hroots hmet lam hwr
            rw [w.apply_symm_apply] at h1
            exact h1
          rw [hpeq]
          have hle : (Lattice.pair lam (signedCoroot d (w.symm r))).natAbs ≤ B :=
            Finset.le_sup (f := fun s => (Lattice.pair lam (signedCoroot d s)).natAbs) hwr
          have habs : Lattice.pair lam (signedCoroot d (w.symm r)) ≤
              ((Lattice.pair lam (signedCoroot d (w.symm r))).natAbs : ℤ) := Int.le_natAbs
          exact habs.trans (Int.ofNat_le.mpr hle)
      _ = M := by simp [M]
  suffices hrec : ∀ (n : ℕ) (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
      F.Implements g w.toLinearMap →
      (∀ a ∈ d.signedRoots, w a ∈ d.signedRoots) →
      (∀ x y : F.P, d.metric (w x) (w y) = d.metric x y) →
      (M - d.height (w lam)).toNat ≤ n →
      ∃ (g' : G.Point K) (w' : F.P ≃ₗ[ℤ] F.P),
        F.Implements g' w'.toLinearMap ∧
        (∀ a ∈ d.signedRoots, w' a ∈ d.signedRoots) ∧
        (∀ x y : F.P, d.metric (w' x) (w' y) = d.metric x y) ∧
        d.Dominant (w' lam) by
    exact hrec (M - d.height lam).toNat 1 (LinearEquiv.refl ℤ F.P) Implements.one
      (fun _ ha => ha) (fun _ _ => rfl) le_rfl
  intro n
  induction n with
  | zero =>
    intro g w hg hroots hmet hle0
    by_cases hdom : d.Dominant (w lam)
    · exact ⟨g, w, hg, hroots, hmet, hdom⟩
    · exfalso
      rw [h.support.positive.dominant_simple] at hdom
      push Not at hdom
      obtain ⟨α, hαs, hneg⟩ := hdom
      have hα : α ∈ d.roots := (mem_simpleRoots.mp hαs).1
      let w' : F.P ≃ₗ[ℤ] F.P := w.trans (rootReflectionEquiv d hα)
      have hroots' : ∀ a ∈ d.signedRoots, w' a ∈ d.signedRoots := fun a ha =>
        rootReflectionEquiv_preserves_signedRoots hs hα (hroots a ha)
      have hmet' : ∀ x y : F.P, d.metric (w' x) (w' y) = d.metric x y := fun x y => by
        change d.metric (rootReflectionEquiv d hα (w x)) (rootReflectionEquiv d hα (w y)) = _
        rw [rootReflectionEquiv_preserves_metric hs hα, hmet]
      have hht' : d.height (w' lam) = d.height (w lam) - 2 * Lattice.pair (w lam) (d.coroot α) := by
        change d.height (d.rootReflection α (w lam)) = _
        rw [d.reflection_apply, height, sub_pair, smul_pair]
        change d.height (w lam) - Lattice.pair (w lam) (d.coroot α) * d.height α = _
        rw [h.support.height_simple hd hαs]; ring
      have hb1 := hbound w hroots hmet
      have hb2 := hbound w' hroots' hmet'
      omega
  | succ n ih =>
    intro g w hg hroots hmet hle
    by_cases hdom : d.Dominant (w lam)
    · exact ⟨g, w, hg, hroots, hmet, hdom⟩
    · rw [h.support.positive.dominant_simple] at hdom
      push Not at hdom
      obtain ⟨α, hαs, hneg⟩ := hdom
      have hα : α ∈ d.roots := (mem_simpleRoots.mp hαs).1
      let g' : G.Point K := (p.root α hα).n * g
      let w' : F.P ≃ₗ[ℤ] F.P := w.trans (rootReflectionEquiv d hα)
      have hg' : F.Implements g' w'.toLinearMap := by
        change F.Implements ((p.root α hα).n * g) (d.rootReflection α * w.toLinearMap)
        exact Implements.mul (p.root α hα).implements hg
      have hroots' : ∀ a ∈ d.signedRoots, w' a ∈ d.signedRoots := fun a ha =>
        rootReflectionEquiv_preserves_signedRoots hs hα (hroots a ha)
      have hmet' : ∀ x y : F.P, d.metric (w' x) (w' y) = d.metric x y := fun x y => by
        change d.metric (rootReflectionEquiv d hα (w x)) (rootReflectionEquiv d hα (w y)) = _
        rw [rootReflectionEquiv_preserves_metric hs hα, hmet]
      have hht' : d.height (w' lam) = d.height (w lam) - 2 * Lattice.pair (w lam) (d.coroot α) := by
        change d.height (d.rootReflection α (w lam)) = _
        rw [d.reflection_apply, height, sub_pair, smul_pair]
        change d.height (w lam) - Lattice.pair (w lam) (d.coroot α) * d.height α = _
        rw [h.support.height_simple hd hαs]; ring
      have hb1 := hbound w hroots hmet
      have hb2 := hbound w' hroots' hmet'
      exact ih g' w' hg' hroots' hmet' (by omega)

omit [Algebra.FiniteType K A] in
/-- Any element `g ∈ N_G(T)(K)` implementing `w` with `w(Φ^+) ⊆ Φ^+` normalizes `F.U`. -/
private theorem implements_conj_upper_mem (p : d.RootGroups) (h : p.RootSpaces)
    {g : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hg : F.Implements g w.toLinearMap) (hpos : ∀ a ∈ d.roots, w a ∈ d.roots)
    {u : G.Point K} (hu : u ∈ F.U) : g * u * g⁻¹ ∈ F.U := by
  let M := F.plus.toSubmonoid.comap (MulAut.conj g).toMonoidHom
  have hm : u ∈ M := by
    refine (Submonoid.closure_le.mpr ?_ : _ ≤ M) (p.upper hu)
    rintro _ ⟨a, ha, x, rfl⟩
    change g * (p.root a ha).plus.u x * g⁻¹ ∈ F.plus
    let q := (p.root a ha).plus
    have hp : 0 < d.height (w a) := h.support.positive _ (hpos a ha)
    have hz : w a ≠ 0 := fun e => by rw [e, d.height_zero] at hp; exact lt_irrefl _ hp
    have he := (q.moved_scaled g hg).into F.plus h.support hz (by
      intro j hj
      apply h.positive_generated
      change 0 < Lattice.pair _ d.twiceRho
      rw [smul_pair]
      exact mul_pos (by omega) hp) x
    rwa [q.moved_at] at he
  change g * u * g⁻¹ ∈ F.plus at hm
  simpa only [inv_inv] using unipotents_conj (t := g⁻¹) (C := F.plus) hu
    (by simpa only [inv_inv] using hm)

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Every nonzero `T`-weight `a` appearing in `subgroupLie (F.T.half η)` satisfies `0 < ⟨a, η⟩`. -/
private theorem pair_pos_of_mem_subgroupLie_half (η : F.Y) {a : F.P} (ha0 : a ≠ 0)
    {v : G.lie} (hv_mem : v ∈ subgroupLie (F.T.half η)) (hv_ne : v ≠ 0) (hv_wt : F.T.Weight a v) :
    0 < Lattice.pair a η := by
  by_contra hle
  push Not at hle
  have hex : ∃ x : A, v.val.lin x ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv_ne (Subtype.ext (Dual.ext h0))
  obtain ⟨x, hx⟩ := hex
  let s := F.T.diagonal_split
  have hsum : v.val.lin x = ∑ i ∈ s.support x, v.val.lin (s.proj i x) := by
    conv_lhs => rw [← s.sum_proj x]
    exact map_sum v.val.lin (fun i => s.proj i x) (s.support x)
  rw [hsum] at hx
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hi_eq : i = -a := by
    by_contra hne
    have hne0 : a + i ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_right h0)
    obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne0
    have hdiag := F.T.test_eig_iff.mp (s.weight_proj i x) t⁻¹
    rw [map_inv, G.diagonal_apply, character_inv] at hdiag
    have h1 : (localAd (F.T.τ t) v).val.lin (s.proj i x) =
        (character a t : K) * v.val.lin (s.proj i x) := by
      rw [hv_wt t]; rfl
    have h2 : (localAd (F.T.τ t) v).val.lin (s.proj i x) =
        ((character i t)⁻¹ : K) * v.val.lin (s.proj i x) := by
      change v.val.lin ((conjugate (F.T.τ t)⁻¹).pull (s.proj i x)) = _
      rw [hdiag, map_smul, smul_eq_mul, Units.val_inv_eq_inv_val]
    have hch : (character a t : K) = ((character i t)⁻¹ : K) :=
      mul_right_cancel₀ hi (h1.symm.trans h2)
    have hch' : character a t * character i t = 1 := by
      apply Units.ext
      rw [Units.val_mul, hch, inv_mul_cancel₀ (character i t).ne_zero, Units.val_one]
    rw [← character_add, ← character_zero] at hch'
    exact ht hch'
  subst hi_eq
  have hneg_ne : -a ≠ 0 := neg_ne_zero.mpr ha0
  have hneg_nn : 0 ≤ Lattice.pair (-a) η := by rw [neg_pair]; omega
  have hvan : s.proj (-a) x ∈ Hull.ideal (F.T.half η) :=
    F.T.half_vanishing hneg_ne (s.weight_proj (-a) x) hneg_nn
  exact hi (hv_mem (s.proj (-a) x) hvan)

/-- **Left simple-reflection invariance of `principalMinor` when `⟨lam, α^∨⟩ = 0`**:
for any dominant `lam` and simple root `α ∈ Δ` orthogonal to `lam`,
`((p.root α hα).n * g).eval (principalMinor red F d lam hdom) = g.eval (principalMinor red F d lam hdom)`. -/
theorem principalMinor_left_simple_n (red : G.Reductive) (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {lam α : F.P} (hdom : d.Dominant lam) (hαs : α ∈ simpleRoots d.roots)
    (hperp : Lattice.pair lam (d.coroot α) = 0) (g : G.Point K) :
    ((p.root α (mem_simpleRoots.mp hαs).1).n * g).eval (principalMinor red F d lam hdom) =
      g.eval (principalMinor red F d lam hdom) := by
  let := red.domain
  have hα : α ∈ d.roots := (mem_simpleRoots.mp hαs).1
  let rα := p.root α hα
  let xlam := principalMinor red F d lam hdom
  have hm := principalMinor_spec red F d lam hdom
  -- Cocharacter `η_α := 2ρ^∨ - α^∨`: vanishes on `±α`, strictly positive on `Φ^+ \ {α}`, strictly negative on `-(Φ^+ \ {α})`.
  let η : F.Y := d.twiceRho - d.coroot α
  have hη_α : Lattice.pair α η = 0 := by
    rw [pair_sub, show Lattice.pair α d.twiceRho = d.height α from rfl,
      h.support.height_simple hd hαs, (d.reflection α hα).1, sub_self]
  have hη_pos : ∀ β ∈ d.roots, β ≠ α → 0 < Lattice.pair β η := by
    intro β hβ hβα
    have href : d.rootReflection α β ∈ d.roots := h.support.simple_reflects hd hαs hβ hβα.symm
    have hht_ref : 0 < d.height (d.rootReflection α β) := h.support.positive _ href
    have hht_β : 0 < d.height β := h.support.positive _ hβ
    rw [d.reflection_apply, height, sub_pair, smul_pair] at hht_ref
    change 0 < d.height β - Lattice.pair β (d.coroot α) * d.height α at hht_ref
    rw [h.support.height_simple hd hαs] at hht_ref
    rw [pair_sub]; change 0 < d.height β - Lattice.pair β (d.coroot α); omega
  -- Step 1: `F.T.rising η ≤ F.U`.
  have hrising_le_U : F.T.rising η ≤ F.U := by
    have hhalf_le : F.T.half η ≤ F.plus := by
      apply F.T.generate (F.T.half_connected η) (le_inf (F.T.torus_half η) (torus_le_plus F)) ht
      intro a ha0 v hv hv0 hwt
      have hpos_η : 0 < Lattice.pair a η := pair_pos_of_mem_subgroupLie_half η ha0 hv hv0 hwt
      have ha_pos : a ∈ d.roots := by
        rcases h.support a ha0 v hv0 hwt with hp | hn
        · exact hp
        · exfalso
          by_cases heq : -a = α
          · have : a = -α := neg_eq_iff_eq_neg.mp heq
            rw [this, neg_pair, hη_α] at hpos_η; omega
          · have hgt := hη_pos (-a) hn heq
            rw [neg_pair] at hgt; omega
      obtain ⟨c, rfl⟩ := h.plus a ha_pos v hwt
      have hu_in : ∀ y : K, (p.root a ha_pos).plus.u y ∈ F.T.half η ⊓ F.plus := fun y =>
        ⟨F.T.rising_half η ((p.root a ha_pos).plus.contracted η hpos_η y).rising,
          ((p.root a ha_pos).positive y).1⟩
      exact (p.root a ha_pos).plus.velocity hu_in c
    intro u hu
    exact ⟨hhalf_le (F.T.rising_half η hu), F.T.rising_unipotent hu⟩
  -- Step 2: Elements fixed by `F.T.flow η` normalize `F.T.rising η`; applies to `x_α(r)`, `x_{-α}(r)`, `n_α`.
  have hflow_norm : ∀ x : G.Point K, (∀ z : Kˣ, F.T.flow η z x = x) →
      ∀ u ∈ F.T.rising η, x * u * x⁻¹ ∈ F.T.rising η := by
    intro x hx u hu a
    obtain ⟨P, hP0, hPe⟩ := (show F.T.Collapses η u from hu) ((conjugate x⁻¹).pull a)
    refine ⟨P, hP0.trans (Hom.counit _ _), fun z => ?_⟩
    rw [hPe, ← Hom.point_eval, conjugate_at, inv_inv, map_mul, map_mul, map_inv, hx z]
  have hflow_plus : ∀ (r : K) (z : Kˣ), F.T.flow η z (rα.plus.u r) = rα.plus.u r := by
    intro r z
    rw [F.T.flow_eq, rα.plus.scales, character_pair, hη_α, zpow_zero, Units.val_one, one_mul]
  have hflow_minus : ∀ (r : K) (z : Kˣ), F.T.flow η z (rα.minus.u r) = rα.minus.u r := by
    intro r z
    rw [F.T.flow_eq, rα.minus.scales, character_pair, neg_pair, hη_α, neg_zero, zpow_zero,
      Units.val_one, one_mul]
  have hflow_n : ∀ z : Kˣ, F.T.flow η z rα.n = rα.n := by
    intro z
    rw [rα.representative, map_mul, map_mul, hflow_plus, hflow_minus]
  -- Step 3: Every `u ∈ F.U` factors as `u = u' * rα.plus.u r` with `u' ∈ F.T.rising η`.
  have hU_factor : ∀ u ∈ F.U, ∃ u' ∈ F.T.rising η, ∃ r : K, u = u' * rα.plus.u r := by
    let M : Submonoid (G.Point K) :=
      { carrier := {u | ∃ u' ∈ F.T.rising η, ∃ r : K, u = u' * rα.plus.u r}
        one_mem' := ⟨1, (F.T.rising η).one_mem, 0, by rw [rα.plus.zero, mul_one]⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, hu₁, r₁, rfl⟩ ⟨u₂, hu₂, r₂, rfl⟩
          refine ⟨u₁ * (rα.plus.u r₁ * u₂ * (rα.plus.u r₁)⁻¹),
            (F.T.rising η).mul_mem hu₁ (hflow_norm _ (hflow_plus r₁) u₂ hu₂), r₁ + r₂, ?_⟩
          rw [rα.plus.add]; group }
    have hle : Submonoid.closure {u | ∃ β, ∃ hβ : β ∈ d.roots, ∃ y, (p.root β hβ).plus.u y = u} ≤ M := by
      refine Submonoid.closure_le.mpr ?_
      rintro _ ⟨β, hβ, y, rfl⟩
      by_cases hβα : β = α
      · subst hβα
        exact ⟨1, (F.T.rising η).one_mem, y, (one_mul _).symm⟩
      · exact ⟨(p.root β hβ).plus.u y,
          ((p.root β hβ).plus.contracted η (hη_pos β hβ hβα) y).rising, 0,
          by rw [rα.plus.zero, mul_one]⟩
    intro u hu
    exact hle (p.upper hu)
  -- Step 4: Rank-one Gauss identity rearranged: `n_α * x_α(z) = x_α(z⁻¹) * x_{-α}(z) * T(α^∨, z)⁻¹`.
  have hgauss_rearr : ∀ z : Kˣ,
      rα.n * rα.plus.u (z : K) =
        rα.plus.u (↑(z⁻¹) : K) * rα.minus.u (z : K) * (F.T.τ (cocharacter (d.coroot α) z))⁻¹ := by
    intro z
    have hg := rα.gauss z
    have hsc : F.T.τ (cocharacter (d.coroot α) z) * rα.plus.u (↑(z⁻¹) : K) =
        rα.plus.u (z : K) * F.T.τ (cocharacter (d.coroot α) z) := by
      have h1 := rα.plus.scales (cocharacter (d.coroot α) z) (↑(z⁻¹) : K)
      rw [character_pair, (d.reflection α hα).1] at h1
      have hpow : (↑(z ^ (2 : ℤ)) : K) * (↑(z⁻¹) : K) = (z : K) := by
        rw [← Units.val_mul, show z ^ (2 : ℤ) * z⁻¹ = z by
          rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]; group]
      rw [hpow] at h1
      have h2 := congrArg (· * F.T.τ (cocharacter (d.coroot α) z)) h1
      simpa only [inv_mul_cancel_right] using h2
    have hmul : rα.plus.u (↑(z⁻¹) : K) * rα.minus.u (z : K) =
        rα.n * rα.plus.u (z : K) * F.T.τ (cocharacter (d.coroot α) z) := by
      rw [hg]
      have hinv2 : rα.plus.u (↑(z⁻¹) : K) * rα.plus.u (↑(z⁻¹) : K) = 1 := by
        rw [← rα.plus.add, CharTwo.add_self_eq_zero, rα.plus.zero]
      calc rα.plus.u (↑(z⁻¹) : K) *
            (rα.plus.u (↑(z⁻¹) : K) * rα.n * F.T.τ (cocharacter (d.coroot α) z) * rα.plus.u (↑(z⁻¹) : K))
          = (rα.plus.u (↑(z⁻¹) : K) * rα.plus.u (↑(z⁻¹) : K)) * rα.n *
              (F.T.τ (cocharacter (d.coroot α) z) * rα.plus.u (↑(z⁻¹) : K)) := by group
        _ = rα.n * (rα.plus.u (z : K) * F.T.τ (cocharacter (d.coroot α) z)) := by
            rw [hinv2, one_mul, hsc]
        _ = rα.n * rα.plus.u (z : K) * F.T.τ (cocharacter (d.coroot α) z) := by group
    rw [hmul, mul_inv_cancel_right]
  -- Step 5: `G.regularL rα.n xlam = xlam` on all of `G`, tested on `F.U * F.T * F.Uminus`.
  have hfun_eq : G.regularL rα.n xlam = xlam := by
    apply sub_eq_zero.mp
    apply h.dense_product ht
    rintro u hu _ ⟨t, rfl⟩ v hv
    obtain ⟨u', hu', r, rfl⟩ := hU_factor u hu
    -- For fixed `u', t, v`, the map `r ↦ (u' * rα.plus.u r * F.T.τ t * v).eval (G.regularL rα.n xlam - xlam)`
    -- is a polynomial in `r` vanishing on all `z : Kˣ`, hence vanishing at all `r : K`!
    let diff : A := G.regularL rα.n xlam - xlam
    let a_pull : A := G.regularL u'⁻¹ (G.regularR (F.T.τ t * v) diff)
    obtain ⟨P, hP⟩ := rα.plus.regular a_pull
    have hP_eval : ∀ y : K, P.eval y = (u' * rα.plus.u y * F.T.τ t * v).eval diff := fun y => by
      rw [hP y, show a_pull = G.regularL u'⁻¹ (G.regularR (F.T.τ t * v) diff) from rfl,
        ← G.regular_apply, G.regular_left, G.regular_right, inv_inv, G.regular_apply]
      congr 1; group
    have hP0 : P = 0 := by
      apply poly_units_ext
      intro z
      rw [Polynomial.eval_zero, hP_eval (z : K)]
      change (u' * rα.plus.u (z : K) * F.T.τ t * v).eval (G.regularL rα.n xlam - xlam) = 0
      rw [map_sub, ← G.regular_apply, G.regular_left, rα.inv, G.regular_apply]
      -- Compute LHS via `hgauss_rearr` and `hm.at_product`.
      have hU_mul : ∀ {x y : G.Point K}, x ∈ F.U → y ∈ F.U → x * y ∈ F.U := fun hx hy =>
        (Set.ext_iff.mp (d.radicals red).1 _).mpr
          ((F.T.rising d.twiceRho).mul_mem
            ((Set.ext_iff.mp (d.radicals red).1 _).mp hx)
            ((Set.ext_iff.mp (d.radicals red).1 _).mp hy))
      have hUm_mul : ∀ {x y : G.Point K}, x ∈ F.Uminus → y ∈ F.Uminus → x * y ∈ F.Uminus := fun hx hy =>
        (Set.ext_iff.mp (d.radicals red).2 _).mpr
          ((F.T.rising (-d.twiceRho)).mul_mem
            ((Set.ext_iff.mp (d.radicals red).2 _).mp hx)
            ((Set.ext_iff.mp (d.radicals red).2 _).mp hy))
      let tz : TorusPoints K F.rank := (cocharacter (d.coroot α) z)⁻¹ * t
      have hu_left : (rα.n * u' * rα.n⁻¹) * rα.plus.u (↑(z⁻¹) : K) ∈ F.U :=
        hU_mul (hrising_le_U (hflow_norm rα.n hflow_n u' hu')) (rα.positive _)
      have hv_right : (F.T.τ tz)⁻¹ * rα.minus.u (z : K) * F.T.τ tz * v ∈ F.Uminus := by
        have hsc : (F.T.τ tz)⁻¹ * rα.minus.u (z : K) * F.T.τ tz =
            rα.minus.u ((character (-α) tz⁻¹ : K) * (z : K)) := by
          rw [show (F.T.τ tz)⁻¹ = F.T.τ tz⁻¹ from (map_inv _ _).symm,
            show F.T.τ tz = (F.T.τ tz⁻¹)⁻¹ by rw [map_inv, inv_inv]]
          exact rα.minus.scales tz⁻¹ (z : K)
        rw [hsc]
        exact hUm_mul (rα.negative _) hv
      have hre : rα.n * (u' * rα.plus.u (z : K) * F.T.τ t * v) =
          ((rα.n * u' * rα.n⁻¹) * rα.plus.u (↑(z⁻¹) : K)) * F.T.τ tz *
            ((F.T.τ tz)⁻¹ * rα.minus.u (z : K) * F.T.τ tz * v) := by
        have h1 : rα.n * (u' * rα.plus.u (z : K) * F.T.τ t * v) =
            (rα.n * u' * rα.n⁻¹) * (rα.n * rα.plus.u (z : K)) * F.T.τ t * v := by group
        rw [h1, hgauss_rearr z, show F.T.τ tz = (F.T.τ (cocharacter (d.coroot α) z))⁻¹ * F.T.τ t by
          simp only [tz, map_mul, map_inv]]
        group
      rw [hre, hm.at_product hu_left tz hv_right]
      have hu_orig : u' * rα.plus.u (z : K) ∈ F.U :=
        hU_mul (hrising_le_U hu') (rα.positive _)
      rw [hm.at_product hu_orig t hv]
      have hch_eq : character lam tz = character lam t := by
        simp only [tz, character_mul, character_inv, character_pair, hperp, zpow_zero, inv_one, one_mul]
      rw [character_neg, character_neg, hch_eq, sub_self]
    have hval := hP_eval r
    rw [hP0, Polynomial.eval_zero] at hval
    exact hval.symm
  have hev := congrArg (fun a : A => g.eval a) hfun_eq
  rw [← G.regular_apply, G.regular_left, rα.inv, G.regular_apply] at hev
  exact hev

/-- **Uniqueness of the dominant weight in a Weyl orbit AND nonvanishing of `principalMinor` on
its stabilizer**: for any `g ∈ N_G(T)(K)` implementing `w : F.P ≃ₗ[ℤ] F.P` preserving
`d.signedRoots` and signed coroot pairings, if BOTH `lam` and `w lam` are dominant, then:
1. `w lam = lam`, and
2. `g.eval (principalMinor red F d lam hdom) ≠ 0`! -/
theorem dominant_weyl_stabilizer_minor_ne_zero (red : G.Reductive) (p : d.RootGroups)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {lam : F.P} (hdom : d.Dominant lam)
    {g : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hg : F.Implements g w.toLinearMap)
    (hroots : ∀ a ∈ d.signedRoots, w a ∈ d.signedRoots)
    (hpair : ∀ (x : F.P) {a : F.P}, a ∈ d.signedRoots →
      Lattice.pair (w x) (signedCoroot d (w a)) = Lattice.pair x (signedCoroot d a))
    (hdom' : d.Dominant (w lam)) :
    w lam = lam ∧ g.eval (principalMinor red F d lam hdom) ≠ 0 := by
  classical
  let := red.domain
  have hs := h.support.signed
  let invCount (v : F.P ≃ₗ[ℤ] F.P) : ℕ := (d.roots.filter (fun r => -v.symm r ∈ d.roots)).card
  suffices hrec : ∀ (n : ℕ) (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
      F.Implements g w.toLinearMap →
      (∀ a ∈ d.signedRoots, w a ∈ d.signedRoots) →
      (∀ (x : F.P) {a : F.P}, a ∈ d.signedRoots →
        Lattice.pair (w x) (signedCoroot d (w a)) = Lattice.pair x (signedCoroot d a)) →
      d.Dominant (w lam) →
      invCount w = n →
      w lam = lam ∧ g.eval (principalMinor red F d lam hdom) ≠ 0 by
    exact hrec (invCount w) g w hg hroots hpair hdom' rfl
  intro n
  induction n with
  | zero =>
    intro g w hg hroots hpair _ hinv0
    have hsymm_pos : ∀ r ∈ d.roots, w.symm r ∈ d.roots := by
      intro r hr
      have hrs : w.symm r ∈ d.signedRoots :=
        symm_preserves_signedRoots w hroots r ((d.mem_signedRoots r).mpr (Or.inl hr))
      rcases (d.mem_signedRoots (w.symm r)).mp hrs with hp | hn
      · exact hp
      · exfalso
        have hmem : r ∈ d.roots.filter (fun s => -w.symm s ∈ d.roots) :=
          Finset.mem_filter.mpr ⟨hr, hn⟩
        have hpos : 0 < invCount w := Finset.card_pos.mpr ⟨r, hmem⟩
        omega
    have hw_pos : ∀ r ∈ d.roots, w r ∈ d.roots := by
      have hbij : d.roots.image w.symm = d.roots := by
        apply Finset.eq_of_subset_of_card_le
        · intro b hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; exact hsymm_pos a ha
        · rw [Finset.card_image_of_injective _ w.symm.injective]
      intro r hr
      have hr' : r ∈ d.roots.image w.symm := hbij.symm ▸ hr
      obtain ⟨s, hs', hws⟩ := Finset.mem_image.mp hr'
      have : w r = s := by rw [← hws, w.apply_symm_apply]
      rwa [this]
    -- `g` and `g⁻¹` both normalize `F.U`, so by `Implements.fixes_all`, `w = 1`!
    have hg_inv_U : ∀ u ∈ F.U, g⁻¹ * u * g ∈ F.U := by
      intro u hu
      have h1 := implements_conj_upper_mem p h (Implements.inv_equiv hg) hsymm_pos hu
      rwa [inv_inv] at h1
    have hg_U : ∀ u ∈ F.U, g * u * g⁻¹ ∈ F.U :=
      fun u hu => implements_conj_upper_mem p h hg hw_pos hu
    have hw_id : ∀ x : F.P, w x = x :=
      hg.fixes_all w.injective (h.dense_product ht) (p.contracts h.support.positive) hg_inv_U
    refine ⟨hw_id lam, ?_⟩
    -- Prove `G.regularL g⁻¹ x_lam = (g.eval x_lam) • x_lam` on dense `F.U * F.T * F.Uminus`,
    -- then evaluate at `g⁻¹` to get `1 = g.eval x_lam * g⁻¹.eval x_lam`!
    let xlam := principalMinor red F d lam hdom
    have hm := principalMinor_spec red F d lam hdom
    let c : K := g.eval xlam
    have hreg_eq : G.regularL g⁻¹ xlam = c • xlam := by
      apply sub_eq_zero.mp
      apply h.dense_product ht
      rintro u hu _ ⟨t, rfl⟩ v hv
      change (u * F.T.τ t * v).eval (G.regularL g⁻¹ xlam - c • xlam) = 0
      rw [map_sub, ← G.regular_apply, G.regular_left, inv_inv, G.regular_apply,
        map_smul, smul_eq_mul, hm.at_product hu t hv]
      have hre : g * (u * F.T.τ t * v) = (g * u * g⁻¹) * (g * F.T.τ t) * v := by group
      rw [hre]
      have h1 := congrArg (fun a : A => ((g * u * g⁻¹) * (g * F.T.τ t)).eval a) (hm.lower v hv)
      rw [← G.regular_apply, G.regular_right, G.regular_apply] at h1
      rw [h1]
      have h2 := congrArg (fun a : A => (g * F.T.τ t).eval a)
        (hm.upper (g * u * g⁻¹)⁻¹ (unipotents_inv (hg_U u hu)))
      rw [← G.regular_apply, G.regular_left, inv_inv, G.regular_apply] at h2
      rw [h2]
      have h3 := congrArg (fun a : A => g.eval a) (hm.torus t)
      rw [← G.regular_apply, G.regular_right, G.regular_apply, map_smul, smul_eq_mul] at h3
      rw [h3, character_neg, show g.eval xlam = c from rfl]
      ring
    have hev := congrArg (fun a : A => g⁻¹.eval a) hreg_eq
    rw [← G.regular_apply, G.regular_left, inv_inv, G.regular_apply, mul_inv_cancel,
      Point.one_eval, Algebra.algebraMap_self_apply, hm.norm, map_smul, smul_eq_mul] at hev
    intro hc0
    have hc0' : c = 0 := hc0
    rw [hc0', zero_mul] at hev
    exact one_ne_zero hev
  | succ n ih =>
    intro g w hg hroots hpair hdom' hinv
    -- Since `invCount w = n + 1 > 0`, there exists a simple root `α ∈ Δ` with `-w.symm α ∈ d.roots`.
    have hex_simple : ∃ α ∈ simpleRoots d.roots, -w.symm α ∈ d.roots := by
      by_contra hall
      push Not at hall
      have hsimple_pos : ∀ α ∈ simpleRoots d.roots, w.symm α ∈ d.roots := fun α hαs =>
        ((d.mem_signedRoots (w.symm α)).mp
          (symm_preserves_signedRoots w hroots α ((d.mem_signedRoots α).mpr (Or.inl (mem_simpleRoots.mp hαs).1)))).resolve_right
          (hall α hαs)
      have hall_pos : ∀ r ∈ d.roots, w.symm r ∈ d.roots := by
        intro r hr
        have hcl : r ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
          rw [← h.support.positive.simple_closure Finset.Subset.rfl]
          exact AddSubmonoid.subset_closure hr
        have hht_pos : 0 < d.height (w.symm r) := by
          have hnn : ∀ x ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P),
              x ≠ 0 → 0 < d.height (w.symm x) := by
            intro x hx
            induction hx using AddSubmonoid.closure_induction with
            | mem α hαs => intro _; exact h.support.positive _ (hsimple_pos α hαs)
            | zero => intro h0; exact (h0 rfl).elim
            | add x y hx hy ihx ihy =>
              intro hxy
              rw [map_add, height, add_pair]
              by_cases hx0 : x = 0
              · subst hx0; rw [map_zero, zero_pair, zero_add]; exact ihy (by simpa using hxy)
              · by_cases hy0 : y = 0
                · subst hy0; rw [map_zero, zero_pair, add_zero]; exact ihx hx0
                · exact add_pos (ihx hx0) (ihy hy0)
          exact hnn r hcl (d.signedRoot_ne ⟨r, (d.mem_signedRoots r).mpr (Or.inl hr)⟩)
        exact h.support.positive_iff.mpr
          ⟨symm_preserves_signedRoots w hroots r ((d.mem_signedRoots r).mpr (Or.inl hr)), hht_pos⟩
      have hfilt_emp : d.roots.filter (fun r => -w.symm r ∈ d.roots) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr
        exact fun hneg => hs.asymmetric (hall_pos r hr) hneg
      have : invCount w = 0 := by simp [invCount, hfilt_emp]
      omega
    obtain ⟨α, hαs, hα_neg⟩ := hex_simple
    have hα : α ∈ d.roots := (mem_simpleRoots.mp hαs).1
    -- Show `⟨w lam, α^∨⟩ = 0`!
    have hperp_wlam : Lattice.pair (w lam) (d.coroot α) = 0 := by
      have hge : 0 ≤ Lattice.pair (w lam) (d.coroot α) := hdom' α hα
      have hle : Lattice.pair (w lam) (d.coroot α) ≤ 0 := by
        rw [← signedCoroot_of_mem_roots d hα]
        have h1 := symm_preserves_signedCoroot_pair w hroots hpair (w lam)
          ((d.mem_signedRoots α).mpr (Or.inl hα))
        rw [w.symm_apply_apply] at h1
        rw [← h1, signedCoroot_of_neg_mem_roots hs hα_neg, pair_neg]
        have := hdom (-w.symm α) hα_neg
        omega
      omega
    let g' : G.Point K := (p.root α hα).n * g
    let w' : F.P ≃ₗ[ℤ] F.P := w.trans (rootReflectionEquiv d hα)
    have hg' : F.Implements g' w'.toLinearMap := by
      change F.Implements ((p.root α hα).n * g) (d.rootReflection α * w.toLinearMap)
      exact Implements.mul (p.root α hα).implements hg
    have hroots' : ∀ a ∈ d.signedRoots, w' a ∈ d.signedRoots := fun a ha =>
      rootReflectionEquiv_preserves_signedRoots hs hα (hroots a ha)
    have hpair' : ∀ (x : F.P) {a : F.P}, a ∈ d.signedRoots →
        Lattice.pair (w' x) (signedCoroot d (w' a)) = Lattice.pair x (signedCoroot d a) := by
      intro x a ha
      change Lattice.pair (rootReflectionEquiv d hα (w x))
        (signedCoroot d (rootReflectionEquiv d hα (w a))) = _
      rw [preserves_signedCoroot_pair_of_metric hs (rootReflectionEquiv d hα)
        (fun b hb => rootReflectionEquiv_preserves_signedRoots hs hα hb)
        (rootReflectionEquiv_preserves_metric hs hα) (w x) (hroots a ha)]
      exact hpair x ha
    have hw'_lam : w' lam = w lam := by
      change d.rootReflection α (w lam) = w lam
      rw [d.reflection_apply, hperp_wlam, zero_smul, sub_zero]
    -- Compute `invCount w' = invCount w - 1 = n` using the bijection `r ↦ s_α(r)` on `d.roots \ {α}`!
    have hinv' : invCount w' = n := by
      let S := d.roots.filter (fun r => -w.symm r ∈ d.roots)
      let S' := d.roots.filter (fun r => -w'.symm r ∈ d.roots)
      have hα_in_S : α ∈ S := Finset.mem_filter.mpr ⟨hα, hα_neg⟩
      have hcard_eq : S'.card = (S.erase α).card := by
        refine Finset.card_bij (fun r _ => d.rootReflection α r) ?_ ?_ ?_
        · intro r hr
          obtain ⟨hr_pos, hr_inv⟩ := Finset.mem_filter.mp hr
          have hr_ne : r ≠ α := by
            intro hreq
            subst hreq
            have hw'symm : w'.symm r = w.symm (-r) := by
              change w.symm ((rootReflectionEquiv d hα).symm r) = w.symm (-r)
              congr 1; exact d.reflection_neg r hα
            rw [hw'symm, map_neg, neg_neg] at hr_inv
            exact hs.asymmetric hr_inv hα_neg
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨h.support.simple_reflects hd hαs hr_pos hr_ne.symm, ?_⟩⟩
          · intro heq
            have hinv_s : d.rootReflection α (d.rootReflection α r) = r :=
              (rootReflectionEquiv d hα).symm_apply_apply r
            have h1 := congrArg (d.rootReflection α) heq
            rw [hinv_s, d.reflection_neg α hα] at h1
            exact hs.asymmetric hr_pos (by rw [h1, neg_neg]; exact hα)
          · have : w'.symm r = w.symm (d.rootReflection α r) := rfl
            rwa [← this]
        · intro r₁ _ r₂ _ heq
          exact (rootReflectionEquiv d hα).injective heq
        · intro r hr
          obtain ⟨hr_ne, hrS⟩ := Finset.mem_erase.mp hr
          obtain ⟨hr_pos, hr_inv⟩ := Finset.mem_filter.mp hrS
          refine ⟨d.rootReflection α r, Finset.mem_filter.mpr
            ⟨h.support.simple_reflects hd hαs hr_pos hr_ne.symm, ?_⟩, ?_⟩
          · change -w.symm ((rootReflectionEquiv d hα).symm (rootReflectionEquiv d hα r)) ∈ d.roots
            rwa [(rootReflectionEquiv d hα).symm_apply_apply]
          · exact (rootReflectionEquiv d hα).symm_apply_apply r
      change S'.card = n
      have hS_card : S.card = n + 1 := hinv
      rw [hcard_eq, Finset.card_erase_of_mem hα_in_S, hS_card]
      omega
    obtain ⟨hw'_eq, hg'_ne⟩ := ih g' w' hg' hroots' hpair' (hw'_lam.symm ▸ hdom') hinv'
    have hw_eq : w lam = lam := hw'_lam.symm.trans hw'_eq
    have hperp_lam : Lattice.pair lam (d.coroot α) = 0 := hw_eq ▸ hperp_wlam
    refine ⟨hw_eq, ?_⟩
    rw [← principalMinor_left_simple_n red p h ht hd hdom hαs hperp_lam g]
    exact hg'_ne

end WeylInfrastructure

/-! ### Section 2: Transport to `subQ F Φ` and Unconditional Paragraph 4 Weyl Lift -/

section WeylLift

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- `fullModelEquivQ` intertwines `G.polyD.d` with `(subD p h ht hΦ).d`. -/
theorem fullModelEquivQ_d (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (f : G.Q) :
    (subD p h ht (signedRoots_isClosedRootSet d)).d (fullModelEquivQ p h ht f) =
      fullModelEquivQ p h ht (G.polyD.d f) :=
  restricted_substitute_d (subModel p h ht (signedRoots_isClosedRootSet d)) G.model
    (NonUnitalAlgHom.id K G.Aug)
    (LinearEquiv.ofTop _ (subLie_signedRoots_eq_top p h ht)).toLinearMap (fun _ => rfl) f

/-- `fullModelEquivQ` preserves homogeneous degree `q`. -/
theorem fullModelEquivQ_homogeneous (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (q : ℕ) {f : G.Q}
    (hf : f ∈ homogeneousSubmodule G.Index K q) :
    fullModelEquivQ p h ht f ∈ homogeneousSubmodule (SubIndex F d.signedRoots) K q :=
  restrictedEquivQ_homogeneous (subModel p h ht (signedRoots_isClosedRootSet d)) G.model
    (LinearEquiv.ofTop _ (subLie_signedRoots_eq_top p h ht)) q hf

/-- Coordinate vector of `v : G.lie` in `subBasis p h (Finset.Subset.refl d.signedRoots)`. -/
def fullCoords (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (v : G.lie) :
    SubIndex F d.signedRoots → K :=
  fun k => (subBasis p h (Finset.Subset.refl d.signedRoots)).repr
    ⟨v, subLie_signedRoots_eq_top p h ht ▸ Submodule.mem_top⟩ k

/-- Evaluating `fullModelEquivQ p h ht f` at `fullCoords p h ht v` equals `G.model.atVector v f`. -/
theorem fullModelEquivQ_atVector (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (v : G.lie) (f : G.Q) :
    MvPolynomial.aeval (fullCoords p h ht v) (fullModelEquivQ p h ht f) = G.model.atVector v f := by
  have hcomp :
      (MvPolynomial.aeval (fullCoords p h ht v)).comp (fullModelEquivQ p h ht).toAlgHom =
        G.model.atVector v := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fullModelEquivQ, restrictedEquivQ_X,
      map_sum, Restricted.atVector_X]
    have hv_sum : v = ∑ m : SubIndex F d.signedRoots,
        fullCoords p h ht v m • (subBasis p h (Finset.Subset.refl d.signedRoots) m : G.lie) := by
      have h1 := (subBasis p h (Finset.Subset.refl d.signedRoots)).sum_repr
        ⟨v, subLie_signedRoots_eq_top p h ht ▸ Submodule.mem_top⟩
      have h2 := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at h2
      simp only [SetLike.val_smul] at h2
      exact h2.symm
    have hrepr := congrArg (fun x => G.lieBasis.repr x i) hv_sum
    rw [map_sum, Finsupp.finsetSum_apply] at hrepr
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hrepr
    change _ = G.lieBasis.repr v i
    rw [hrepr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_X, aeval_C, Algebra.algebraMap_self_apply]
    rfl
  exact AlgHom.congr_fun hcomp f

/-- Torus action on `fullCoords`: `fullCoords (localAd (F.T.τ t)⁻¹ v) k = χ_{idxWeight k}(t) * fullCoords v k`. -/
theorem fullCoords_localAd_torus_inv (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (t : TorusPoints K F.rank) (v : G.lie)
    (k : SubIndex F d.signedRoots) :
    fullCoords p h ht (localAd (F.T.τ t)⁻¹ v) k =
      (character (idxWeight d.signedRoots k) t : K) * fullCoords p h ht v k := by
  let b := subBasis p h (Finset.Subset.refl d.signedRoots)
  have hwt_basis : ∀ m : SubIndex F d.signedRoots,
      localAd (F.T.τ t)⁻¹ (b m : G.lie) = (character (idxWeight d.signedRoots m) t : K) • (b m : G.lie) := by
    intro m
    cases m with
    | inl idx =>
      rw [show (b (Sum.inl idx) : G.lie) = toralVec F idx from subBasis_apply p h _ _,
        ← map_inv, toralVec_weight F idx t⁻¹, show idxWeight d.signedRoots (Sum.inl idx) = 0 from rfl]
      simp only [character_zero, Units.val_one]
    | inr r =>
      rw [show (b (Sum.inr r) : G.lie) = rootVec p r.val r.property from subBasis_apply p h _ _,
        ← map_inv, rootVec_weight p r.property t⁻¹, character_neg, character_inv, inv_inv]
      rfl
  have hv_sum : v = ∑ m : SubIndex F d.signedRoots, fullCoords p h ht v m • (b m : G.lie) := by
    have h1 := b.sum_repr ⟨v, subLie_signedRoots_eq_top p h ht ▸ Submodule.mem_top⟩
    have h2 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    simp only [SetLike.val_smul] at h2
    exact h2.symm
  have had_sum : (⟨localAd (F.T.τ t)⁻¹ v, subLie_signedRoots_eq_top p h ht ▸ Submodule.mem_top⟩ :
        subLie p (Finset.Subset.refl d.signedRoots)) =
      ∑ m : SubIndex F d.signedRoots,
        ((character (idxWeight d.signedRoots m) t : K) * fullCoords p h ht v m) • b m := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, hwt_basis m, smul_smul, SetLike.val_smul, mul_comm]
  change b.repr _ k = _
  rw [had_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro m _ hmk
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hmk),
      smul_zero]

/-- If `qG : G.Q` is a `T`-eigenvector of weight `μ` under `G.adjoint.act`, then
`fullModelEquivQ p h ht qG ∈ weightPart F d.signedRoots μ`. -/
theorem fullModelEquivQ_mem_weightPart (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) {μ : F.P} {qG : G.Q}
    (hwt : ∀ t : TorusPoints K F.rank, G.adjoint.act (F.T.τ t) qG = (character μ t : K) • qG) :
    fullModelEquivQ p h ht qG ∈ weightPart F d.signedRoots μ := by
  let f : subQ (K := K) F d.signedRoots := fullModelEquivQ p h ht qG
  intro m hm
  by_contra hne
  obtain ⟨t, ht_sep⟩ := Lattice.separate (K := K) (sub_ne_zero.mpr hne)
  -- Compare `aeval x (scale_t f)` and `χ_μ(t) * aeval x f` for every `x : SubIndex F Φ → K`.
  let scale : subQ (K := K) F d.signedRoots →ₐ[K] subQ (K := K) F d.signedRoots :=
    MvPolynomial.aeval (fun k => C (character (idxWeight d.signedRoots k) t : K) * X k)
  have hzero : scale f - C (character μ t : K) * f = 0 := by
    apply mvPolynomial_eq_zero_of_aeval
    intro x
    let v : G.lie := ∑ k : SubIndex F d.signedRoots,
      x k • (subBasis p h (Finset.Subset.refl d.signedRoots) k : G.lie)
    have hv_coords : fullCoords p h ht v = x := by
      funext k
      have hv_eq : (⟨v, subLie_signedRoots_eq_top p h ht ▸ Submodule.mem_top⟩ :
            subLie p (Finset.Subset.refl d.signedRoots)) =
          ∑ j, x j • subBasis p h (Finset.Subset.refl d.signedRoots) j := by
        apply Subtype.ext; rw [Submodule.coe_sum]; rfl
      change (subBasis p h (Finset.Subset.refl d.signedRoots)).repr _ k = x k
      rw [hv_eq, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro j _ hjk
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hjk),
          smul_zero]
    have hcomp_scale : (MvPolynomial.aeval x).comp scale =
        MvPolynomial.aeval (fullCoords p h ht (localAd (F.T.τ t)⁻¹ v)) := by
      apply MvPolynomial.algHom_ext
      intro k
      rw [AlgHom.comp_apply, show scale (X k) = C (character (idxWeight d.signedRoots k) t : K) * X k from aeval_X _ k,
        map_mul, aeval_C, Algebra.algebraMap_self_apply, aeval_X, aeval_X,
        fullCoords_localAd_torus_inv p h ht t v k, hv_coords]
    rw [map_sub, map_mul, aeval_C, Algebra.algebraMap_self_apply,
      show aeval x (scale f) = ((aeval x).comp scale) f from rfl, hcomp_scale,
      fullModelEquivQ_atVector p h ht (localAd (F.T.τ t)⁻¹ v) qG,
      ← hv_coords, fullModelEquivQ_atVector p h ht v qG,
      ← atVector_adjoint_act (F.T.τ t) v qG, hwt t, map_smul, smul_eq_mul, sub_self]
  have hcoeff_scale : (scale f).coeff m = (character (monomialWeight d.signedRoots m) t : K) * f.coeff m := by
    have hmon_scale : ∀ m' : SubIndex F d.signedRoots →₀ ℕ,
        scale (MvPolynomial.monomial m' (f.coeff m')) =
          MvPolynomial.monomial m' ((character (monomialWeight d.signedRoots m') t : K) * f.coeff m') := by
      intro m'
      rw [MvPolynomial.monomial_eq, map_mul, aeval_C, ← C_eq_algebraMap, Finsupp.prod, map_prod]
      have hprod : ∏ k ∈ m'.support, scale (X k ^ m' k) =
          C (character (monomialWeight d.signedRoots m') t : K) *
            ∏ k ∈ m'.support, (X k : subQ (K := K) F d.signedRoots) ^ m' k := by
        have hstep : ∀ s : Finset (SubIndex F d.signedRoots),
            ∏ k ∈ s, scale ((X k : subQ (K := K) F d.signedRoots) ^ m' k) =
              C (character (∑ k ∈ s, (m' k : ℤ) • idxWeight d.signedRoots k) t : K) *
                ∏ k ∈ s, (X k : subQ (K := K) F d.signedRoots) ^ m' k := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp [character_zero]
          | insert k s hks ih =>
            rw [Finset.prod_insert hks, Finset.prod_insert hks, Finset.sum_insert hks,
              character_add, Units.val_mul, map_mul, ih, map_pow,
              show scale (X k) = C (character (idxWeight d.signedRoots k) t : K) * X k from aeval_X _ k,
              mul_pow, ← map_pow, character_smul, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
            ring
        have hwt_sum : monomialWeight d.signedRoots m' =
            ∑ k ∈ m'.support, (m' k : ℤ) • idxWeight d.signedRoots k := by
          unfold monomialWeight
          rw [Finset.sum_subset (Finset.subset_univ m'.support) (fun k _ hk => by
            rw [Finsupp.notMem_support_iff.mp hk]; simp)]
          rw [Fintype.sum_sum_type]
          simp [idxWeight]
        rw [hwt_sum]; exact hstep m'.support
      rw [hprod, ← mul_assoc, mul_comm (C (f.coeff m')), ← map_mul,
        ← Finsupp.prod, ← MvPolynomial.monomial_eq]
    conv_lhs => rw [f.as_sum, map_sum, Finset.sum_congr rfl (fun m' _ => hmon_scale m')]
    rw [MvPolynomial.coeff_sum]
    by_cases hms : m ∈ f.support
    · rw [Finset.sum_eq_single_of_mem m hms]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro m' _ hm'; rw [MvPolynomial.coeff_monomial, ite_eq_right hm']
    · exact (hm (MvPolynomial.notMem_support_iff.mp hms)).elim
  have hc0 := congrArg (fun q => q.coeff m) hzero
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_neg,
    MvPolynomial.coeff_C_mul, hcoeff_scale, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    ← sub_eq_add_neg, ← sub_mul] at hc0
  have hsub0 : (character (monomialWeight d.signedRoots m) t : K) - (character μ t : K) = 0 :=
    (mul_eq_zero.mp hc0).resolve_right hm
  have hch_eq : character (monomialWeight d.signedRoots m) t = character μ t :=
    Units.ext (sub_eq_zero.mp hsub0)
  apply ht_sep
  rw [sub_eq_add_neg, character_add, character_neg, hch_eq, mul_inv_cancel, character_zero]

/-- **Paragraph 4 Unconditional Weyl Lift (`prop:parabolic`, L3509–3518)**:
for ANY connected reductive `G` over algebraically closed char-2 `K`, ANY `lam : F.P` with
`2 • lam ≠ 0` and `2 • lam ∉ d.signedRoots`, and ANY mixed pair `e₀ ∈ mixedPairs d.signedRoots (2 • lam)`,
there exists a global degree-2 cycle `zΦ ∈ Q(Φ)_{2, 2λ}` with `zΦ.coeff (pairMonomial Φ e₀) ≠ 0`! -/
theorem exists_mixed_cycle_full (red : G.Reductive) (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {lam : F.P} (h2ne : 2 • lam ≠ 0) (h2not : 2 • lam ∉ d.signedRoots)
    {e₀ : Sym2 ↥d.signedRoots} (he₀ : e₀ ∈ mixedPairs d.signedRoots (2 • lam)) :
    ∃ zΦ : subQ (K := K) F d.signedRoots,
      zΦ ∈ homogeneousSubmodule (SubIndex F d.signedRoots) K 2 ⊓ weightPart F d.signedRoots (2 • lam) ∧
      (subD p h ht (signedRoots_isClosedRootSet d)).d zΦ = 0 ∧
      zΦ.coeff (pairMonomial d.signedRoots e₀) ≠ 0 := by
  classical
  let := red.domain
  have hs := h.support.signed
  induction e₀ using Sym2.ind with
  | _ a b =>
    obtain ⟨hab_ne, hab_sum⟩ := mem_mixedPairs.mp he₀
    have hab_ne' : a.val ≠ b.val := fun hv => hab_ne (Subtype.ext hv)
    -- Step 1: Conjugate `lam` to dominant `lamP := w lam` via `w_dot ∈ N_G(T)(K)`.
    obtain ⟨w_dot, w, hw_imp, hw_roots, hw_met, hdom⟩ := exists_weyl_dominant p h hd lam
    let lamP : F.P := w lam
    let a' : F.P := w a.val
    let b' : F.P := w b.val
    have ha'_s : a' ∈ d.signedRoots := hw_roots a.val a.property
    have hb'_s : b' ∈ d.signedRoots := hw_roots b.val b.property
    have hab'_ne : a' ≠ b' := fun he => hab_ne' (w.injective he)
    have hab'_sum : a' + b' = 2 • lamP := by
      change w a.val + w b.val = 2 • w lam
      rw [← map_add, hab_sum, map_nsmul]
    have h2lamP_ne : 2 • lamP ≠ 0 := fun h0 => h2ne (w.injective (by rw [map_nsmul, map_zero]; exact h0))
    have h2lamP_not : 2 • lamP ∉ d.signedRoots := fun hm =>
      h2not (by
        have h1 := symm_preserves_signedRoots w hw_roots (2 • lamP) hm
        rwa [map_nsmul, w.symm_apply_apply] at h1)
    obtain ⟨hperp_ab', hperp_ba', hla', hlb', _⟩ :=
      pair_eq_zero_of_add_eq_two_mul hs hd ha'_s hb'_s hab'_ne hab'_sum h2lamP_ne
    -- Step 2: Both `a'` and `b'` are POSITIVE roots (`∈ d.roots`), strongly orthogonal (`a' ± b' ∉ Φ`).
    have ha' : a' ∈ d.roots := by
      rcases (d.mem_signedRoots a').mp ha'_s with hp | hn
      · exact hp
      · exfalso
        rw [signedCoroot_of_neg_mem_roots hs hn, pair_neg] at hla'
        have : 0 ≤ Lattice.pair lamP (d.coroot (-a')) := hdom (-a') hn
        omega
    have hb' : b' ∈ d.roots := by
      rcases (d.mem_signedRoots b').mp hb'_s with hp | hn
      · exact hp
      · exfalso
        rw [signedCoroot_of_neg_mem_roots hs hn, pair_neg] at hlb'
        have : 0 ≤ Lattice.pair lamP (d.coroot (-b')) := hdom (-b') hn
        omega
    have hla'_pos : Lattice.pair lamP (d.coroot a') = 1 := by rwa [signedCoroot_of_mem_roots d ha'] at hla'
    have hlb'_pos : Lattice.pair lamP (d.coroot b') = 1 := by rwa [signedCoroot_of_mem_roots d hb'] at hlb'
    have hperp_ab'_pos : Lattice.pair a' (d.coroot b') = 0 := by rwa [signedCoroot_of_mem_roots d hb'] at hperp_ab'
    have hperp_ba'_pos : Lattice.pair b' (d.coroot a') = 0 := by rwa [signedCoroot_of_mem_roots d ha'] at hperp_ba'
    have hsum'_not : a' + b' ∉ d.signedRoots := hab'_sum.symm ▸ h2lamP_not
    have hsub'_not : a' - b' ∉ d.signedRoots := by
      intro hmem
      have href := signedReflection_mem_signedRoots hs hb'_s hmem
      have hpair_sub : Lattice.pair (a' - b') (signedCoroot d b') = -2 := by
        rw [sub_pair, hperp_ab', pair_signedCoroot_self hs hb'_s]; omega
      rw [signedReflection_apply, hpair_sub] at href
      have heq : a' - b' - (-2 : ℤ) • b' = a' + b' := by rw [neg_smul, two_zsmul]; abel
      exact hsum'_not (heq ▸ href)
    -- Step 3: Obtain `r : d.CascadeParameters`, prove `lamP ∈ d.Γ`, and show `(n_{a'} * n_{b'} * r.n).eval x_{lamP} ≠ 0`!
    obtain ⟨r⟩ := d.cascadeParameters_exist red
    have hform := r.formulas red
    obtain ⟨hrn_inv, _, _, _⟩ := r.manuscript red
    have hrn_sq : r.n * r.n = 1 := by simpa [sq] using hrn_inv
    have hrn_inv_eq : r.n⁻¹ = r.n := inv_eq_of_mul_eq_one_right hrn_sq
    have hopp : d.Opposes := h.opposition ht
    have hrep_w0 := h.longestRepresentative ht
    have hw0_roots : ∀ x ∈ d.signedRoots, d.w₀ x ∈ d.signedRoots := fun x hx => by
      rcases (d.mem_signedRoots x).mp hx with hp | hn
      · exact (d.mem_signedRoots _).mpr (Or.inr (hopp x hp))
      · have h1 := hopp (-x) hn
        rw [map_neg, neg_neg] at h1
        exact (d.mem_signedRoots _).mpr (Or.inl h1)
    have hw0_pair : ∀ (x : F.P) {c : F.P}, c ∈ d.signedRoots →
        Lattice.pair (d.w₀ x) (signedCoroot d (d.w₀ c)) = Lattice.pair x (signedCoroot d c) := by
      intro x c hc
      rcases (d.mem_signedRoots c).mp hc with hp | hn
      · have hneg : -d.w₀ c ∈ d.roots := hopp c hp
        rw [signedCoroot_of_mem_roots d hp, signedCoroot_of_neg_mem_roots hs hneg, pair_neg,
          ← neg_pair, hopp.pair hrep_w0 x c hp]
      · have hpos' : d.w₀ c ∈ d.roots := by
          have := hopp (-c) hn; rwa [map_neg, neg_neg] at this
        rw [signedCoroot_of_neg_mem_roots hs hn, signedCoroot_of_mem_roots d hpos', pair_neg]
        have h1 := hopp.pair hrep_w0 x (-c) hn
        rw [map_neg, neg_neg] at h1
        rw [← h1, neg_pair, neg_neg]
    -- Show `lamP ∈ d.Γ` via `dominant_weyl_stabilizer_minor_ne_zero` on `w_inv := s_{a'} * s_{b'}` followed by `d.w₀`.
    have hsab_neg : rootReflectionEquiv d ha' (rootReflectionEquiv d hb' lamP) = -lamP := by
      rw [rootReflectionEquiv_apply, rootReflectionEquiv_apply, d.reflection_apply, d.reflection_apply,
        sub_pair, hlb'_pos, one_smul, hla'_pos, hperp_ba'_pos, sub_zero, one_smul]
      have hsub2 : lamP - b' - a' = lamP - (a' + b') := by abel
      rw [hsub2, hab'_sum, two_smul]; abel
    let w_inv : F.P ≃ₗ[ℤ] F.P :=
      ((rootReflectionEquiv d hb').trans (rootReflectionEquiv d ha')).trans d.w₀
    let g_inv : G.Point K := r.n * ((p.root a' ha').n * (p.root b' hb').n)
    have hlamP_Γ : lamP ∈ d.Γ := by
      have hg_inv : F.Implements g_inv w_inv.toLinearMap :=
        Implements.mul hform.representative
          (Implements.mul (p.root a' ha').implements (p.root b' hb').implements)
      have hw_inv_roots : ∀ x ∈ d.signedRoots, w_inv x ∈ d.signedRoots := fun x hx =>
        hw0_roots _ (rootReflectionEquiv_preserves_signedRoots hs ha'
          (rootReflectionEquiv_preserves_signedRoots hs hb' hx))
      have hw_inv_pair : ∀ (x : F.P) {c : F.P}, c ∈ d.signedRoots →
          Lattice.pair (w_inv x) (signedCoroot d (w_inv c)) = Lattice.pair x (signedCoroot d c) := by
        intro x c hc
        have h1 := rootReflectionEquiv_preserves_signedRoots hs hb' hc
        have h2 := rootReflectionEquiv_preserves_signedRoots hs ha' h1
        change Lattice.pair (d.w₀ (rootReflectionEquiv d ha' (rootReflectionEquiv d hb' x)))
          (signedCoroot d (d.w₀ (rootReflectionEquiv d ha' (rootReflectionEquiv d hb' c)))) = _
        rw [hw0_pair _ h2,
          preserves_signedCoroot_pair_of_metric hs (rootReflectionEquiv d ha')
            (fun _ h' => rootReflectionEquiv_preserves_signedRoots hs ha' h')
            (rootReflectionEquiv_preserves_metric hs ha') _ h1,
          preserves_signedCoroot_pair_of_metric hs (rootReflectionEquiv d hb')
            (fun _ h' => rootReflectionEquiv_preserves_signedRoots hs hb' h')
            (rootReflectionEquiv_preserves_metric hs hb') x hc]
      have hw_inv_lam : w_inv lamP = -d.w₀ lamP := by
        change d.w₀ (rootReflectionEquiv d ha' (rootReflectionEquiv d hb' lamP)) = -d.w₀ lamP
        rw [hsab_neg, map_neg]
      have heq := (dominant_weyl_stabilizer_minor_ne_zero red p h ht hd hdom
        hg_inv hw_inv_roots hw_inv_pair (hw_inv_lam.symm ▸ dominant_star red F d hdom)).1
      rw [hw_inv_lam] at heq
      exact (d.mem_Γ lamP).mpr heq.symm
    have hw0_lamP : d.w₀ lamP = -lamP := by
      have h1 := (d.mem_Γ lamP).mp hlamP_Γ
      rw [← neg_neg (d.w₀ lamP), ← h1]
    -- Show `c := ((p.root a' ha').n * (p.root b' hb').n * r.n).eval (principalMinor red F d lamP hdom) ≠ 0`!
    let w_chk : F.P ≃ₗ[ℤ] F.P :=
      d.w₀.trans ((rootReflectionEquiv d hb').trans (rootReflectionEquiv d ha'))
    let g_chk : G.Point K := (p.root a' ha').n * (p.root b' hb').n * r.n
    have hc_ne : g_chk.eval (principalMinor red F d lamP hdom) ≠ 0 := by
      have hg_chk : F.Implements g_chk w_chk.toLinearMap := by
        have h1 := Implements.mul (Implements.mul (p.root a' ha').implements (p.root b' hb').implements)
          hform.representative
        exact h1
      have hw_chk_roots : ∀ x ∈ d.signedRoots, w_chk x ∈ d.signedRoots := fun x hx =>
        rootReflectionEquiv_preserves_signedRoots hs ha'
          (rootReflectionEquiv_preserves_signedRoots hs hb' (hw0_roots x hx))
      have hw_chk_pair : ∀ (x : F.P) {c : F.P}, c ∈ d.signedRoots →
          Lattice.pair (w_chk x) (signedCoroot d (w_chk c)) = Lattice.pair x (signedCoroot d c) := by
        intro x c hc
        have h1 := hw0_roots c hc
        have h2 := rootReflectionEquiv_preserves_signedRoots hs hb' h1
        change Lattice.pair (rootReflectionEquiv d ha' (rootReflectionEquiv d hb' (d.w₀ x)))
          (signedCoroot d (rootReflectionEquiv d ha' (rootReflectionEquiv d hb' (d.w₀ c)))) = _
        rw [preserves_signedCoroot_pair_of_metric hs (rootReflectionEquiv d ha')
            (fun _ h' => rootReflectionEquiv_preserves_signedRoots hs ha' h')
            (rootReflectionEquiv_preserves_metric hs ha') _ h2,
          preserves_signedCoroot_pair_of_metric hs (rootReflectionEquiv d hb')
            (fun _ h' => rootReflectionEquiv_preserves_signedRoots hs hb' h')
            (rootReflectionEquiv_preserves_metric hs hb') _ h1,
          hw0_pair x hc]
      have hw_chk_lam : w_chk lamP = lamP := by
        change rootReflectionEquiv d ha' (rootReflectionEquiv d hb' (d.w₀ lamP)) = lamP
        rw [hw0_lamP, map_neg, map_neg, hsab_neg, neg_neg]
      exact (dominant_weyl_stabilizer_minor_ne_zero red p h ht hd hdom
        hg_chk hw_chk_roots hw_chk_pair (hw_chk_lam.symm ▸ hdom)).2
    -- Step 4: Strong orthogonality gives full commutation between rank-1 subgroups for `a'` and `b'`.
    have hno_comb : ∀ (sa sb : ℤ), (sa = 1 ∨ sa = -1) → (sb = 1 ∨ sb = -1) →
        ∀ (i j : ℕ), 0 < i → 0 < j → ∀ v : G.lie,
          F.T.Weight ((i : ℤ) • (sa • a') + (j : ℤ) • (sb • b')) v → v = 0 := by
      intro sa sb hsa hsb i j hi hj v hv
      by_contra hv0
      let r0 : F.P := (i : ℤ) • (sa • a') + (j : ℤ) • (sb • b')
      have hpa : Lattice.pair r0 (signedCoroot d a') = 2 * ((i : ℤ) * sa) := by
        simp only [r0, add_pair, smul_pair, pair_signedCoroot_self hs ha'_s, hperp_ba', mul_zero, add_zero]
        ring
      have hpb : Lattice.pair r0 (signedCoroot d b') = 2 * ((j : ℤ) * sb) := by
        simp only [r0, add_pair, smul_pair, pair_signedCoroot_self hs hb'_s, hperp_ab', mul_zero, zero_add]
        ring
      have hr0_ne : r0 ≠ 0 := by
        intro h0
        rw [h0, zero_pair] at hpa
        rcases hsa with rfl | rfl <;> omega
      have hr0_mem : r0 ∈ d.signedRoots := (d.mem_signedRoots r0).mpr (h.support r0 hr0_ne v hv0 hv)
      have hbda := abs_pair_le_three hs hd hr0_mem ha'_s
      have hbdb := abs_pair_le_three hs hd hr0_mem hb'_s
      have hi1 : i = 1 := by rcases hsa with rfl | rfl <;> omega
      have hj1 : j = 1 := by rcases hsb with rfl | rfl <;> omega
      subst hi1; subst hj1
      rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
      · exact hsum'_not (by simpa [r0] using hr0_mem)
      · exact hsub'_not (by simpa [r0, sub_eq_add_neg] using hr0_mem)
      · have hneg := d.signed_neg hr0_mem
        have heq : -r0 = a' - b' := by simp [r0]; abel
        exact hsub'_not (heq ▸ hneg)
      · have hneg := d.signed_neg hr0_mem
        have heq : -r0 = a' + b' := by simp [r0]; abel
        exact hsum'_not (heq ▸ hneg)
    let ra' := p.root a' ha'
    let rb' := p.root b' hb'
    have hcomm_pp (x y : K) : Commute (ra'.plus.u x) (rb'.plus.u y) :=
      ra'.plus.commutes rb'.plus (fun i j hi hj v hv =>
        hno_comb 1 1 (Or.inl rfl) (Or.inl rfl) i j hi hj v (by simpa using hv)) x y
    have hcomm_pm (x y : K) : Commute (ra'.plus.u x) (rb'.minus.u y) :=
      ra'.plus.commutes rb'.minus (fun i j hi hj v hv =>
        hno_comb 1 (-1) (Or.inl rfl) (Or.inr rfl) i j hi hj v (by simpa using hv)) x y
    have hcomm_mp (x y : K) : Commute (ra'.minus.u x) (rb'.plus.u y) :=
      ra'.minus.commutes rb'.plus (fun i j hi hj v hv =>
        hno_comb (-1) 1 (Or.inr rfl) (Or.inl rfl) i j hi hj v (by simpa using hv)) x y
    have hcomm_pn (x : K) : Commute (ra'.plus.u x) rb'.n := by
      rw [rb'.representative]
      exact ((hcomm_pp x 1).mul_right (hcomm_pm x 1)).mul_right (hcomm_pp x 1)
    have hcomm_np (y : K) : Commute ra'.n (rb'.plus.u y) := by
      rw [ra'.representative]
      exact ((hcomm_pp 1 y).mul_left (hcomm_mp 1 y)).mul_left (hcomm_pp 1 y)
    have hcomm_tp (z : Kˣ) (y : K) :
        Commute (F.T.τ (cocharacter (d.coroot a') z)) (rb'.plus.u y) := by
      have h1 := rb'.plus.scales (cocharacter (d.coroot a') z) y
      rw [character_pair, hperp_ba'_pos, zpow_zero, Units.val_one, one_mul] at h1
      have h2 := congrArg (· * F.T.τ (cocharacter (d.coroot a') z)) h1
      exact (by simpa only [inv_mul_cancel_right] using h2 : _ = _)
    have hcomm_tm (z : Kˣ) (y : K) :
        Commute (F.T.τ (cocharacter (d.coroot a') z)) (rb'.minus.u y) := by
      have h1 := rb'.minus.scales (cocharacter (d.coroot a') z) y
      rw [character_pair, neg_pair, hperp_ba'_pos, neg_zero,
        zpow_zero, Units.val_one, one_mul] at h1
      have h2 := congrArg (· * F.T.τ (cocharacter (d.coroot a') z)) h1
      exact (by simpa only [inv_mul_cancel_right] using h2 : _ = _)
    have hcomm_tn (z : Kˣ) :
        Commute (F.T.τ (cocharacter (d.coroot a') z)) rb'.n := by
      rw [rb'.representative]
      exact ((hcomm_tp z 1).mul_right (hcomm_tm z 1)).mul_right (hcomm_tp z 1)
    have hcomm_pt (x : K) (z : Kˣ) :
        Commute (ra'.plus.u x) (F.T.τ (cocharacter (d.coroot b') z)) := by
      have h1 := ra'.plus.scales (cocharacter (d.coroot b') z) x
      rw [character_pair, hperp_ab'_pos, zpow_zero, Units.val_one, one_mul] at h1
      have h2 := congrArg (· * F.T.τ (cocharacter (d.coroot b') z)) h1
      exact (by simpa only [inv_mul_cancel_right] using h2 : _ = _).symm
    -- Step 5: Evaluate `a_{lamP}` along `f t := ra'.minus.u t * rb'.minus.u t`!
    let alamP := extremalCoeff red F d r lamP hdom
    let xlamP := principalMinor red F d lamP hdom
    let c : K := g_chk.eval xlamP
    let f : K → G.Point K := fun t => ra'.minus.u t * rb'.minus.u t
    have hf_vel : HasVelocity f (rootVec p a' ha'_s + rootVec p b' hb'_s) := by
      have h1 : HasVelocity (fun t => ra'.minus.u t) (rootVec p a' ha'_s) := by
        rw [ParabolicSubalgebra.rootVec_of_pos p ha']
        simpa only [one_mul, one_smul] using HasVelocity.parameter ra'.minus 1
      have h2 : HasVelocity (fun t => rb'.minus.u t) (rootVec p b' hb'_s) := by
        rw [ParabolicSubalgebra.rootVec_of_pos p hb']
        simpa only [one_mul, one_smul] using HasVelocity.parameter rb'.minus 1
      exact h1.mul h2
    have hf_eval_units : ∀ z : Kˣ, (f (z : K)).eval alamP = (z : K) ^ 2 * c := by
      intro z
      rw [extremalCoeff_eval]
      let u1 : G.Point K := ra'.plus.u (↑(z⁻¹) : K) * rb'.plus.u (↑(z⁻¹) : K)
      let t1 : TorusPoints K F.rank := cocharacter (d.coroot a') z * cocharacter (d.coroot b') z
      have hu1_U : u1 ∈ F.U :=
        (Set.ext_iff.mp (d.radicals red).1 _).mpr
          ((F.T.rising d.twiceRho).mul_mem
            ((Set.ext_iff.mp (d.radicals red).1 _).mp (ra'.positive _))
            ((Set.ext_iff.mp (d.radicals red).1 _).mp (rb'.positive _)))
      have hu1_conj : r.n⁻¹ * u1 * r.n ∈ F.Uminus := by
        refine ⟨(hform.opposite u1).mp hu1_U.1, ?_⟩
        obtain ⟨m, hm⟩ := hu1_U.2
        refine ⟨m, ?_⟩
        have hcp : ∀ k : ℕ, (r.n⁻¹ * u1 * r.n) ^ k = r.n⁻¹ * u1 ^ k * r.n := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, ih]; group
        rw [hcp, hm, mul_one, inv_mul_cancel]
      obtain ⟨t1', ht1', hch1⟩ := hform.representative t1
      have hprod_re : ra'.minus.u (z : K) * rb'.minus.u (z : K) * r.n =
          u1 * (g_chk * F.T.τ t1') * (r.n⁻¹ * u1 * r.n) := by
        rw [ra'.gauss z, rb'.gauss z]
        have hre1 :
            (ra'.plus.u (↑(z⁻¹) : K) * ra'.n * F.T.τ (cocharacter (d.coroot a') z) * ra'.plus.u (↑(z⁻¹) : K)) *
            (rb'.plus.u (↑(z⁻¹) : K) * rb'.n * F.T.τ (cocharacter (d.coroot b') z) * rb'.plus.u (↑(z⁻¹) : K)) =
            u1 * (ra'.n * rb'.n) * F.T.τ t1 * u1 := by
          simp only [u1, t1, map_mul]
          calc
            (ra'.plus.u (↑(z⁻¹) : K) * ra'.n * F.T.τ (cocharacter (d.coroot a') z) * ra'.plus.u (↑(z⁻¹) : K)) *
              (rb'.plus.u (↑(z⁻¹) : K) * rb'.n * F.T.τ (cocharacter (d.coroot b') z) * rb'.plus.u (↑(z⁻¹) : K))
              = ra'.plus.u (↑(z⁻¹) : K) * (ra'.n * (F.T.τ (cocharacter (d.coroot a') z) *
                  (ra'.plus.u (↑(z⁻¹) : K) * rb'.plus.u (↑(z⁻¹) : K)) * rb'.n) *
                  F.T.τ (cocharacter (d.coroot b') z)) * rb'.plus.u (↑(z⁻¹) : K) := by group
            _ = ra'.plus.u (↑(z⁻¹) : K) * (ra'.n * (F.T.τ (cocharacter (d.coroot a') z) *
                  (rb'.plus.u (↑(z⁻¹) : K) * ra'.plus.u (↑(z⁻¹) : K)) * rb'.n) *
                  F.T.τ (cocharacter (d.coroot b') z)) * rb'.plus.u (↑(z⁻¹) : K) := by
                rw [(hcomm_pp _ _).eq]
            _ = ra'.plus.u (↑(z⁻¹) : K) * (ra'.n * ((F.T.τ (cocharacter (d.coroot a') z) *
                  rb'.plus.u (↑(z⁻¹) : K)) * (ra'.plus.u (↑(z⁻¹) : K) * rb'.n)) *
                  F.T.τ (cocharacter (d.coroot b') z)) * rb'.plus.u (↑(z⁻¹) : K) := by group
            _ = ra'.plus.u (↑(z⁻¹) : K) * (ra'.n * ((rb'.plus.u (↑(z⁻¹) : K) *
                  F.T.τ (cocharacter (d.coroot a') z)) * (rb'.n * ra'.plus.u (↑(z⁻¹) : K))) *
                  F.T.τ (cocharacter (d.coroot b') z)) * rb'.plus.u (↑(z⁻¹) : K) := by
                rw [(hcomm_tp z _).eq, (hcomm_pn _).eq]
            _ = ra'.plus.u (↑(z⁻¹) : K) * ((ra'.n * rb'.plus.u (↑(z⁻¹) : K)) *
                  (F.T.τ (cocharacter (d.coroot a') z) * rb'.n) *
                  (ra'.plus.u (↑(z⁻¹) : K) * F.T.τ (cocharacter (d.coroot b') z))) *
                  rb'.plus.u (↑(z⁻¹) : K) := by group
            _ = ra'.plus.u (↑(z⁻¹) : K) * ((rb'.plus.u (↑(z⁻¹) : K) * ra'.n) *
                  (rb'.n * F.T.τ (cocharacter (d.coroot a') z)) *
                  (F.T.τ (cocharacter (d.coroot b') z) * ra'.plus.u (↑(z⁻¹) : K))) *
                  rb'.plus.u (↑(z⁻¹) : K) := by
                rw [(hcomm_np _).eq, (hcomm_tn z).eq, (hcomm_pt _ z).eq]
            _ = (ra'.plus.u (↑(z⁻¹) : K) * rb'.plus.u (↑(z⁻¹) : K)) * (ra'.n * rb'.n) *
                  (F.T.τ (cocharacter (d.coroot a') z) * F.T.τ (cocharacter (d.coroot b') z)) *
                  (ra'.plus.u (↑(z⁻¹) : K) * rb'.plus.u (↑(z⁻¹) : K)) := by group
        rw [hre1, ← ht1']
        change u1 * (ra'.n * rb'.n) * F.T.τ t1 * u1 * r.n =
          u1 * (ra'.n * rb'.n * r.n * (r.n⁻¹ * F.T.τ t1 * r.n)) * (r.n⁻¹ * u1 * r.n)
        group
      change (ra'.minus.u (z : K) * rb'.minus.u (z : K) * r.n).eval xlamP = _
      rw [hprod_re]
      have hm := principalMinor_spec red F d lamP hdom
      have h1 := congrArg (fun a : A => (u1 * (g_chk * F.T.τ t1')).eval a) (hm.lower _ hu1_conj)
      rw [← G.regular_apply, G.regular_right, G.regular_apply] at h1
      rw [h1]
      have h2 := congrArg (fun a : A => (g_chk * F.T.τ t1').eval a) (hm.upper u1⁻¹ (unipotents_inv hu1_U))
      rw [← G.regular_apply, G.regular_left, inv_inv, G.regular_apply] at h2
      rw [h2]
      have h3 := congrArg (fun a : A => g_chk.eval a) (hm.torus t1')
      rw [← G.regular_apply, G.regular_right, G.regular_apply, map_smul, smul_eq_mul] at h3
      rw [h3]
      have hch_val : (character (-lamP) t1' : K) = (z : K) ^ 2 := by
        rw [← hch1 (-lamP), map_neg]
        change (character (-(d.w₀ lamP)) t1 : K) = (z : K) ^ 2
        rw [hw0_lamP, neg_neg]
        simp only [t1, character_mul, character_pair, hla'_pos, hlb'_pos,
          zpow_one, Units.val_mul, pow_two]
      rw [hch_val]
    -- Step 6: Deduce `(d.degree lamP).toNat = 2` and `G.model.atVector (E_{-a'} + E_{-b'}) p_{lamP} = c ≠ 0`!
    let deg := (d.degree lamP).toNat
    let p_lamP : G.Q := initialForm red F d r hdom
    have hmem_deg : alamP ∈ G.m ^ deg := (extremalCoeff_order red F d r hdom).1
    have hp_lead : RationalPath.Leading deg (fun t => (f t).eval alamP)
        (G.model.atVector (rootVec p a' ha'_s + rootVec p b' hb'_s) p_lamP) := by
      obtain ⟨P, hP_eq, hP_lead⟩ := HasVelocity.symbol hmem_deg
      have hP_init : P = p_lamP := by
        apply (G.fromPolynomial_bijective red.smooth).1
        change G.fromPolynomial P = G.fromPolynomial (G.initial red.smooth alamP hmem_deg)
        unfold AffineGroup.initial
        rw [hP_eq, G.fromPolynomial_adicIso]
      rw [← hP_init]
      exact hP_lead f _ hf_vel
    have hp_ne0 : p_lamP ≠ 0 := by
      intro h0
      have h1 := initialForm_at_X red F d r hdom
      change G.model.atVector r.X p_lamP = 1 at h1
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hp_wt : ∀ t : TorusPoints K F.rank,
        G.adjoint.act (F.T.τ t) p_lamP = (character (2 • lamP) t : K) • p_lamP := by
      intro t
      have h1 := initialForm_torus_weight red F d r hdom t
      rwa [hw0_lamP, neg_neg, ← two_smul ℕ lamP] at h1
    have hdeg_ne0 : deg ≠ 0 := by
      intro h0
      have hhom : p_lamP ∈ homogeneousSubmodule G.Index K 0 := h0 ▸ initialForm_homogeneous red F d r hdom
      have hp_eq := fullModelEquivQ_mem_weightPart p h ht hp_wt
      have hp_hom0 := fullModelEquivQ_homogeneous p h ht 0 hhom
      have hf_zero : fullModelEquivQ p h ht p_lamP = 0 := by
        apply MvPolynomial.ext; intro m
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_contra hne
        have hm0 : m = 0 := by
          have hd0 : (Finsupp.weight 1) m = 0 := hp_hom0 hne
          ext k; by_contra hmk
          have hpos : 0 < m.sum (fun _ n => n) := by
            rw [Finsupp.sum]
            exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hmk)
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hmk))
          rw [Finsupp.weight_apply] at hd0
          simp at hd0
          exact absurd (by change m.sum (fun _ n => n) = 0; exact hd0) (Nat.ne_of_gt hpos)
        have hwm := hp_eq m hne
        rw [hm0, monomialWeight_zero] at hwm
        exact h2lamP_ne hwm.symm
      exact hp_ne0 ((fullModelEquivQ p h ht).injective (hf_zero.trans (map_zero _).symm))
    have hdeg_ne1 : deg ≠ 1 := by
      intro h1
      have hhom : p_lamP ∈ homogeneousSubmodule G.Index K 1 := h1 ▸ initialForm_homogeneous red F d r hdom
      have hf_zero : fullModelEquivQ p h ht p_lamP = 0 :=
        (eq_C_mul_cVar_of_deg_one h2lamP_ne (fullModelEquivQ_homogeneous p h ht 1 hhom)
          (fullModelEquivQ_mem_weightPart p h ht hp_wt)).2 h2lamP_not
      exact hp_ne0 ((fullModelEquivQ p h ht).injective (hf_zero.trans (map_zero _).symm))
    have hdeg_le2 : deg ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨P, Q, hQ0, _, hPQ⟩ := hp_lead
      have hpoly_eq : Q * Polynomial.C c = Polynomial.X ^ (deg - 2) * P := by
        apply poly_units_ext
        intro z
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        have hz := hPQ (z : K)
        dsimp only at hz
        rw [hf_eval_units z] at hz
        have hpow_split : (z : K) ^ deg = (z : K) ^ 2 * (z : K) ^ (deg - 2) := by
          rw [← pow_add, show 2 + (deg - 2) = deg by omega]
        rw [hpow_split] at hz
        apply mul_left_cancel₀ (pow_ne_zero 2 z.ne_zero)
        calc (z : K) ^ 2 * (Q.eval (z : K) * c) = Q.eval (z : K) * ((z : K) ^ 2 * c) := by ring
          _ = (z : K) ^ 2 * ((z : K) ^ (deg - 2) * P.eval (z : K)) := by rw [hz]; ring
      have h0 := congrArg (Polynomial.eval 0) hpoly_eq
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (by omega), zero_mul] at h0
      exact mul_ne_zero hQ0 hc_ne h0
    have hdeg2 : deg = 2 := by omega
    have hat_eq : G.model.atVector (rootVec p a' ha'_s + rootVec p b' hb'_s) p_lamP = c := by
      obtain ⟨P, Q, hQ0, hP0, hPQ⟩ := hp_lead
      rw [hdeg2] at hPQ
      have hpoly_eq : Q * Polynomial.C c = P := by
        apply poly_units_ext
        intro z
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        have hz := hPQ (z : K)
        dsimp only at hz
        rw [hf_eval_units z] at hz
        apply mul_left_cancel₀ (pow_ne_zero 2 z.ne_zero)
        calc (z : K) ^ 2 * (Q.eval (z : K) * c) = Q.eval (z : K) * ((z : K) ^ 2 * c) := by ring
          _ = (z : K) ^ 2 * P.eval (z : K) := hz
      have h0 := congrArg (Polynomial.eval 0) hpoly_eq
      rw [Polynomial.eval_mul, Polynomial.eval_C, hP0] at h0
      exact (mul_left_cancel₀ hQ0 h0).symm
    -- Step 7: Translate `p_lamP` back by `w_dot⁻¹` to get `qG : G.Q`, then transport to `zΦ : subQ F Φ`!
    let qG : G.Q := G.adjoint.act w_dot⁻¹ p_lamP
    have hqG_cyc : G.polyD.d qG = 0 := by
      change G.polyD.d (G.adjoint.act w_dot⁻¹ p_lamP) = 0
      rw [G.adjoint.act_apply, ← G.adjoint_action_d,
        initialForm_cycle_of_Γ red F d r hlamP_Γ hdom, map_zero]
    have hqG_hom : qG ∈ homogeneousSubmodule G.Index K 2 := by
      change G.adjoint.act w_dot⁻¹ p_lamP ∈ homogeneousSubmodule G.Index K 2
      rw [G.adjoint.act_apply]
      exact G.adjoint_graded red.smooth (hdeg2 ▸ initialForm_homogeneous red F d r hdom) _
    have hqG_wt : ∀ t : TorusPoints K F.rank,
        G.adjoint.act (F.T.τ t) qG = (character (2 • lam) t : K) • qG := by
      intro t
      have hw_inv_imp := Implements.inv_equiv hw_imp
      obtain ⟨u, hu, hch⟩ := hw_inv_imp t
      have hmul : F.T.τ t * w_dot⁻¹ = w_dot⁻¹ * F.T.τ u := by
        rw [← hu]; group
      change G.adjoint.act (F.T.τ t) (G.adjoint.act w_dot⁻¹ p_lamP) = _
      rw [← AlgHom.comp_apply, ← G.adjoint.act_mul, hmul, G.adjoint.act_mul, AlgHom.comp_apply,
        hp_wt u, map_smul]
      congr 2
      rw [← hch (2 • lamP)]
      change character (w.symm (2 • lamP)) t = character (2 • lam) t
      rw [map_nsmul, show w.symm lamP = lam from w.symm_apply_apply lam]
    -- Scalar factors `localAd w_dot (rootVec a) = αa • rootVec a'`, `localAd w_dot (rootVec b) = αb • rootVec b'`.
    have hroot_scale : ∀ (r : F.P) (hr : r ∈ d.signedRoots),
        ∃ α : K, α ≠ 0 ∧ localAd w_dot (rootVec p r hr) = α • rootVec p (w r) (hw_roots r hr) := by
      intro r hr
      have hwt_img : F.T.Weight (-(w r)) (localAd w_dot (rootVec p r hr)) := by
        have h1 := Implements.adjoint hw_imp (rootVec_weight p hr)
        rwa [map_neg] at h1
      have hne_img : localAd w_dot (rootVec p r hr) ≠ 0 := by
        intro h0
        have hback := congrArg (localAd w_dot⁻¹) h0
        rw [← localAd_mul, inv_mul_cancel, localAd_one, map_zero] at hback
        exact rootVec_ne p h hr hback
      rcases (d.mem_signedRoots (w r)).mp (hw_roots r hr) with hp | hn
      · obtain ⟨α, hα⟩ := h.minus (w r) hp _ hwt_img
        have hα_ne : α ≠ 0 := fun h0 => hne_img (by rw [hα, h0, zero_smul])
        refine ⟨α, hα_ne, hα.trans ?_⟩
        rw [ParabolicSubalgebra.rootVec_of_pos p hp]
      · obtain ⟨α, hα⟩ := h.plus (-w r) hn _ hwt_img
        have hα_ne : α ≠ 0 := fun h0 => hne_img (by rw [hα, h0, zero_smul])
        refine ⟨α, hα_ne, hα.trans ?_⟩
        have hrw : ParabolicSubalgebra.rootVec p (w r) (hw_roots r hr) = (p.root (-w r) hn).plus.vector := by
          have h1 := ParabolicSubalgebra.rootVec_of_neg p h hn
          have haux : ∀ (x : F.P) (hx : x ∈ d.signedRoots), x = w r →
              ParabolicSubalgebra.rootVec p x hx = ParabolicSubalgebra.rootVec p (w r) (hw_roots r hr) := by
            rintro _ _ rfl; rfl
          rw [← haux (-(-w r)) _ (neg_neg (w r))]
          exact h1
        rw [hrw]
    obtain ⟨αa, hαa_ne, hαa_eq⟩ := hroot_scale a.val a.property
    obtain ⟨αb, hαb_ne, hαb_eq⟩ := hroot_scale b.val b.property
    let v₀ : G.lie := αa⁻¹ • rootVec p a.val a.property + αb⁻¹ • rootVec p b.val b.property
    have hv₀_img : localAd w_dot v₀ = rootVec p a' ha'_s + rootVec p b' hb'_s := by
      simp only [v₀, map_add, map_smul, hαa_eq, hαb_eq, smul_smul, inv_mul_cancel₀ hαa_ne,
        inv_mul_cancel₀ hαb_ne, one_smul]
      rfl
    have hqG_at_v₀ : G.model.atVector v₀ qG = c := by
      change G.model.atVector v₀ (G.adjoint.act w_dot⁻¹ p_lamP) = c
      rw [atVector_adjoint_act w_dot⁻¹ v₀ p_lamP, inv_inv, hv₀_img, hat_eq]
    -- Transport `qG` across `fullModelEquivQ p h ht`!
    let zΦ : subQ (K := K) F d.signedRoots := fullModelEquivQ p h ht qG
    have hzΦ_mem : zΦ ∈ homogeneousSubmodule (SubIndex F d.signedRoots) K 2 ⊓
        weightPart F d.signedRoots (2 • lam) :=
      ⟨fullModelEquivQ_homogeneous p h ht 2 hqG_hom, fullModelEquivQ_mem_weightPart p h ht hqG_wt⟩
    have hzΦ_cyc : (subD p h ht (signedRoots_isClosedRootSet d)).d zΦ = 0 := by
      rw [fullModelEquivQ_d p h ht qG, hqG_cyc, map_zero]
    -- Compute `fullCoords p h ht v₀`: nonzero ONLY at `Sum.inr a` (`αa⁻¹`) and `Sum.inr b` (`αb⁻¹`)!
    have hv₀_coords : ∀ k : SubIndex F d.signedRoots,
        fullCoords p h ht v₀ k =
          if k = Sum.inr a then αa⁻¹ else if k = Sum.inr b then αb⁻¹ else 0 := by
      intro k
      let bΦ := subBasis p h (Finset.Subset.refl d.signedRoots)
      have hv₀_eq : (⟨v₀, subLie_signedRoots_eq_top p h ht ▸ Submodule.mem_top⟩ :
            subLie p (Finset.Subset.refl d.signedRoots)) =
          αa⁻¹ • bΦ (Sum.inr a) + αb⁻¹ • bΦ (Sum.inr b) := by
        apply Subtype.ext
        simp only [Submodule.coe_add, SetLike.val_smul, bΦ, subBasis_apply, subFrame, v₀]
      change bΦ.repr _ k = _
      rw [hv₀_eq, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self,
        Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
      by_cases hka : k = Sum.inr a
      · subst hka
        have hne_ab : (Sum.inr b : SubIndex F d.signedRoots) ≠ Sum.inr a :=
          fun h' => hab_ne (Sum.inr.inj h').symm
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne_ab, mul_one, mul_zero, add_zero]
      · by_cases hkb : k = Sum.inr b
        · subst hkb
          rw [ite_eq_right hka, ite_eq_left rfl, ite_eq_right (Ne.symm hka), ite_eq_left rfl,
            mul_zero, mul_one, zero_add]
        · rw [ite_eq_right hka, ite_eq_right hkb, ite_eq_right (Ne.symm hka),
            ite_eq_right (Ne.symm hkb), mul_zero, mul_zero, add_zero]
    -- Evaluate `cycle_two_decomp` of `zΦ` at `fullCoords p h ht v₀`!
    have heval_zΦ : MvPolynomial.aeval (fullCoords p h ht v₀) zΦ =
        zΦ.coeff (pairMonomial d.signedRoots s(a, b)) * (αa⁻¹ * αb⁻¹) := by
      conv_lhs => rw [cycle_two_decomp p h ht hd (signedRoots_isClosedRootSet d) h2ne hzΦ_mem hzΦ_cyc]
      rw [map_add, map_sum]
      have hsq_eval : MvPolynomial.aeval (fullCoords p h ht v₀)
          (if hl : lam ∈ d.signedRoots then
            C (zΦ.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) * (cVar F d.signedRoots lam hl) ^ 2
           else 0) = 0 := by
        by_cases hl : lam ∈ d.signedRoots
        · rw [dite_eq_left hl, map_mul, map_pow, aeval_X, hv₀_coords]
          have hlam_ne_a : (Sum.inr ⟨lam, hl⟩ : SubIndex F d.signedRoots) ≠ Sum.inr a := by
            intro h'
            have hv : lam = a.val := congrArg Subtype.val (Sum.inr.inj h')
            have hba : b.val = a.val := by
              rw [hv, two_smul] at hab_sum; exact add_left_cancel hab_sum
            exact hab_ne' hba.symm
          have hlam_ne_b : (Sum.inr ⟨lam, hl⟩ : SubIndex F d.signedRoots) ≠ Sum.inr b := by
            intro h'
            have hv : lam = b.val := congrArg Subtype.val (Sum.inr.inj h')
            have hab' : a.val = b.val := by
              rw [hv, two_smul] at hab_sum; exact add_right_cancel hab_sum
            exact hab_ne' hab'
          rw [ite_eq_right hlam_ne_a, ite_eq_right hlam_ne_b, zero_pow (by decide), mul_zero]
        · rw [dite_eq_right hl, map_zero]
      rw [hsq_eval, zero_add, Finset.sum_eq_single_of_mem s(a, b) he₀]
      · rw [map_mul, aeval_C, Algebra.algebraMap_self_apply, pairProd_mk, map_mul,
          aeval_X, aeval_X, hv₀_coords, hv₀_coords, ite_eq_left rfl,
          ite_eq_right (fun h' => hab_ne (Sum.inr.inj h').symm), ite_eq_left rfl]
      · intro e he hne_e
        rw [map_mul, aeval_C, Algebra.algebraMap_self_apply]
        induction e using Sym2.ind with
        | _ x y =>
          obtain ⟨hxy_ne, _⟩ := mem_mixedPairs.mp he
          rw [pairProd_mk, map_mul, aeval_X, aeval_X, hv₀_coords, hv₀_coords]
          have hzero_xy : (if (Sum.inr x : SubIndex F d.signedRoots) = Sum.inr a then αa⁻¹
              else if (Sum.inr x : SubIndex F d.signedRoots) = Sum.inr b then αb⁻¹ else 0) *
            (if (Sum.inr y : SubIndex F d.signedRoots) = Sum.inr a then αa⁻¹
              else if (Sum.inr y : SubIndex F d.signedRoots) = Sum.inr b then αb⁻¹ else 0) = 0 := by
            by_cases hxa : x = a
            · subst hxa
              have hyb : y ≠ b := fun h' => hne_e (by rw [h'])
              rw [ite_eq_right (fun h' => hxy_ne (Sum.inr.inj h').symm),
                ite_eq_right (fun h' => hyb (Sum.inr.inj h')), mul_zero]
            · by_cases hxb : x = b
              · subst hxb
                have hya : y ≠ a := fun h' => hne_e (by rw [h', Sym2.eq_swap])
                rw [ite_eq_right (fun h' => hya (Sum.inr.inj h')),
                  ite_eq_right (fun h' => hxy_ne (Sum.inr.inj h').symm), mul_zero]
              · rw [ite_eq_right (fun h' => hxa (Sum.inr.inj h')),
                  ite_eq_right (fun h' => hxb (Sum.inr.inj h')), zero_mul]
          rw [hzero_xy, mul_zero]
    have hcoeff_ne : zΦ.coeff (pairMonomial d.signedRoots s(a, b)) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at heval_zΦ
      rw [fullModelEquivQ_atVector p h ht v₀ qG, hqG_at_v₀] at heval_zΦ
      exact hc_ne heval_zΦ
    exact ⟨zΦ, hzΦ_mem, hzΦ_cyc, hcoeff_ne⟩

end WeylLift

/-! ### Section 3: Complete Assembly of Proposition 11.8 (`prop:parabolic`) -/

section Proposition11_8

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Embedding a pair `e ∈ mixedPairs S μ` into `mixedPairs d.signedRoots μ` along `hsub : S ⊆ Φ`. -/
def embedPair {S : Finset F.P} (hsub : S ⊆ d.signedRoots) (e : Sym2 ↥S) : Sym2 ↥d.signedRoots :=
  e.map (fun r => ⟨r.val, hsub r.property⟩)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem embedPair_mem_mixedPairs {S : Finset F.P} (hsub : S ⊆ d.signedRoots) {μ : F.P}
    {e : Sym2 ↥S} (he : e ∈ mixedPairs S μ) :
    embedPair hsub e ∈ mixedPairs d.signedRoots μ := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨hab, hsum⟩ := mem_mixedPairs.mp he
    exact mem_mixedPairs.mpr ⟨fun h' => hab (Subtype.ext (Subtype.mk.inj h')), hsum⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- `resQ F hsub` preserves the coefficient of `pairMonomial S e` for every pair `e` in `S`. -/
theorem coeff_resQ_pairMonomial {S : Finset F.P} (hsub : S ⊆ d.signedRoots)
    (f : subQ (K := K) F d.signedRoots) (e : Sym2 ↥S) :
    (resQ F hsub f).coeff (pairMonomial S e) =
      f.coeff (pairMonomial d.signedRoots (embedPair hsub e)) := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    let aΦ : ↥d.signedRoots := ⟨a.val, hsub a.property⟩
    let bΦ : ↥d.signedRoots := ⟨b.val, hsub b.property⟩
    have hmon : ∀ m : SubIndex F d.signedRoots →₀ ℕ,
        (resQ (K := K) F hsub (MvPolynomial.monomial m (f.coeff m))).coeff (pairMonomial S s(a, b)) =
          if m = pairMonomial d.signedRoots s(aΦ, bΦ) then f.coeff m else 0 := by
      intro m
      rw [MvPolynomial.monomial_eq, map_mul, C_eq_algebraMap, AlgHom.commutes, ← C_eq_algebraMap,
        MvPolynomial.coeff_C_mul, Finsupp.prod, map_prod]
      by_cases hsupp : ∀ k ∈ m.support, ∀ r : ↥d.signedRoots, k = Sum.inr r → r.val ∈ S
      · let liftIdx : SubIndex F S → SubIndex F d.signedRoots :=
          Sum.map id (fun r => ⟨r.val, hsub r.property⟩)
        have hlift_inj : Function.Injective liftIdx := by
          intro k₁ k₂ hk
          cases k₁ <;> cases k₂ <;> simp only [liftIdx, Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
            Sum.inr.injEq, reduceCtorEq, id_eq] at hk ⊢
          · exact hk
          · exact Subtype.ext (Subtype.mk.inj hk)
        let mS : SubIndex F S →₀ ℕ := m.comapDomain liftIdx hlift_inj.injOn
        have hprod_eq : ∏ k ∈ m.support, resQ (K := K) F hsub (X k ^ m k) =
            MvPolynomial.monomial mS 1 := by
          have hterm : ∀ k ∈ m.support, resQ (K := K) F hsub (X k ^ m k) =
              match k with
              | Sum.inl i => MvPolynomial.monomial (Finsupp.single (Sum.inl i : SubIndex F S) (m (Sum.inl i))) 1
              | Sum.inr r =>
                if hr : r.val ∈ S then
                  MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨r.val, hr⟩ : SubIndex F S) (m (Sum.inr r))) 1
                else 1 := by
            intro k hk
            rw [map_pow]
            cases k with
            | inl i =>
              change (resQ (K := K) F hsub (hVar F d.signedRoots i)) ^ m (Sum.inl i) = _
              rw [resQ_hVar, hVar, X_pow_eq_monomial]
            | inr r =>
              have hr := hsupp (Sum.inr r) hk r rfl
              dsimp only
              rw [dite_eq_left hr]
              change (resQ (K := K) F hsub (cVar F d.signedRoots r.val r.property)) ^ m (Sum.inr r) = _
              rw [resQ_cVar_mem hsub r.property hr, cVar, X_pow_eq_monomial]
          rw [Finset.prod_congr rfl hterm]
          have hmS_sum : mS = ∑ k ∈ m.support,
              match k with
              | Sum.inl i => Finsupp.single (Sum.inl i : SubIndex F S) (m (Sum.inl i))
              | Sum.inr r =>
                if hr : r.val ∈ S then
                  Finsupp.single (Sum.inr ⟨r.val, hr⟩ : SubIndex F S) (m (Sum.inr r))
                else 0 := by
            ext l
            rw [Finsupp.finsetSum_apply]
            change m (liftIdx l) = _
            by_cases hlm : liftIdx l ∈ m.support
            · rw [Finset.sum_eq_single_of_mem (liftIdx l) hlm]
              · cases l with
                | inl i => simp [liftIdx]
                | inr r => simp [liftIdx, r.property]
              · intro k _ hk
                cases k with
                | inl i =>
                  cases l with
                  | inl j =>
                    have : i ≠ j := fun h' => hk (by rw [h']; rfl)
                    simp [this]
                  | inr r => simp
                | inr r =>
                  dsimp only
                  split_ifs with hr
                  · cases l with
                    | inl j => simp
                    | inr s =>
                      have : (⟨r.val, hr⟩ : ↥S) ≠ s := fun h' => hk (by
                        have hv : r.val = s.val := congrArg (Subtype.val : ↥S → F.P) h'
                        exact congrArg Sum.inr (Subtype.ext hv))
                      simp [this]
                  · simp
            · rw [Finsupp.notMem_support_iff.mp hlm]
              symm
              refine Finset.sum_eq_zero fun k hk => ?_
              have hkne : k ≠ liftIdx l := fun he => hlm (he ▸ hk)
              cases k with
              | inl i =>
                cases l with
                | inl j =>
                  have : i ≠ j := fun h' => hkne (by rw [h']; rfl)
                  simp [this]
                | inr r => simp
              | inr r =>
                dsimp only
                split_ifs with hr
                · cases l with
                  | inl j => simp
                  | inr s =>
                    have : (⟨r.val, hr⟩ : ↥S) ≠ s := fun h' => hkne (by
                      have hv : r.val = s.val := congrArg (Subtype.val : ↥S → F.P) h'
                      exact congrArg Sum.inr (Subtype.ext hv))
                    simp [this]
                · simp
          rw [hmS_sum]
          clear hmS_sum mS
          have hsub_s : ∀ s : Finset (SubIndex F d.signedRoots), s ⊆ m.support →
              (∏ k ∈ s, match k with
                | Sum.inl i => MvPolynomial.monomial (Finsupp.single (Sum.inl i : SubIndex F S) (m (Sum.inl i))) (1 : K)
                | Sum.inr r =>
                  if hr : r.val ∈ S then
                    MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨r.val, hr⟩ : SubIndex F S) (m (Sum.inr r))) 1
                  else 1) =
              MvPolynomial.monomial (∑ k ∈ s, match k with
                | Sum.inl i => Finsupp.single (Sum.inl i : SubIndex F S) (m (Sum.inl i))
                | Sum.inr r =>
                  if hr : r.val ∈ S then
                    Finsupp.single (Sum.inr ⟨r.val, hr⟩ : SubIndex F S) (m (Sum.inr r))
                  else 0) 1 := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp [MvPolynomial.monomial_zero']
            | insert k s hks ih =>
              rw [Finset.prod_insert hks, Finset.sum_insert hks, ih (fun x hx => hs (Finset.mem_insert_of_mem hx))]
              cases k with
              | inl i => rw [MvPolynomial.monomial_mul_monomial, mul_one]
              | inr r =>
                have hr := hsupp (Sum.inr r) (hs (Finset.mem_insert_self _ _)) r rfl
                dsimp only
                rw [dite_eq_left hr, dite_eq_left hr, MvPolynomial.monomial_mul_monomial, mul_one]
          exact hsub_s m.support Finset.Subset.rfl
        rw [hprod_eq, MvPolynomial.coeff_monomial]
        have hiff : mS = pairMonomial S s(a, b) ↔ m = pairMonomial d.signedRoots s(aΦ, bΦ) := by
          constructor
          · intro h1
            ext k
            cases k with
            | inl i =>
              have hi := congrArg (fun g => g (Sum.inl i)) h1
              simpa [mS, liftIdx, pairMonomial_mk] using hi
            | inr r =>
              by_cases hr : r.val ∈ S
              · have hi := congrArg (fun g => g (Sum.inr ⟨r.val, hr⟩)) h1
                change m (Sum.inr ⟨r.val, hsub hr⟩) = _ at hi
                have hr_eq : (⟨r.val, hsub hr⟩ : ↥d.signedRoots) = r := Subtype.ext rfl
                rw [hr_eq] at hi
                rw [hi]
                simp only [pairMonomial_mk, Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq]
                have he1 : (a = ⟨r.val, hr⟩) ↔ (aΦ = r) :=
                  ⟨fun h' => Subtype.ext (congrArg (Subtype.val : ↥S → F.P) h'),
                   fun h' => Subtype.ext (congrArg (Subtype.val : ↥d.signedRoots → F.P) h')⟩
                have he2 : (b = ⟨r.val, hr⟩) ↔ (bΦ = r) :=
                  ⟨fun h' => Subtype.ext (congrArg (Subtype.val : ↥S → F.P) h'),
                   fun h' => Subtype.ext (congrArg (Subtype.val : ↥d.signedRoots → F.P) h')⟩
                simp [he1, he2]
              · have h0 : m (Sum.inr r) = 0 := by
                  by_contra hne
                  exact hr (hsupp (Sum.inr r) (Finsupp.mem_support_iff.mpr hne) r rfl)
                have hne_a : aΦ ≠ r := fun h' => hr (h' ▸ a.property)
                have hne_b : bΦ ≠ r := fun h' => hr (h' ▸ b.property)
                rw [h0, pairMonomial_mk, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
                simp [hne_a, hne_b]
          · rintro rfl
            ext l
            change (pairMonomial d.signedRoots s(aΦ, bΦ)) (liftIdx l) = _
            cases l with
            | inl i => simp [liftIdx, pairMonomial_mk]
            | inr r =>
              simp only [liftIdx, Sum.map_inr, pairMonomial_mk, Finsupp.add_apply,
                Finsupp.single_apply, Sum.inr.injEq]
              have he1 : (aΦ = ⟨r.val, hsub r.property⟩) ↔ (a = r) :=
                ⟨fun h' => Subtype.ext (congrArg (Subtype.val : ↥d.signedRoots → F.P) h'),
                 fun h' => Subtype.ext (congrArg (Subtype.val : ↥S → F.P) h')⟩
              have he2 : (bΦ = ⟨r.val, hsub r.property⟩) ↔ (b = r) :=
                ⟨fun h' => Subtype.ext (congrArg (Subtype.val : ↥d.signedRoots → F.P) h'),
                 fun h' => Subtype.ext (congrArg (Subtype.val : ↥S → F.P) h')⟩
              simp [he1, he2]
        by_cases hmeq : m = pairMonomial d.signedRoots s(aΦ, bΦ)
        · rw [ite_eq_left (hiff.mpr hmeq), ite_eq_left hmeq, mul_one]
        · rw [ite_eq_right (fun h' => hmeq (hiff.mp h')), ite_eq_right hmeq, mul_zero]
      · push Not at hsupp
        obtain ⟨k, hk_supp, r, rfl, hr_not⟩ := hsupp
        have hmk_pos : 0 < m (Sum.inr r) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk_supp)
        have hprod0 : ∏ j ∈ m.support, resQ (K := K) F hsub (X j ^ m j) = 0 := by
          refine Finset.prod_eq_zero hk_supp ?_
          rw [map_pow, resQ_cVar_not_mem hsub r.property hr_not, zero_pow (Nat.ne_of_gt hmk_pos)]
        have hne : m ≠ pairMonomial d.signedRoots s(aΦ, bΦ) := by
          intro he
          have hr_val := congrArg (fun g => g (Sum.inr r)) he
          rw [pairMonomial_mk, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hr_val
          have hne_a : aΦ ≠ r := fun h' => hr_not (h' ▸ a.property)
          have hne_b : bΦ ≠ r := fun h' => hr_not (h' ▸ b.property)
          simp [hne_a, hne_b] at hr_val
          omega
        rw [hprod0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero, ite_eq_right hne]
    conv_lhs => rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_congr rfl (fun m _ => hmon m)]
    change (∑ m ∈ f.support, if m = pairMonomial d.signedRoots s(aΦ, bΦ) then f.coeff m else 0) =
      f.coeff (pairMonomial d.signedRoots s(aΦ, bΦ))
    by_cases hmem : pairMonomial d.signedRoots s(aΦ, bΦ) ∈ f.support
    · rw [Finset.sum_eq_single_of_mem _ hmem]
      · exact ite_eq_left rfl
      · intro m _ hne; exact ite_eq_right hne
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [ite_eq_right]
      intro he; exact hmem (he ▸ hm)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- `resQ F hsub` maps `mixedSum F Φ μ` to `mixedSum F S μ`! -/
theorem resQ_mixedSum {S : Finset F.P} (hsub : S ⊆ d.signedRoots) (μ : F.P) :
    resQ (K := K) F hsub (mixedSum F d.signedRoots μ) = mixedSum F S μ := by
  classical
  have hinj : Function.Injective (embedPair hsub) := by
    intro x y hxy
    exact Sym2.map.injective (f := fun r : ↥S => (⟨r.val, hsub r.property⟩ : ↥d.signedRoots))
      (fun _ _ huv => Subtype.ext (Subtype.mk.inj huv)) hxy
  unfold mixedSum
  rw [map_sum]
  have hterm : ∀ e ∈ mixedPairs d.signedRoots μ,
      resQ (K := K) F hsub (pairProd F d.signedRoots e) =
        if h' : ∃ eS ∈ mixedPairs S μ, embedPair hsub eS = e then
          pairProd F S h'.choose
        else 0 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, hsum⟩ := mem_mixedPairs.mp he
      rw [pairProd_mk, map_mul]
      by_cases ha : a.val ∈ S
      · by_cases hb : b.val ∈ S
        · let eS : Sym2 ↥S := s(⟨a.val, ha⟩, ⟨b.val, hb⟩)
          have heS : eS ∈ mixedPairs S μ :=
            mem_mixedPairs.mpr ⟨fun h' => hab (Subtype.ext (Subtype.mk.inj h')), hsum⟩
          have hex : ∃ eS' ∈ mixedPairs S μ, embedPair hsub eS' = s(a, b) := ⟨eS, heS, rfl⟩
          rw [dite_eq_left hex, resQ_cVar_mem hsub a.property ha, resQ_cVar_mem hsub b.property hb]
          have hch : hex.choose = eS := hinj hex.choose_spec.2
          rw [hch, pairProd_mk]
        · have hnot : ¬ ∃ eS' ∈ mixedPairs S μ, embedPair hsub eS' = s(a, b) := by
            rintro ⟨eS', _, hEq⟩
            induction eS' using Sym2.ind with
            | _ x y =>
              change s(⟨x.val, hsub x.property⟩, ⟨y.val, hsub y.property⟩) = s(a, b) at hEq
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hb ((congrArg (Subtype.val : ↥d.signedRoots → F.P) h2) ▸ y.property)
              · exact hb ((congrArg (Subtype.val : ↥d.signedRoots → F.P) h1) ▸ x.property)
          rw [dite_eq_right hnot, resQ_cVar_not_mem hsub b.property hb, mul_zero]
      · have hnot : ¬ ∃ eS' ∈ mixedPairs S μ, embedPair hsub eS' = s(a, b) := by
          rintro ⟨eS', _, hEq⟩
          induction eS' using Sym2.ind with
          | _ x y =>
            change s(⟨x.val, hsub x.property⟩, ⟨y.val, hsub y.property⟩) = s(a, b) at hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ha ((congrArg (Subtype.val : ↥d.signedRoots → F.P) h1) ▸ x.property)
            · exact ha ((congrArg (Subtype.val : ↥d.signedRoots → F.P) h2) ▸ y.property)
        rw [dite_eq_right hnot, resQ_cVar_not_mem hsub a.property ha, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  symm
  refine Finset.sum_bij_ne_zero (fun eS _ _ => embedPair hsub eS)
    (fun _ heS _ => embedPair_mem_mixedPairs hsub heS)
    (fun _ _ _ _ _ _ h' => hinj h') ?_ ?_
  · intro e he hne
    by_cases hex : ∃ eS ∈ mixedPairs S μ, embedPair hsub eS = e
    · refine ⟨hex.choose, hex.choose_spec.1, ?_, hex.choose_spec.2⟩
      rw [dite_eq_left hex] at hne; exact hne
    · rw [dite_eq_right hex] at hne; exact (hne rfl).elim
  · intro eS heS _
    have hex : ∃ eS' ∈ mixedPairs S μ, embedPair hsub eS' = embedPair hsub eS := ⟨eS, heS, rfl⟩
    rw [dite_eq_left hex, hinj hex.choose_spec.2]

/-- **100% Unconditional Degree-2 Nonzero-Weight Surjectivity (`prop:parabolic`, Category A)**:
for ANY connected reductive `G` over algebraically closed char-2 `K`, ANY closed root subset
`S ⊆ Φ` containing `d.roots` (in particular EVERY standard parabolic `S_J`), and ANY nonzero
weight `μ ≠ 0`, restriction `resH : H^2(Q(Φ))_μ → H^2(Q(S))_μ` is SURJECTIVE! -/
theorem resH_surj_degree_two_nonzero_weight (red : G.Reductive) (p : d.RootGroups)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {μ : F.P} (hμ0 : μ ≠ 0) :
    ∀ y ∈ Hqw p h ht hS 2 μ,
      ∃ x ∈ Hqw p h ht (signedRoots_isClosedRootSet d) 2 μ,
        resH p h ht hS (signedRoots_isClosedRootSet d) hS.subset x = y := by
  classical
  let hΦ := signedRoots_isClosedRootSet d
  intro y hy
  by_cases heven : ∃ lam : F.P, μ = 2 • lam
  · obtain ⟨lam, rfl⟩ := heven
    by_cases h2mem : 2 • lam ∈ d.signedRoots
    · rw [Hqw_two_eq_bot_of_two_mul_mem_signedRoots p h ht hd hS hpos h2mem, Submodule.mem_bot] at hy
      subst hy
      exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    · obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hy
      have hdz : (subD p h ht hS).d z.val = 0 := (subD p h ht hS).d_cycle z
      rcases (mixedPairs S (2 • lam)).eq_empty_or_nonempty with hemp | hne
      · -- No mixed pairs in `S`: `z` is a scalar multiple of `c_λ^2` (or `0` if `λ ∉ S`).
        have hz_dec := cycle_two_decomp p h ht hd hS hμ0 hz hdz
        rw [hemp, Finset.sum_empty, add_zero] at hz_dec
        by_cases hl : lam ∈ S
        · rw [dite_eq_left hl] at hz_dec
          let c := z.val.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)
          have hlΦ : lam ∈ d.signedRoots := hS.subset hl
          let zΦ : (subD p h ht hΦ).cycles :=
            ⟨C c * (cVar F d.signedRoots lam hlΦ) ^ 2, by
              change (subD p h ht hΦ).d _ = 0
              rw [(subD p h ht hΦ).product, show (subD p h ht hΦ).d (C c) = 0 from (subModel p h ht hΦ).der_C c,
                cVar_sq_cycle p h ht hΦ hlΦ, mul_zero, mul_zero, add_zero]⟩
          refine ⟨(subD p h ht hΦ).cls zΦ, (subD p h ht hΦ).mem_piece.mpr ⟨zΦ, ?_, rfl⟩, ?_⟩
          · refine ⟨?_, ?_⟩
            · change (C c * (cVar F d.signedRoots lam hlΦ) ^ 2).IsHomogeneous 2
              rw [show (2 : ℕ) = 0 + 2 from rfl]
              exact (isHomogeneous_C _ c).mul (cVar_sq_mem_deg_two_weight (F := F) hlΦ).1
            · have hm := weightPart_mul (C_mem_weightPart_zero (F := F) d.signedRoots c)
                (cVar_sq_mem_deg_two_weight (F := F) hlΦ).2
              rwa [zero_add] at hm
          · change (subD p h ht hS).cls ⟨resQ F hS.subset zΦ.val, _⟩ = (subD p h ht hS).cls z
            refine congrArg (subD p h ht hS).cls (Subtype.ext ?_)
            change resQ F hS.subset (C c * (cVar F d.signedRoots lam hlΦ) ^ 2) = z.val
            rw [map_mul, C_eq_algebraMap, AlgHom.commutes, ← C_eq_algebraMap, map_pow,
              resQ_cVar_mem hS.subset hlΦ hl, ← hz_dec]
        · rw [dite_eq_right hl] at hz_dec
          rw [show z = 0 from Subtype.ext hz_dec, map_zero]
          exact ⟨0, Submodule.zero_mem _, map_zero _⟩
      · -- At least one mixed pair `e₀ ∈ mixedPairs S (2 • lam)`: lift via `exists_mixed_cycle_full`!
        obtain ⟨e₀, he₀⟩ := hne
        obtain ⟨z₀Φ, hz₀Φ_mem, hdz₀Φ, hcoeff₀Φ⟩ :=
          exists_mixed_cycle_full red p h ht hd hμ0 h2mem (embedPair_mem_mixedPairs hS.subset he₀)
        let z₀S : subQ (K := K) F S := resQ F hS.subset z₀Φ
        have hz₀S_mem : z₀S ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam) :=
          ⟨resQ_homogeneous hS.subset hz₀Φ_mem.1, resQ_weightPart hS.subset hz₀Φ_mem.2⟩
        have hdz₀S : (subD p h ht hS).d z₀S = 0 := by
          rw [resQ_d p h ht hS hΦ hS.subset, hdz₀Φ, map_zero]
        have hcoeff₀S : z₀S.coeff (pairMonomial S e₀) ≠ 0 := by
          rw [coeff_resQ_pairMonomial hS.subset z₀Φ e₀]; exact hcoeff₀Φ
        obtain ⟨_, hdecomp⟩ :=
          cycle_two_decomp_of_mixed_witness p h ht hd hS hpos hμ0 hz₀S_mem hdz₀S he₀ hcoeff₀S
        obtain ⟨β, hz_eq⟩ := hdecomp z.val hz hdz
        let wΦ : subQ (K := K) F d.signedRoots :=
          (if hl : lam ∈ S then
            C ((z.val - β • z₀S).coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) *
              (cVar F d.signedRoots lam (hS.subset hl)) ^ 2
           else 0) + β • z₀Φ
        have hwΦ_mem : wΦ ∈ homogeneousSubmodule (SubIndex F d.signedRoots) K 2 ⊓
            weightPart F d.signedRoots (2 • lam) := by
          refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ β hz₀Φ_mem)
          by_cases hl : lam ∈ S
          · rw [dite_eq_left hl]
            refine ⟨?_, ?_⟩
            · change (C _ * (cVar F d.signedRoots lam (hS.subset hl)) ^ 2).IsHomogeneous 2
              rw [show (2 : ℕ) = 0 + 2 from rfl]
              exact (isHomogeneous_C _ _).mul (cVar_sq_mem_deg_two_weight (F := F) (hS.subset hl)).1
            · have hm := weightPart_mul
                (C_mem_weightPart_zero (F := F) d.signedRoots
                  ((z.val - β • z₀S).coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)))
                (cVar_sq_mem_deg_two_weight (F := F) (hS.subset hl)).2
              rwa [zero_add] at hm
          · rw [dite_eq_right hl]; exact Submodule.zero_mem _
        have hdwΦ : (subD p h ht hΦ).d wΦ = 0 := by
          change (subD p h ht hΦ).d (_ + β • z₀Φ) = 0
          rw [Derivation.map_add]
          have h1 : (subD p h ht hΦ).d (if hl : lam ∈ S then
              C ((z.val - β • z₀S).coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) *
                (cVar F d.signedRoots lam (hS.subset hl)) ^ 2 else 0) = 0 := by
            by_cases hl : lam ∈ S
            · rw [dite_eq_left hl, (subD p h ht hΦ).product,
                show (subD p h ht hΦ).d (C _) = 0 from (subModel p h ht hΦ).der_C _,
                cVar_sq_cycle p h ht hΦ (hS.subset hl), mul_zero, mul_zero, add_zero]
            · rw [dite_eq_right hl, map_zero]
          have h2 : (subD p h ht hΦ).d (β • z₀Φ) = 0 := by
            change (subD p h ht hΦ).d.toLinearMap (β • z₀Φ) = 0
            rw [map_smul]; change β • (subD p h ht hΦ).d z₀Φ = 0
            rw [hdz₀Φ, smul_zero]
          rw [h1, h2, add_zero]
        let zΦ : (subD p h ht hΦ).cycles := ⟨wΦ, hdwΦ⟩
        refine ⟨(subD p h ht hΦ).cls zΦ, (subD p h ht hΦ).mem_piece.mpr ⟨zΦ, hwΦ_mem, rfl⟩, ?_⟩
        change (subD p h ht hS).cls ⟨resQ F hS.subset zΦ.val, _⟩ = (subD p h ht hS).cls z
        refine congrArg (subD p h ht hS).cls (Subtype.ext ?_)
        change resQ F hS.subset wΦ = z.val
        rw [hz_eq]
        dsimp only [wΦ]
        rw [map_add, map_smul]
        congr 1
        by_cases hl : lam ∈ S
        · rw [dite_eq_left hl, dite_eq_left hl, map_mul, C_eq_algebraMap, AlgHom.commutes,
            ← C_eq_algebraMap, map_pow, resQ_cVar_mem hS.subset (hS.subset hl) hl]
        · rw [dite_eq_right hl, dite_eq_right hl, map_zero]
  · rw [Hqw_eq_bot_of_not_two_mul p h ht hS 2 heven, Submodule.mem_bot] at hy
    subst hy
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩

/-- **Complete Unconditional Basis & Dimension Theorem at Nonzero Even Weights (`prop:parabolic`,
Category A)**: for ANY closed root subset `S ⊇ Φ^+` (every standard parabolic `P_J^-`) and ANY
nonzero even weight `2λ ≠ 0`:
1. If `2λ ∈ Φ`, then `H^2(Q(S))_{2λ} = ⊥` (`finrank = 0`).
2. If `2λ ∉ Φ` and `mixedPairs S (2λ) = ∅`:
   - if `λ ∈ S`, `H^2(Q(S))_{2λ} = span {[c_λ^2]}` (`finrank = 1`, `[c_λ^2] ≠ 0`);
   - if `λ ∉ S`, `H^2(Q(S))_{2λ} = ⊥` (`finrank = 0`).
3. If `2λ ∉ Φ` and `(mixedPairs S (2λ)).Nonempty`:
   there exists a global cycle `zΦ ∈ Q(Φ)_{2, 2λ}` whose restriction `zS := resQ zΦ` has
   NONZERO coefficient on EVERY pair `e ∈ mixedPairs S (2λ)` (`[zS] ≠ 0`), such that:
   - if `λ ∉ S`, `H^2(Q(S))_{2λ} = span {[zS]}` (`finrank = 1`);
   - if `λ ∈ S`, `[c_λ^2]` and `[zS]` are linearly independent and span `H^2(Q(S))_{2λ}` (`finrank = 2`). -/
theorem parabolic_degree_two_nonzero_weight_basis_unconditional (red : G.Reductive)
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {lam : F.P} (h2ne : 2 • lam ≠ 0) :
    (2 • lam ∈ d.signedRoots → Hqw p h ht hS 2 (2 • lam) = ⊥) ∧
    (2 • lam ∉ d.signedRoots → mixedPairs S (2 • lam) = ∅ →
      (∀ hl : lam ∈ S,
        let sqCls : (subD p h ht hS).H := (subD p h ht hS).cls ⟨(cVar F S lam hl) ^ 2, cVar_sq_cycle p h ht hS hl⟩
        sqCls ≠ 0 ∧ Hqw p h ht hS 2 (2 • lam) = Submodule.span K {sqCls}) ∧
      (lam ∉ S → Hqw p h ht hS 2 (2 • lam) = ⊥)) ∧
    (2 • lam ∉ d.signedRoots → (mixedPairs S (2 • lam)).Nonempty →
      ∃ (zΦ : (subD p h ht (signedRoots_isClosedRootSet d)).cycles),
        zΦ.val ∈ homogeneousSubmodule (SubIndex F d.signedRoots) K 2 ⊓ weightPart F d.signedRoots (2 • lam) ∧
        let zS : (subD p h ht hS).cycles :=
          ⟨resQ F hS.subset zΦ.val, by
            change (subD p h ht hS).d (resQ F hS.subset zΦ.val) = 0
            rw [resQ_d p h ht hS (signedRoots_isClosedRootSet d) hS.subset,
              (subD p h ht (signedRoots_isClosedRootSet d)).d_cycle zΦ, map_zero]⟩
        let mixCls : (subD p h ht hS).H := (subD p h ht hS).cls zS
        (∀ e ∈ mixedPairs S (2 • lam), zS.val.coeff (pairMonomial S e) ≠ 0) ∧
        mixCls ≠ 0 ∧
        (lam ∉ S → Hqw p h ht hS 2 (2 • lam) = Submodule.span K {mixCls}) ∧
        (∀ hl : lam ∈ S,
          let sqCls : (subD p h ht hS).H := (subD p h ht hS).cls ⟨(cVar F S lam hl) ^ 2, cVar_sq_cycle p h ht hS hl⟩
          (∀ α β : K, α • sqCls + β • mixCls = 0 → α = 0 ∧ β = 0) ∧
          Hqw p h ht hS 2 (2 • lam) = Submodule.span K {sqCls, mixCls})) := by
  classical
  let hΦ := signedRoots_isClosedRootSet d
  refine ⟨fun h2mem => Hqw_two_eq_bot_of_two_mul_mem_signedRoots p h ht hd hS hpos h2mem,
    fun _ hemp => ⟨fun hl => ?_, fun hnot => ?_⟩,
    fun h2not hne => ?_⟩
  · -- Case 2a: `mixedPairs = ∅`, `lam ∈ S`.
    let sqCyc : (subD p h ht hS).cycles := ⟨(cVar F S lam hl) ^ 2, cVar_sq_cycle p h ht hS hl⟩
    let sqCls : (subD p h ht hS).H := (subD p h ht hS).cls sqCyc
    have hsq_ne : sqCls ≠ 0 := by
      intro h0
      have hval0 : sqCyc.val = 0 :=
        (cls_eq_iff_val_eq_of_deg_two_ne_zero p h ht hd hS h2ne (z₂ := 0)
          (cVar_sq_mem_deg_two_weight hl) (Submodule.zero_mem _)).mp (h0.trans (map_zero _).symm)
      have hc := congrArg (fun f : subQ (K := K) F S => f.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) hval0
      change ((cVar (K := K) F S lam hl) ^ 2).coeff _ = (0 : subQ (K := K) F S).coeff _ at hc
      rw [pow_two, show (cVar (K := K) F S lam hl : subQ (K := K) F S) * cVar F S lam hl =
        MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 2) 1 by
          change MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) *
            MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) = _
          rw [MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
        MvPolynomial.coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact one_ne_zero hc
    refine ⟨hsq_ne, le_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
      have hdec := cycle_two_decomp p h ht hd hS h2ne hz ((subD p h ht hS).d_cycle z)
      rw [dite_eq_left hl, hemp, Finset.sum_empty, add_zero, C_mul'] at hdec
      have heq : (subD p h ht hS).cls z =
          z.val.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2) • sqCls := by
        rw [← map_smul]
        exact congrArg (subD p h ht hS).cls (Subtype.ext hdec)
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (subD p h ht hS).mem_piece.mpr ⟨sqCyc, cVar_sq_mem_deg_two_weight hl, rfl⟩
  · -- Case 2b: `mixedPairs = ∅`, `lam ∉ S`.
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
    have hdec := cycle_two_decomp p h ht hd hS h2ne hz ((subD p h ht hS).d_cycle z)
    rw [dite_eq_right hnot, hemp, Finset.sum_empty, add_zero] at hdec
    rw [show z = 0 from Subtype.ext hdec, map_zero]
  · -- Case 3: `2λ ∉ Φ`, `(mixedPairs S (2 • lam)).Nonempty`.
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨z₀Φ_val, hz₀Φ_mem, hdz₀Φ, hcoeff₀Φ⟩ :=
      exists_mixed_cycle_full red p h ht hd h2ne h2not (embedPair_mem_mixedPairs hS.subset he₀)
    let zΦ : (subD p h ht hΦ).cycles := ⟨z₀Φ_val, hdz₀Φ⟩
    let zS : (subD p h ht hS).cycles :=
      ⟨resQ F hS.subset zΦ.val, by
        change (subD p h ht hS).d (resQ F hS.subset zΦ.val) = 0
        rw [resQ_d p h ht hS hΦ hS.subset, hdz₀Φ, map_zero]⟩
    have hzS_mem : zS.val ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam) :=
      ⟨resQ_homogeneous hS.subset hz₀Φ_mem.1, resQ_weightPart hS.subset hz₀Φ_mem.2⟩
    have hcoeff₀S : zS.val.coeff (pairMonomial S e₀) ≠ 0 := by
      change (resQ F hS.subset z₀Φ_val).coeff (pairMonomial S e₀) ≠ 0
      rw [coeff_resQ_pairMonomial hS.subset z₀Φ_val e₀]; exact hcoeff₀Φ
    obtain ⟨hall_ne, hdecomp⟩ :=
      cycle_two_decomp_of_mixed_witness p h ht hd hS hpos h2ne hzS_mem
        ((subD p h ht hS).d_cycle zS) he₀ hcoeff₀S
    have hmix_ne : (subD p h ht hS).cls zS ≠ 0 := by
      intro h0
      have hval0 : zS.val = 0 :=
        (cls_eq_iff_val_eq_of_deg_two_ne_zero p h ht hd hS h2ne (z₂ := 0)
          hzS_mem (Submodule.zero_mem _)).mp (h0.trans (map_zero _).symm)
      exact hcoeff₀S (by rw [hval0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
    refine ⟨zΦ, hz₀Φ_mem, hall_ne, hmix_ne, fun hnot => ?_, fun hl => ?_⟩
    · -- Case 3a: `lam ∉ S`.
      refine le_antisymm ?_ ?_
      · intro x hx
        obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
        obtain ⟨β, hzeq⟩ := hdecomp z.val hz ((subD p h ht hS).d_cycle z)
        rw [dite_eq_right hnot, zero_add] at hzeq
        have heq : (subD p h ht hS).cls z = β • (subD p h ht hS).cls zS := by
          rw [← map_smul]; exact congrArg (subD p h ht hS).cls (Subtype.ext hzeq)
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        exact (subD p h ht hS).mem_piece.mpr ⟨zS, hzS_mem, rfl⟩
    · -- Case 3b: `lam ∈ S` (`dim = 2`, linearly independent basis `{[c_λ^2], [zS]}`).
      let sqCyc : (subD p h ht hS).cycles := ⟨(cVar F S lam hl) ^ 2, cVar_sq_cycle p h ht hS hl⟩
      let sqCls : (subD p h ht hS).H := (subD p h ht hS).cls sqCyc
      let mixCls : (subD p h ht hS).H := (subD p h ht hS).cls zS
      constructor
      · intro α β hlin
        let combCyc : (subD p h ht hS).cycles := α • sqCyc + β • zS
        have hcomb_mem : combCyc.val ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam) :=
          Submodule.add_mem _ (Submodule.smul_mem _ α (cVar_sq_mem_deg_two_weight hl))
            (Submodule.smul_mem _ β hzS_mem)
        have hcomb_cls : (subD p h ht hS).cls combCyc = 0 := by
          change (subD p h ht hS).cls (α • sqCyc + β • zS) = 0
          rw [map_add, map_smul, map_smul]; exact hlin
        have hcomb0 : combCyc.val = 0 :=
          (cls_eq_iff_val_eq_of_deg_two_ne_zero p h ht hd hS h2ne (z₂ := 0)
            hcomb_mem (Submodule.zero_mem _)).mp (hcomb_cls.trans (map_zero _).symm)
        -- Coefficient at `pairMonomial S e₀` extracts `β = 0`!
        have hc_e0 := congrArg (fun f : subQ (K := K) F S => f.coeff (pairMonomial S e₀)) hcomb0
        change (α • (cVar (K := K) F S lam hl) ^ 2 + β • zS.val).coeff (pairMonomial S e₀) =
          (0 : subQ (K := K) F S).coeff _ at hc_e0
        have hsq_e0 : ((cVar (K := K) F S lam hl) ^ 2).coeff (pairMonomial S e₀) = 0 := by
          rw [pow_two, show (cVar (K := K) F S lam hl : subQ (K := K) F S) * cVar F S lam hl =
            MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 2) 1 by
              change MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) *
                MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) = _
              rw [MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
            MvPolynomial.coeff_monomial, ite_eq_right]
          induction e₀ using Sym2.ind with
          | _ u v =>
            obtain ⟨huv, _⟩ := mem_mixedPairs.mp he₀
            intro h'
            have hu := congrArg (fun g => g (Sum.inr u)) h'
            have hv := congrArg (fun g => g (Sum.inr v)) h'
            simp only [pairMonomial_mk, Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq, ite_true] at hu hv
            rw [ite_eq_right huv.symm] at hu
            rw [ite_eq_right huv] at hv
            split_ifs at hu hv; omega
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul, hsq_e0, mul_zero, zero_add,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc_e0
        have hβ0 : β = 0 := (mul_eq_zero.mp hc_e0).resolve_right hcoeff₀S
        subst hβ0
        change α • (cVar (K := K) F S lam hl) ^ 2 + (0 : K) • zS.val = 0 at hcomb0
        rw [zero_smul, add_zero] at hcomb0
        have hα0 : α = 0 := by
          have hc := congrArg (fun f : subQ (K := K) F S => f.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) hcomb0
          rw [MvPolynomial.coeff_smul, smul_eq_mul, pow_two,
            show (cVar (K := K) F S lam hl : subQ (K := K) F S) * cVar F S lam hl =
              MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 2) 1 by
                change MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) = _
                rw [MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
            MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          exact hc
        exact ⟨hα0, rfl⟩
      · refine le_antisymm ?_ ?_
        · intro x hx
          obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
          obtain ⟨β, hzeq⟩ := hdecomp z.val hz ((subD p h ht hS).d_cycle z)
          rw [dite_eq_left hl, C_mul'] at hzeq
          let α := (z.val - β • zS.val).coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)
          have heq : (subD p h ht hS).cls z = α • sqCls + β • mixCls := by
            rw [← map_smul, ← map_smul, ← map_add]
            exact congrArg (subD p h ht hS).cls (Subtype.ext hzeq)
          rw [heq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        · rw [Submodule.span_le]
          rintro x (rfl | rfl)
          · exact (subD p h ht hS).mem_piece.mpr ⟨sqCyc, cVar_sq_mem_deg_two_weight hl, rfl⟩
          · exact (subD p h ht hS).mem_piece.mpr ⟨zS, hzS_mem, rfl⟩

/-- **Exact Manuscript Basis Formula under Chevalley Normalization (`prop:parabolic`, L3480–3486)**:
under `ChevalleyNormalized p h` (`eq:string` at string bottom `a = 0`), for ANY closed root subset
`S ⊇ Φ^+` and ANY `lam : F.P` with `2λ ≠ 0`, `2λ ∉ Φ`, and `(mixedPairs S (2λ)).Nonempty`:
1. `mixedSum F Φ (2λ)` and `mixedSum F S (2λ)` are BOTH cycles (`d_Q = 0`), with
   `resQ (mixedSum F Φ (2λ)) = mixedSum F S (2λ)`.
2. `[mixedSum F S (2λ)] ≠ 0` spans `H^2(Q(S))_{2λ}` when `λ ∉ S`, and `{[c_λ^2], [mixedSum F S (2λ)]}`
   is a linearly independent basis of `H^2(Q(S))_{2λ}` when `λ ∈ S`! -/
theorem parabolic_degree_two_nonzero_weight_basis_chevalley (red : G.Reductive)
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    (hchev : ChevalleyNormalized p h)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {lam : F.P} (h2ne : 2 • lam ≠ 0) (h2not : 2 • lam ∉ d.signedRoots)
    (hne : (mixedPairs S (2 • lam)).Nonempty) :
    let hΦ := signedRoots_isClosedRootSet d
    (subD p h ht hΦ).d (mixedSum F d.signedRoots (2 • lam)) = 0 ∧
    (subD p h ht hS).d (mixedSum F S (2 • lam)) = 0 ∧
    resQ (K := K) F hS.subset (mixedSum F d.signedRoots (2 • lam)) = mixedSum F S (2 • lam) ∧
    (∀ hcyc : (subD p h ht hS).d (mixedSum F S (2 • lam)) = 0,
      let mixCls : (subD p h ht hS).H := (subD p h ht hS).cls ⟨mixedSum F S (2 • lam), hcyc⟩
      mixCls ≠ 0 ∧
      (lam ∉ S → Hqw p h ht hS 2 (2 • lam) = Submodule.span K {mixCls}) ∧
      (∀ hl : lam ∈ S,
        let sqCls : (subD p h ht hS).H :=
          (subD p h ht hS).cls ⟨(cVar F S lam hl) ^ 2, cVar_sq_cycle p h ht hS hl⟩
        (∀ α β : K, α • sqCls + β • mixCls = 0 → α = 0 ∧ β = 0) ∧
        Hqw p h ht hS 2 (2 • lam) = Submodule.span K {sqCls, mixCls})) := by
  classical
  let hΦ := signedRoots_isClosedRootSet d
  obtain ⟨e₀, he₀⟩ := hne
  have he₀Φ : embedPair hS.subset e₀ ∈ mixedPairs d.signedRoots (2 • lam) :=
    embedPair_mem_mixedPairs hS.subset he₀
  obtain ⟨zΦ, hzΦ_mem, hdzΦ, hcoeffΦ⟩ := exists_mixed_cycle_full red p h ht hd h2ne h2not he₀Φ
  have hd_mixΦ : (subD p h ht hΦ).d (mixedSum F d.signedRoots (2 • lam)) = 0 :=
    mixedSum_cycle_of_chevalley_and_witness p h ht hd hchev hΦ
      (fun r hr => (d.mem_signedRoots r).mpr (Or.inl hr)) h2ne hzΦ_mem hdzΦ he₀Φ hcoeffΦ
  have hres_eq : resQ (K := K) F hS.subset (mixedSum F d.signedRoots (2 • lam)) =
      mixedSum F S (2 • lam) := resQ_mixedSum hS.subset (2 • lam)
  have hd_mixS : (subD p h ht hS).d (mixedSum F S (2 • lam)) = 0 := by
    rw [← hres_eq, resQ_d p h ht hS hΦ hS.subset, hd_mixΦ, map_zero]
  refine ⟨hd_mixΦ, hd_mixS, hres_eq, fun hcyc => ?_⟩
  let mixCyc : (subD p h ht hS).cycles := ⟨mixedSum F S (2 • lam), hcyc⟩
  let mixCls : (subD p h ht hS).H := (subD p h ht hS).cls mixCyc
  have hmix_mem : mixCyc.val ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam) :=
    mixedSum_mem_deg_two_weight S (2 • lam)
  have hcoeff_mix : mixCyc.val.coeff (pairMonomial S e₀) = 1 := by
    change (∑ e ∈ mixedPairs S (2 • lam), pairProd (K := K) F S e).coeff (pairMonomial S e₀) = 1
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem e₀ he₀]
    · rw [pairProd_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro e _ hne_e
      rw [pairProd_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right (fun h' => hne_e (pairMonomial_injective S h'))]
  have hcoeff_ne : mixCyc.val.coeff (pairMonomial S e₀) ≠ 0 := by rw [hcoeff_mix]; exact one_ne_zero
  obtain ⟨_, hdecomp⟩ :=
    cycle_two_decomp_of_mixed_witness p h ht hd hS hpos h2ne hmix_mem hcyc he₀ hcoeff_ne
  have hmix_ne : mixCls ≠ 0 := by
    intro h0
    have hval0 : mixCyc.val = 0 :=
      (cls_eq_iff_val_eq_of_deg_two_ne_zero p h ht hd hS h2ne (z₂ := 0)
        hmix_mem (Submodule.zero_mem _)).mp (h0.trans (map_zero _).symm)
    exact hcoeff_ne (by rw [hval0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  refine ⟨hmix_ne, fun hnot => ?_, fun hl => ?_⟩
  · refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
      obtain ⟨β, hzeq⟩ := hdecomp z.val hz ((subD p h ht hS).d_cycle z)
      rw [dite_eq_right hnot, zero_add] at hzeq
      have heq : (subD p h ht hS).cls z = β • mixCls := by
        rw [← map_smul]; exact congrArg (subD p h ht hS).cls (Subtype.ext hzeq)
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (subD p h ht hS).mem_piece.mpr ⟨mixCyc, hmix_mem, rfl⟩
  · let sqCyc : (subD p h ht hS).cycles := ⟨(cVar F S lam hl) ^ 2, cVar_sq_cycle p h ht hS hl⟩
    let sqCls : (subD p h ht hS).H := (subD p h ht hS).cls sqCyc
    constructor
    · intro α β hlin
      let combCyc : (subD p h ht hS).cycles := α • sqCyc + β • mixCyc
      have hcomb_mem : combCyc.val ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam) :=
        Submodule.add_mem _ (Submodule.smul_mem _ α (cVar_sq_mem_deg_two_weight hl))
          (Submodule.smul_mem _ β hmix_mem)
      have hcomb_cls : (subD p h ht hS).cls combCyc = 0 := by
        change (subD p h ht hS).cls (α • sqCyc + β • mixCyc) = 0
        rw [map_add, map_smul, map_smul]; exact hlin
      have hcomb0 : combCyc.val = 0 :=
        (cls_eq_iff_val_eq_of_deg_two_ne_zero p h ht hd hS h2ne (z₂ := 0)
          hcomb_mem (Submodule.zero_mem _)).mp (hcomb_cls.trans (map_zero _).symm)
      have hc_e0 := congrArg (fun f : subQ (K := K) F S => f.coeff (pairMonomial S e₀)) hcomb0
      change (α • (cVar (K := K) F S lam hl) ^ 2 + β • mixCyc.val).coeff (pairMonomial S e₀) =
        (0 : subQ (K := K) F S).coeff _ at hc_e0
      have hsq_e0 : ((cVar (K := K) F S lam hl) ^ 2).coeff (pairMonomial S e₀) = 0 := by
        rw [pow_two, show (cVar (K := K) F S lam hl : subQ (K := K) F S) * cVar F S lam hl =
          MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 2) 1 by
            change MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) *
              MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) = _
            rw [MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, ite_eq_right]
        induction e₀ using Sym2.ind with
        | _ u v =>
          obtain ⟨huv, _⟩ := mem_mixedPairs.mp he₀
          intro h'
          have hu := congrArg (fun g => g (Sum.inr u)) h'
          have hv := congrArg (fun g => g (Sum.inr v)) h'
          simp only [pairMonomial_mk, Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq, ite_true] at hu hv
          rw [ite_eq_right huv.symm] at hu
          rw [ite_eq_right huv] at hv
          split_ifs at hu hv; omega
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul, hsq_e0, mul_zero, zero_add,
        hcoeff_mix, mul_one, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc_e0
      subst hc_e0
      change α • (cVar (K := K) F S lam hl) ^ 2 + (0 : K) • mixCyc.val = 0 at hcomb0
      rw [zero_smul, add_zero] at hcomb0
      have hα0 : α = 0 := by
        have hc := congrArg (fun f : subQ (K := K) F S => f.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) hcomb0
        rw [MvPolynomial.coeff_smul, smul_eq_mul, pow_two,
          show (cVar (K := K) F S lam hl : subQ (K := K) F S) * cVar F S lam hl =
            MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 2) 1 by
              change MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) *
                MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 1) (1 : K) = _
              rw [MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
        exact hc
      exact ⟨hα0, rfl⟩
    · refine le_antisymm ?_ ?_
      · intro x hx
        obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
        obtain ⟨β, hzeq⟩ := hdecomp z.val hz ((subD p h ht hS).d_cycle z)
        rw [dite_eq_left hl, C_mul'] at hzeq
        let α := (z.val - β • mixCyc.val).coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)
        have heq : (subD p h ht hS).cls z = α • sqCls + β • mixCls := by
          rw [← map_smul, ← map_smul, ← map_add]
          exact congrArg (subD p h ht hS).cls (Subtype.ext hzeq)
        rw [heq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · rw [Submodule.span_le]
        rintro x (rfl | rfl)
        · exact (subD p h ht hS).mem_piece.mpr ⟨sqCyc, cVar_sq_mem_deg_two_weight hl, rfl⟩
        · exact (subD p h ht hS).mem_piece.mpr ⟨mixCyc, hmix_mem, rfl⟩

/-- **Main Theorem — Proposition 11.8 (`prop:parabolic`, `inputs/cohomology.tex` L3475–3532)**:
Complete low-degree (`q ≤ 2`) parabolic restriction surjectivity on restricted Lie cohomology:
1. **Unconditional (Category A)**: `q = 0` and `q = 1` are surjective for EVERY standard parabolic `S_J` (`J ⊆ Δ`).
2. **Unconditional (Category A)**: `q = 2` is surjective at EVERY nonzero weight `μ ≠ 0` for EVERY standard parabolic `S_J`.
3. **Unconditional (Category A — Exact Levi Equivalence)**: full degree-2 surjectivity
   `H^2(Q(Φ)) ↠ H^2(Q(S_J))` holds IF AND ONLY IF Levi weight-0 restriction
   `H^2(Q(Φ))_0 ↠ H^2(Q(Φ(L_J)))_0` is surjective!
4. **Unconditional (Category A — Borel `B^-`)**: for `J = ∅` (`S_∅ = Φ^+`), full restriction
   `H^q(Q(Φ)) ↠ H^q(Q(Φ^+))` is surjective for ALL `q ≤ 2` (including weight `0` in degree `2`)! -/
theorem parabolic_restriction_surjective_low_degrees (red : G.Reductive)
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) :
    let hΦ := signedRoots_isClosedRootSet d
    let hSJ := parabolicRoots_isClosedRootSet h.support hd hJ
    let hLJ := leviRoots_isClosedRootSet h.support hd hJ
    -- (1) Unconditional `q = 0` and `q = 1` surjectivity:
    (∀ q ≤ 1, ∀ y ∈ (subD p h ht hSJ).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
      ∃ x ∈ (subD p h ht hΦ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K q),
        resH p h ht hSJ hΦ hSJ.subset x = y) ∧
    -- (2) Unconditional `q = 2` surjectivity at ALL nonzero weights `μ ≠ 0`:
    (∀ μ : F.P, μ ≠ 0 → ∀ y ∈ Hqw p h ht hSJ 2 μ,
      ∃ x ∈ Hqw p h ht hΦ 2 μ, resH p h ht hSJ hΦ hSJ.subset x = y) ∧
    -- (3) Unconditional equivalence between full `q = 2` parabolic surjectivity and Levi weight-0 surjectivity:
    ((∀ y ∈ (subD p h ht hSJ).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K 2),
        ∃ x ∈ (subD p h ht hΦ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K 2),
          resH p h ht hSJ hΦ hSJ.subset x = y) ↔
      (∀ y ∈ Hqw p h ht hLJ 2 0,
        ∃ x ∈ Hqw p h ht hΦ 2 0, resH p h ht hLJ hΦ hLJ.subset x = y)) ∧
    -- (4) Unconditional full `q ≤ 2` surjectivity for `P^- = B^-` (`J = ∅`):
    (J = ∅ → ∀ q ≤ 2,
      ∀ y ∈ (subD p h ht hSJ).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
        ∃ x ∈ (subD p h ht hΦ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K q),
          resH p h ht hSJ hΦ hSJ.subset x = y) ∧
    -- (5) Unconditional full surjectivity for ALL `q : ℕ` when `P^- = G` (`J = Δ`):
    (J = simpleRoots d.roots → ∀ q : ℕ,
      ∀ y ∈ (subD p h ht hSJ).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
        ∃ x ∈ (subD p h ht hΦ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K q),
          resH p h ht hSJ hΦ hSJ.subset x = y) := by
  intro hΦ hSJ hLJ
  have hpos : d.roots ⊆ parabolicRoots d J := fun r hr => Finset.mem_union_left _ hr
  have hq01 : ∀ q ≤ 1,
      ∀ y ∈ (subD p h ht hSJ).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
        ∃ x ∈ (subD p h ht hΦ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K q),
          resH p h ht hSJ hΦ hSJ.subset x = y := by
    intro q hq
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
    · exact resH_surj_degree_zero p h ht hSJ
    · exact resH_surj_degree_one p h ht hd hSJ
  have hq2_nz : ∀ μ : F.P, μ ≠ 0 → ∀ y ∈ Hqw p h ht hSJ 2 μ,
      ∃ x ∈ Hqw p h ht hΦ 2 μ, resH p h ht hSJ hΦ hSJ.subset x = y :=
    fun μ hμ => resH_surj_degree_two_nonzero_weight red p h ht hd hSJ hpos hμ
  have hiff : (∀ y ∈ (subD p h ht hSJ).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K 2),
        ∃ x ∈ (subD p h ht hΦ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K 2),
          resH p h ht hSJ hΦ hSJ.subset x = y) ↔
      (∀ y ∈ Hqw p h ht hLJ 2 0,
        ∃ x ∈ Hqw p h ht hΦ 2 0, resH p h ht hLJ hΦ hLJ.subset x = y) := by
    have hiff0 := surj_parabolic_weight_zero_iff_levi p h ht hd hJ 2
    dsimp only at hiff0
    rw [← hiff0]
    constructor
    · intro hfull y hy
      obtain ⟨x, hx_deg, hx_eq⟩ := hfull y (Hqw_le_degree p h ht hSJ 2 0 hy)
      obtain ⟨z, hz_deg, rfl⟩ := (subD p h ht hΦ).mem_piece.mp hx_deg
      -- Project the lift `z` to weight `0`!
      let z0 : (subD p h ht hΦ).cycles :=
        ⟨weightProjQ F d.signedRoots 0 z.val, by
          change (subD p h ht hΦ).d (weightProjQ F d.signedRoots 0 z.val) = 0
          rw [weightProjQ_d p h ht hΦ, (subD p h ht hΦ).d_cycle z, map_zero]⟩
      refine ⟨(subD p h ht hΦ).cls z0,
        (subD p h ht hΦ).mem_piece.mpr ⟨z0, ⟨weightProjQ_homogeneous _ 0 hz_deg, weightProjQ_mem _ 0 _⟩, rfl⟩, ?_⟩
      -- Show `resH (cls z0) = y` using `resQ (weightProjQ 0 z) = weightProjQ 0 (resQ z)` and `y ∈ Hqw _ 2 0`!
      obtain ⟨yCyc, hyCyc, rfl⟩ := (subD p h ht hSJ).mem_piece.mp hy
      change (subD p h ht hSJ).cls ⟨resQ F hSJ.subset z.val, _⟩ = (subD p h ht hSJ).cls yCyc at hx_eq
      change (subD p h ht hSJ).cls ⟨resQ F hSJ.subset z0.val, _⟩ = (subD p h ht hSJ).cls yCyc
      rw [(subD p h ht hSJ).cls_eq_iff] at hx_eq ⊢
      obtain ⟨w, hw⟩ := hx_eq
      refine ⟨weightProjQ F (parabolicRoots d J) 0 w, ?_⟩
      rw [weightProjQ_d p h ht hSJ, hw, map_sub]
      change weightProjQ F (parabolicRoots d J) 0 (resQ F hSJ.subset z.val) -
          weightProjQ F (parabolicRoots d J) 0 yCyc.val =
        resQ F hSJ.subset (weightProjQ F d.signedRoots 0 z.val) - yCyc.val
      have hcomm : weightProjQ F (parabolicRoots d J) 0 (resQ F hSJ.subset z.val) =
          resQ F hSJ.subset (weightProjQ F d.signedRoots 0 z.val) := by
        conv_lhs => rw [← sum_weightProjQ (K := K) d.signedRoots z.val, map_sum, map_sum]
        have hproj_eq : ∀ (μ : F.P) (g : subQ (K := K) F (parabolicRoots d J)),
            g ∈ weightPart F (parabolicRoots d J) μ →
            weightProjQ F (parabolicRoots d J) 0 g = if μ = 0 then g else 0 := by
          intro μ g hg
          apply MvPolynomial.ext; intro m
          rw [coeff_weightProjQ]
          by_cases hμ : μ = 0
          · subst hμ; rw [ite_eq_left rfl]
            split_ifs with hm
            · rfl
            · symm; by_contra hne; exact hm (hg m hne)
          · rw [ite_eq_right hμ, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            split_ifs with hm
            · by_contra hne; exact hμ ((hg m hne).symm.trans hm)
            · rfl
        have hsum_step :
            ∑ μ ∈ z.val.support.image (monomialWeight d.signedRoots),
              weightProjQ F (parabolicRoots d J) 0 (resQ F hSJ.subset (weightProjQ F d.signedRoots μ z.val)) =
            ∑ μ ∈ z.val.support.image (monomialWeight d.signedRoots),
              if μ = 0 then resQ F hSJ.subset (weightProjQ F d.signedRoots 0 z.val) else 0 := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [hproj_eq μ _ (resQ_weightPart hSJ.subset (weightProjQ_mem d.signedRoots μ z.val))]
          split_ifs with hμ
          · subst hμ; rfl
          · rfl
        rw [hsum_step]
        by_cases h0mem : (0 : F.P) ∈ z.val.support.image (monomialWeight d.signedRoots)
        · rw [Finset.sum_eq_single_of_mem 0 h0mem]
          · exact ite_eq_left rfl
          · intro μ _ hμ0; exact ite_eq_right hμ0
        · rw [Finset.sum_eq_zero (fun μ hμ => by rw [ite_eq_right]; intro h0; exact h0mem (h0 ▸ hμ))]
          have hz0_zero : weightProjQ F d.signedRoots 0 z.val = 0 := by
            apply MvPolynomial.ext; intro m
            rw [coeff_weightProjQ, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            split_ifs with hm
            · by_contra hne
              exact h0mem (Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr hne, hm⟩)
            · rfl
          rw [hz0_zero, map_zero]
      have hy0_fix : weightProjQ F (parabolicRoots d J) 0 yCyc.val = yCyc.val := by
        apply MvPolynomial.ext; intro m
        rw [coeff_weightProjQ]
        split_ifs with hm
        · rfl
        · symm; by_contra hne; exact hm (hyCyc.2 m hne)
      rw [hcomm, hy0_fix]
    · intro hwt0
      apply resH_surj_degree_of_weightwise p h ht hSJ hΦ hSJ.subset 2
      intro μ y hy
      by_cases hμ0 : μ = 0
      · subst hμ0; exact hwt0 y hy
      · exact hq2_nz μ hμ0 y hy
  refine ⟨hq01, hq2_nz, hiff, fun hJemp q hq => ?_, fun hJall q y hy => ?_⟩
  · rcases (show q ≤ 1 ∨ q = 2 by omega) with h01 | rfl
    · exact hq01 q h01
    · rw [hiff]
      intro y hy
      have hLJ_emp : leviRoots d J = ∅ := by rw [hJemp, leviRoots_empty]
      let hE : IsClosedRootSet d ∅ := ⟨Finset.empty_subset _, fun _ ha => (Finset.notMem_empty _ ha).elim⟩
      have hbot : Hqw p h ht hLJ 2 0 = ⊥ := by
        rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
        have hx' : resH p h ht hE hLJ (by rw [hLJ_emp]) x = 0 := by
          have hmem := resH_maps_Hqw p h ht hE hLJ (by rw [hLJ_emp]) 2 0 hx
          rwa [Hqw_empty_two_zero_eq_bot p h ht, Submodule.mem_bot] at hmem
        have hback := congrArg (resH p h ht hLJ hE (by rw [hLJ_emp])) hx'
        rw [map_zero, resH_comp p h ht hLJ hE hLJ] at hback
        have hid : ∀ u : (subD p h ht hLJ).H, resH p h ht hLJ hLJ (Finset.Subset.refl _) u = u := by
          intro u
          obtain ⟨z, rfl⟩ := (subD p h ht hLJ).cls_surjective u
          change (subD p h ht hLJ).cls ⟨resQ F (Finset.Subset.refl _) z.val, _⟩ = _
          refine congrArg (subD p h ht hLJ).cls (Subtype.ext ?_)
          have hres_id : resQ (K := K) F (Finset.Subset.refl (leviRoots d J)) = AlgHom.id K _ := by
            apply MvPolynomial.algHom_ext; intro k
            cases k with
            | inl i => exact resQ_hVar _ i
            | inr a => exact resQ_cVar_mem _ a.property a.property
          exact AlgHom.congr_fun hres_id z.val
        rwa [hid] at hback
      rw [hbot, Submodule.mem_bot] at hy
      subst hy
      exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · -- `J = simpleRoots d.roots`: `parabolicRoots d J = d.signedRoots`, so `resH` is bijective in every degree `q`.
    have hSJ_all : parabolicRoots d J = d.signedRoots := by
      rw [hJall]; exact parabolicRoots_simpleRoots d h.support.positive
    have hback_sub : d.signedRoots ⊆ parabolicRoots d J := by rw [hSJ_all]
    refine ⟨resH p h ht hΦ hSJ hback_sub y, ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := (subD p h ht hSJ).mem_piece.mp hy
      exact (subD p h ht hΦ).mem_piece.mpr
        ⟨⟨resQ F hback_sub z.val, by
            change (subD p h ht hΦ).d (resQ F hback_sub z.val) = 0
            rw [resQ_d p h ht hΦ hSJ hback_sub z.val, (subD p h ht hSJ).d_cycle z, map_zero]⟩,
          resQ_homogeneous hback_sub hz, rfl⟩
    · rw [resH_comp p h ht hSJ hΦ hSJ hSJ.subset hback_sub]
      obtain ⟨z, rfl⟩ := (subD p h ht hSJ).cls_surjective y
      change (subD p h ht hSJ).cls ⟨resQ F (Finset.Subset.refl _) z.val, _⟩ = _
      refine congrArg (subD p h ht hSJ).cls (Subtype.ext ?_)
      have hres_id : resQ (K := K) F (Finset.Subset.refl (parabolicRoots d J)) = AlgHom.id K _ := by
        apply MvPolynomial.algHom_ext; intro k
        cases k with
        | inl i => exact resQ_hVar _ i
        | inr a => exact resQ_cVar_mem _ a.property a.property
      exact AlgHom.congr_fun hres_id z.val

/-- Helper: if `resH : (subD Φ).H → (subD S).H` is surjective on all of `(subD S).H`, then it is
surjective on every degree-weight piece `Hqw _ q μ`! -/
private theorem resH_surj_Hqw_of_surj (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) {S : Finset F.P} (hS : IsClosedRootSet d S)
    (hsurj : Function.Surjective (resH p h ht hS (signedRoots_isClosedRootSet d) hS.subset))
    (q : ℕ) (μ : F.P) :
    ∀ y ∈ Hqw p h ht hS q μ,
      ∃ x ∈ Hqw p h ht (signedRoots_isClosedRootSet d) q μ,
        resH p h ht hS (signedRoots_isClosedRootSet d) hS.subset x = y := by
  classical
  let hΦ := signedRoots_isClosedRootSet d
  intro y hy
  obtain ⟨x_all, hx_eq⟩ := hsurj y
  obtain ⟨z, rfl⟩ := (subD p h ht hΦ).cls_surjective x_all
  -- Project `z` to degree `q` and weight `μ`!
  let zqμ : subQ (K := K) F d.signedRoots := weightProjQ F d.signedRoots μ (homProj q z.val)
  have hdzqμ : (subD p h ht hΦ).d zqμ = 0 := by
    change (subD p h ht hΦ).d (weightProjQ F d.signedRoots μ (homProj q z.val)) = 0
    rw [weightProjQ_d p h ht hΦ, ← subD_homProj p h ht hΦ q z.val,
      (subD p h ht hΦ).d_cycle z, show homProj (q + 1) (0 : subQ (K := K) F d.signedRoots) = 0 from map_zero _,
      map_zero]
  let zCyc : (subD p h ht hΦ).cycles := ⟨zqμ, hdzqμ⟩
  refine ⟨(subD p h ht hΦ).cls zCyc,
    (subD p h ht hΦ).mem_piece.mpr ⟨zCyc, ⟨weightProjQ_homogeneous _ μ (homProj_mem q z.val),
      weightProjQ_mem _ μ _⟩, rfl⟩, ?_⟩
  obtain ⟨yCyc, hyCyc, rfl⟩ := (subD p h ht hS).mem_piece.mp hy
  change (subD p h ht hS).cls ⟨resQ F hS.subset z.val, _⟩ = (subD p h ht hS).cls yCyc at hx_eq
  change (subD p h ht hS).cls ⟨resQ F hS.subset zCyc.val, _⟩ = (subD p h ht hS).cls yCyc
  rw [(subD p h ht hS).cls_eq_iff] at hx_eq ⊢
  obtain ⟨w, hw⟩ := hx_eq
  -- Apply `weightProjQ S μ ∘ homProj q` to `d_S w = resQ z.val - yCyc.val`!
  -- Wait: `d_S` increases degree by 1 (`subD_homProj`), so `homProj q (d_S w) = d_S (homProj (q - 1) w)` when `q ≥ 1`,
  -- and `= 0` when `q = 0`!
  have hcomm_hom : ∀ (n : ℕ) (f : subQ (K := K) F d.signedRoots),
      homProj n (resQ F hS.subset f) = resQ F hS.subset (homProj n f) := by
    intro n f
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, homProj, map_sum]
    have hstep : ∀ i ∈ Finset.range (f.totalDegree + 1),
        MvPolynomial.homogeneousComponent n (resQ F hS.subset (MvPolynomial.homogeneousComponent i f)) =
          if i = n then resQ F hS.subset (MvPolynomial.homogeneousComponent n f) else 0 := by
      intro i _
      have hi : resQ F hS.subset (MvPolynomial.homogeneousComponent i f) ∈
          homogeneousSubmodule (SubIndex F S) K i :=
        resQ_homogeneous hS.subset (MvPolynomial.homogeneousComponent_isHomogeneous i f)
      by_cases hin : i = n
      · subst hin; rw [ite_eq_left rfl]; exact homProj_eq_self hi
      · rw [ite_eq_right hin]; exact homProj_eq_zero_of_ne hin hi
    rw [Finset.sum_congr rfl hstep]
    by_cases hn : n ∈ Finset.range (f.totalDegree + 1)
    · rw [Finset.sum_eq_single_of_mem n hn]
      · exact ite_eq_left rfl
      · intro i _ hin; exact ite_eq_right hin
    · rw [Finset.sum_eq_zero (fun i hi => by rw [ite_eq_right]; intro h'; exact hn (h' ▸ hi))]
      have h0 : homProj n f = 0 := by
        rw [homProj, MvPolynomial.homogeneousComponent_eq_zero' n f]
        intro m hm
        have hle : m.sum (fun _ k => k) ≤ f.totalDegree := by
          rw [MvPolynomial.totalDegree]; exact Finset.le_sup (f := fun m => m.sum fun _ k => k) hm
        have hgt : f.totalDegree < n := by have := Finset.mem_range.not.mp hn; omega
        rw [Finsupp.degree_apply]; change m.sum (fun _ k => k) ≠ n; omega
      rw [h0, map_zero]
  have hcomm_wt : ∀ (f : subQ (K := K) F d.signedRoots),
      weightProjQ F S μ (resQ F hS.subset f) = resQ F hS.subset (weightProjQ F d.signedRoots μ f) := by
    intro f
    have hproj_eq : ∀ (ν : F.P) (g : subQ (K := K) F S),
        g ∈ weightPart F S ν → weightProjQ F S μ g = if ν = μ then g else 0 := by
      intro ν g hg
      apply MvPolynomial.ext; intro m
      rw [coeff_weightProjQ]
      by_cases hν : ν = μ
      · subst hν; rw [ite_eq_left rfl]
        split_ifs with hm
        · rfl
        · symm; by_contra hne; exact hm (hg m hne)
      · rw [ite_eq_right hν, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hm
        · by_contra hne; exact hν ((hg m hne).symm.trans hm)
        · rfl
    conv_lhs => rw [← sum_weightProjQ (K := K) d.signedRoots f, map_sum, map_sum]
    have hstep : ∀ ν ∈ f.support.image (monomialWeight d.signedRoots),
        weightProjQ F S μ (resQ F hS.subset (weightProjQ F d.signedRoots ν f)) =
          if ν = μ then resQ F hS.subset (weightProjQ F d.signedRoots μ f) else 0 := by
      intro ν _
      rw [hproj_eq ν _ (resQ_weightPart hS.subset (weightProjQ_mem d.signedRoots ν f))]
      split_ifs with hν
      · subst hν; rfl
      · rfl
    rw [Finset.sum_congr rfl hstep]
    by_cases hμm : μ ∈ f.support.image (monomialWeight d.signedRoots)
    · rw [Finset.sum_eq_single_of_mem μ hμm]
      · exact ite_eq_left rfl
      · intro ν _ hνμ; exact ite_eq_right hνμ
    · rw [Finset.sum_eq_zero (fun ν hν => by rw [ite_eq_right]; intro h'; exact hμm (h' ▸ hν))]
      have h0 : weightProjQ F d.signedRoots μ f = 0 := by
        apply MvPolynomial.ext; intro m
        rw [coeff_weightProjQ, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hm
        · by_contra hne; exact hμm (Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr hne, hm⟩)
        · rfl
      rw [h0, map_zero]
  have hy_fix : weightProjQ F S μ (homProj q yCyc.val) = yCyc.val := by
    rw [homProj_eq_self hyCyc.1]
    apply MvPolynomial.ext; intro m
    rw [coeff_weightProjQ]
    split_ifs with hm
    · rfl
    · symm; by_contra hne; exact hm (hyCyc.2 m hne)
  cases q with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero]
    have h0 : homProj 0 ((subD p h ht hS).d w) = 0 := by
      have hsum_d : ∀ (s : Finset ℕ) (g : ℕ → subQ (K := K) F S),
          (subD p h ht hS).d (∑ i ∈ s, g i) = ∑ i ∈ s, (subD p h ht hS).d (g i) :=
        fun s g => map_sum (subD p h ht hS).d.toLinearMap g s
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent w, hsum_d, homProj, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact homProj_eq_zero_of_ne (Nat.succ_ne_zero i)
        (subD_homogeneous p h ht hS (MvPolynomial.homogeneousComponent_isHomogeneous i w))
    have h1 := congrArg (fun f => weightProjQ F S μ (homProj 0 f)) hw
    rw [h0, map_zero, show homProj 0 (resQ F hS.subset z.val - yCyc.val) =
        homProj 0 (resQ F hS.subset z.val) - homProj 0 yCyc.val from map_sub _ _ _,
      map_sub, hcomm_hom, hcomm_wt, hy_fix] at h1
    exact h1
  | succ q' =>
    refine ⟨weightProjQ F S μ (homProj q' w), ?_⟩
    rw [weightProjQ_d p h ht hS, ← subD_homProj p h ht hS q' w, hw,
      show homProj (q' + 1) (resQ F hS.subset z.val - yCyc.val) =
        homProj (q' + 1) (resQ F hS.subset z.val) - homProj (q' + 1) yCyc.val from map_sub _ _ _,
      map_sub, hcomm_hom, hcomm_wt, hy_fix]

/-- **Group-Level `FirstExt` Parabolic Surjectivity (`prop:parabolic`, Category A + Category B)**:
For ANY finite-type parabolic subgroup scheme `ι_P : P.Hom G` with injective tangent map onto
`subLie p (parabolicRoots d J)`:
1. **Unconditional (Category A)**: `ι_P.pullExt : G.FirstExtq q → P.FirstExtq q` is surjective
   for `q = 0` and `q = 1` (all `J ⊆ Δ`), and for `q = 2` when `J = ∅` (Borel `B^-`)!
2. **Conditional on Levi surjectivity (Category B)**: if `ι_L : L.Hom G` is a finite-type Levi
   subgroup scheme with injective tangent map onto `subLie p (leviRoots d J)` such that
   `Function.Surjective ι_L.pullExt`, then `ι_P.pullExt : G.FirstExtq q → P.FirstExtq q` is
   surjective for ALL `q ≤ 2`! -/
theorem parabolic_firstExt_surjective_low_degrees
    {B_P : Type} [CommRing B_P] [Algebra K B_P] [Algebra.FiniteType K B_P]
    {P : AffineGroup K B_P} (ι_P : P.Hom G)
    (red : G.Reductive) (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hd : d.NoDouble) {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    (hP_inj : Function.Injective ι_P.tangent)
    (hP_range : LinearMap.range ι_P.tangent =
      subLie p (parabolicRoots_isClosedRootSet h.support hd hJ).subset) :
    -- (1) Category A (unconditional): `q = 0, 1` for all `J`, and `q ≤ 2` for `J = ∅` (`B^-`)
    (∀ q ≤ 1, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι_P.pullExt x = y) ∧
    (J = ∅ → ∀ q ≤ 2, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι_P.pullExt x = y) ∧
    -- (2) Category B (from Levi `FirstExt` surjectivity): ALL `q ≤ 2` for EVERY standard parabolic `J`!
    (∀ {B_L : Type} [CommRing B_L] [Algebra K B_L] [Algebra.FiniteType K B_L]
        {L : AffineGroup K B_L} (ι_L : L.Hom G),
      Function.Injective ι_L.tangent →
      LinearMap.range ι_L.tangent = subLie p (leviRoots_isClosedRootSet h.support hd hJ).subset →
      Function.Surjective ι_L.pullExt →
      ∀ q ≤ 2, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι_P.pullExt x = y) := by
  let hΦ := signedRoots_isClosedRootSet d
  let hSJ := parabolicRoots_isClosedRootSet h.support hd hJ
  let hLJ := leviRoots_isClosedRootSet h.support hd hJ
  obtain ⟨eP, hG_deg, hP_deg, hP_sq⟩ := subgroup_pullExt_bridge ι_P p h ht hSJ hP_inj hP_range
  obtain ⟨hq01, _, hiff, hborel, _⟩ := parabolic_restriction_surjective_low_degrees red p h ht hd hJ
  have transport : ∀ q : ℕ,
      (∀ y ∈ (subD p h ht hSJ).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
        ∃ x ∈ (subD p h ht hΦ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K q),
          resH p h ht hSJ hΦ hSJ.subset x = y) →
      ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι_P.pullExt x = y := by
    intro q hsurj y hy
    obtain ⟨xH, hxH_deg, hxH_eq⟩ := hsurj (eP y) ((hP_deg q y).mp hy)
    let x := (fullModelEquivH p h ht).symm xH
    refine ⟨x, (hG_deg q x).mpr (by simpa [x] using hxH_deg), eP.injective ?_⟩
    rw [hP_sq x, show fullModelEquivH p h ht x = xH from (fullModelEquivH p h ht).apply_symm_apply xH, hxH_eq]
  refine ⟨fun q hq => transport q (hq01 q hq), fun hJ0 q hq => transport q (hborel hJ0 q hq), ?_⟩
  intro B_L _ _ _ L ι_L hL_inj hL_range hL_surj q hq
  rcases (show q ≤ 1 ∨ q = 2 by omega) with h01 | rfl
  · exact transport q (hq01 q h01)
  · apply transport 2
    rw [hiff]
    obtain ⟨eL, _, _, hL_sq⟩ := subgroup_pullExt_bridge ι_L p h ht hLJ hL_inj hL_range
    have hresL_surj : Function.Surjective (resH p h ht hLJ hΦ hLJ.subset) := by
      intro y
      obtain ⟨x, hx⟩ := hL_surj (eL.symm y)
      refine ⟨fullModelEquivH p h ht x, ?_⟩
      rw [← hL_sq x, hx, eL.apply_symm_apply]
    exact resH_surj_Hqw_of_surj p h ht hLJ hresL_surj 2 0

/-- **Category B Endgame Wiring (`prop:parabolic` + `ExtensionA204.SplittingUpgrades.surj_of_goodFiltration_and_upperSurj`)**:
Under the Donkin–Mathieu good-filtration hypothesis `LeviGoodRestriction` and highest-weight
surjectivity `LeviHighestSurjective` on the Levi subgroup `L_J`, restriction
`ι_P.pullExt : G.FirstExtq q → P.FirstExtq q` is surjective for EVERY standard parabolic `P_J^-`
through degree `q ≤ 2`! -/
theorem parabolic_firstExt_surjective_of_levi_good_and_highest
    {B_P B_L : Type} [CommRing B_P] [Algebra K B_P] [Algebra.FiniteType K B_P]
    [CommRing B_L] [Algebra K B_L] [Algebra.FiniteType K B_L]
    {P : AffineGroup K B_P} {L : AffineGroup K B_L}
    (ι_P : P.Hom G) (ι_L : L.Hom G)
    (redL : L.Reductive) (redG : G.Reductive)
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    (hP_inj : Function.Injective ι_P.tangent)
    (hP_range : LinearMap.range ι_P.tangent =
      subLie p (parabolicRoots_isClosedRootSet h.support hd hJ).subset)
    (hL_inj : Function.Injective ι_L.tangent)
    (hL_range : LinearMap.range ι_L.tangent =
      subLie p (leviRoots_isClosedRootSet h.support hd hJ).subset)
    {FL : L.Flag} (dL : FL.Data)
    (hgood : LeviGoodRestriction redG ι_L dL)
    (hhighest : LeviHighestSurjective redL redG ι_L FL) :
    ∀ q ≤ 2, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι_P.pullExt x = y := by
  obtain ⟨hGoodL⟩ := hgood
  have hwtL := (dL.schemeWeights_iff redL (L.extUntwist redL.smooth)).mp
    (dL.weights_and_degrees redL).ext
  obtain ⟨uN⟩ := hwtL.upper
  obtain ⟨hN⟩ := hwtL.height
  have hres_act : ∀ (g : L.Point K) (x : Untwist K G.FirstExt),
      Untwist.extend ι_L.pullExt (((G.extUntwist redG.smooth).alongHom ι_L).act g x) =
        (L.extUntwist redL.smooth).act g (Untwist.extend ι_L.pullExt x) := by
    intro g x
    apply (Untwist.of K L.FirstExt).symm.injective
    have h1 : (((G.extUntwist redG.smooth).alongHom ι_L).act g x) =
        (G.extUntwist redG.smooth).act (ι_L.point g) x := by
      rw [AlgebraAction.act, AlgebraAction.alongHom_point, AlgebraAction.act]
      have hbase : ι_L.point (base (Untwist K G.FirstExt) g) =
          base (Untwist K G.FirstExt) (ι_L.point g) :=
        Point.ext (AlgHom.ext fun _ => rfl)
      rw [hbase]
    rw [h1]
    change ι_L.pullExt (((G.extUntwist redG.smooth).act (ι_L.point g) x).val) =
      ((L.extUntwist redL.smooth).act g (Untwist.extend ι_L.pullExt x)).val
    unfold AffineGroup.extUntwist
    rw [AlgebraAction.untwist_act, AlgebraAction.untwist_act]
    change ι_L.pullExt (G.extAction.act (ι_L.point g) x.val) = L.extAction.act g (ι_L.pullExt x.val)
    rw [← AlgebraAction.act_rep, ← AlgebraAction.act_rep]
    have hdual : ι_L.dual (L.pointDual g) = G.pointDual (ι_L.point g) := by
      apply Dual.ext; intro b; exact (Hom.point_eval ι_L g b).symm
    have h := (AlgebraAction.over_action.mp ι_L.ext_over (L.pointDual g) x.val).symm
    rwa [hdual] at h
  have hsurj_untwist : Function.Surjective (Untwist.extend ι_L.pullExt) :=
    (surj_of_goodFiltration_and_upperSurj redL
      ((G.extUntwist redG.smooth).alongHom ι_L) (L.extUntwist redL.smooth)
      hGoodL uN hN (Untwist.extend ι_L.pullExt) hres_act hhighest).1
  have hL_surj : Function.Surjective ι_L.pullExt := fun y => by
    obtain ⟨ux, hux⟩ := hsurj_untwist (Untwist.of K L.FirstExt y)
    exact ⟨ux.val, (Untwist.of K L.FirstExt).injective hux⟩
  exact (parabolic_firstExt_surjective_low_degrees ι_P redG p h ht hd hJ hP_inj hP_range).2.2
    ι_L hL_inj hL_range hL_surj

end Proposition11_8

end
end CharTwo.Extension2C.ParabolicWeylLift
