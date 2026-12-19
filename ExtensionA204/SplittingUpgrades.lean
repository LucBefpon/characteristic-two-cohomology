import Extension.Splitting
import Extension.Integration
import Extension.RootWeights
import Extension.FaceData
import CharTwo.BarGradedRestrict
import CharTwo.LocalScalarCone
import CharTwo.BarScalarComparison
import CharTwo.ScalarPoints
import CharTwo.ManuscriptB

/-!
# Splitting, Rigidity, and Levi Upgrades (`a204c0d0`: `lem:rigid`, `thm:main`, `thm:weights`, `cor:field`)

This module closes the remaining hypotheses on rigidity, Levi compatibility, Levi surjectivity,
and arbitrary-field rational-basepoint descent from `cohomology.tex` (`a204c0d0`):

1. **Strengthened `lem:rigid` (`a204c0d0` L1256–1266, 100% unconditional):**
   - `lem_rigid_weights_zero_or_neg2` and `lem_rigid_eta_weights_subset`: the ONLY possible
     `η`-weights in `g^{J_X}` are `0` and `-2`.
2. **Arbitrary-field & perfect-field Levi compatibility (`thm:main` / `cor:field`, 100% unconditional):**
   - `splitting_commutes_levi_general` and `splitting_commutes_levi_perfect`: commutes with
     restriction to any Levi subgroup over ANY characteristic-two field `K` (and canonically over
     every perfect field `K`).
3. **Levi surjectivity (`thm:main` L186, `thm:weights` L243–244, `cor:field` L1571):**
   - **Part A (100% unconditional):** `levi_chamber_extension_selfDual` — root-system chamber
     perturbation extending `Φ_J⁺` to a positive system `P_new` of `Φ` making a `Φ_J`-dominant
     self-dual weight `λ` both `P_new`-dominant and `G`-self-dual (`w₀(P_new) λ = -λ`).
   - **Part B (100% unconditional):** `levi_surj_ext_iff_tate`, `levi_pullExt_graded_surj`,
     `levi_pullT_strict_of_surj`, and `levi_surj_descend_field`.
   - **Part C (explicit compiled reduction under Donkin–Mathieu `LeviGoodRestriction` + `LeviHighestSurjective`):**
     `LeviGoodRestriction`, `LeviHighestSurjective`, and `levi_surjective_of_good_and_highest`
     (via reordering finite good filtrations by height and `Hom_L(∇(a), ∇(i))`; note that
     `LeviHighestSurjective` is a separate explicit hypothesis alongside `LeviGoodRestriction`).
4. **Rational open-orbit pair descent (`cor:field`, 100% unconditional):**
   - `existsUnique_splitting_of_rational_pair`, `existsUnique_splitting_of_rational_open_pair`,
     and `constantReesEquiv_of_rational_open_pair` over ANY (possibly imperfect) char-2 field `K`.
-/

namespace CharTwo.ExtensionA204.SplittingUpgrades
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol CharTwo.Symbol.Jets
open CharTwo.Extension.ConstantRees CharTwo.Extension.RootWeights CharTwo.Extension.Rigidity
open CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.Splitting CharTwo.Extension.Integration CharTwo.Extension.FaceData
open CharTwo.Extension.WeylInvolutions
open Frontier.Tate Polynomial
open scoped TensorProduct

attribute [local instance] polyExtAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ### Section 1: Strengthened `lem:rigid` (`a204c0d0` L1256–1266) — 100% Unconditional -/

section RigidStrengthened

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}

private theorem weightProj_eq_zero_of_not_mem (v : G.lie) {μ : F.P}
    (hμ : μ ∉ d.adSplit.support v) : d.weightProj μ v = 0 :=
  d.adSplit.zero_outside hμ

private theorem sum_coeff_up {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

omit [Algebra.FiniteType K A] in
private theorem localAd_eta_inv_X_up (hs : p.RootSpaces) (hex : d.Expansion)
    (hw : d.InvolutiveLongest) (w : Kˣ) :
    localAd (F.T.τ (cocharacter d.η w))⁻¹ (p.curve (hs.support.strong p)).tangent =
      (w : K) ^ 2 • (p.curve (hs.support.strong p)).tangent := by
  let hstr := hs.support.strong p
  rw [← p.tangent_sum hstr, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hwt : F.T.Weight (-β) (p.vectors β) := by
    rw [p.vectors_eq (d.recursion.subset hβ)]
    exact Parameter.vector_weight _
  rw [← map_inv, hwt, character_inv, character_pair, neg_pair]
  have hdeg : Lattice.pair β d.η = 2 := hex.degree_root hw β hβ
  rw [hdeg, zpow_neg, inv_inv, zpow_two, Units.val_mul, ← sq]

omit [Algebra.FiniteType K A] in
private theorem localAd_eta_X_up (hs : p.RootSpaces) (hex : d.Expansion)
    (hw : d.InvolutiveLongest) (w : Kˣ) :
    localAd (F.T.τ (cocharacter d.η w)) (p.curve (hs.support.strong p)).tangent =
      ((w⁻¹ : Kˣ) : K) ^ 2 • (p.curve (hs.support.strong p)).tangent := by
  have hco : cocharacter d.η w⁻¹ = (cocharacter d.η w)⁻¹ := by
    funext i
    simp [cocharacter]
  have h := localAd_eta_inv_X_up hs hex hw w⁻¹
  rw [hco, map_inv, inv_inv] at h
  exact h

omit [Algebra.FiniteType K A] in
private theorem eta_normalizes_JX (hs : p.RootSpaces) (hex : d.Expansion)
    (hw : d.InvolutiveLongest) {h : G.Point K}
    (hh : localAd h (p.curve (hs.support.strong p)).tangent =
      (p.curve (hs.support.strong p)).tangent)
    (w : Kˣ) :
    localAd ((F.T.τ (cocharacter d.η w))⁻¹ * h * F.T.τ (cocharacter d.η w))
      (p.curve (hs.support.strong p)).tangent =
      (p.curve (hs.support.strong p)).tangent := by
  rw [localAd_mul, localAd_mul, localAd_eta_X_up hs hex hw w, map_smul, hh,
    map_smul, localAd_eta_inv_X_up hs hex hw w, smul_smul]
  have h1 : ((w⁻¹ : Kˣ) : K) ^ 2 * (w : K) ^ 2 = 1 := by
    rw [← mul_pow, Units.val_inv_eq_inv_val, inv_mul_cancel₀ w.ne_zero, one_pow]
  rw [h1, one_smul]

/-- The `η`-degree-`k` component of `v : G.lie` with respect to `d.adSplit`. -/
def etaComponent (d : F.Data) (k : ℤ) (v : G.lie) : G.lie :=
  ∑ μ ∈ (d.adSplit.support v).filter (fun μ => d.degree μ = k), d.weightProj μ v

private theorem weightProj_etaComponent (k : ℤ) (v : G.lie) (μ : F.P) :
    d.weightProj μ (etaComponent d k v) =
      if d.degree μ = k then d.weightProj μ v else 0 := by
  unfold etaComponent
  rw [map_sum]
  by_cases hμk : d.degree μ = k
  · rw [ite_eq_left hμk]
    by_cases hμS : μ ∈ d.adSplit.support v
    · have hmem : μ ∈ (d.adSplit.support v).filter (fun ν => d.degree ν = k) :=
        Finset.mem_filter.mpr ⟨hμS, hμk⟩
      rw [Finset.sum_eq_single μ]
      · exact d.weightProj_same (d.adEig.mp (d.adSplit.weight_proj μ v))
      · intro ν _ hνμ
        exact d.weightProj_other hνμ.symm (d.adEig.mp (d.adSplit.weight_proj ν v))
      · intro hnot; exact (hnot hmem).elim
    · rw [weightProj_eq_zero_of_not_mem v hμS]
      refine Finset.sum_eq_zero fun ν hν => ?_
      have hνS : ν ∈ d.adSplit.support v := (Finset.mem_filter.mp hν).1
      exact d.weightProj_other (fun he => hμS (he ▸ hνS))
        (d.adEig.mp (d.adSplit.weight_proj ν v))
  · rw [ite_eq_right hμk]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hνk : d.degree ν = k := (Finset.mem_filter.mp hν).2
    exact d.weightProj_other (fun he => hμk (he ▸ hνk))
      (d.adEig.mp (d.adSplit.weight_proj ν v))

private theorem localAd_eta_inv_etaComponent (k : ℤ) (v : G.lie) (z : Kˣ) :
    localAd (F.T.τ (cocharacter d.η z))⁻¹ (etaComponent d k v) =
      (↑(z ^ (-k)) : K) • etaComponent d k v := by
  unfold etaComponent
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμk : d.degree μ = k := (Finset.mem_filter.mp hμ).2
  have hwμ := d.adEig.mp (d.adSplit.weight_proj μ v)
  rw [← map_inv]
  change localAd (F.T.τ (cocharacter d.η z)⁻¹) (d.adSplit.proj μ v) = _
  rw [hwμ, character_inv, character_pair, zpow_neg]
  change (↑((z ^ d.degree μ)⁻¹) : K) • d.weightProj μ v = _
  rw [hμk]

/-- If `v ∈ G.lie` is fixed by `J_X`, then each `η`-homogeneous component `etaComponent d k v`
is individually fixed by `J_X`. -/
theorem fixed_by_JX_etaComponent (hs : p.RootSpaces) (hex : d.Expansion)
    (hw : d.InvolutiveLongest) {v : G.lie}
    (hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent → localAd h v = v)
    (k : ℤ) (h : G.Point K)
    (hh : localAd h (p.curve (hs.support.strong p)).tangent =
      (p.curve (hs.support.strong p)).tangent) :
    localAd h (etaComponent d k v) = etaComponent d k v := by
  set S := d.adSplit.support v
  set M : ℕ := S.sup (fun μ => (d.degree μ).natAbs)
  by_cases hk : k < -(M : ℤ)
  · have hemp : S.filter (fun μ => d.degree μ = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro μ hμ heq
      have hle : (d.degree μ).natAbs ≤ M := Finset.le_sup (f := fun ν => (d.degree ν).natAbs) hμ
      omega
    unfold etaComponent
    change localAd h (∑ μ ∈ S.filter (fun μ => d.degree μ = k), d.weightProj μ v) =
      ∑ μ ∈ S.filter (fun μ => d.degree μ = k), d.weightProj μ v
    rw [hemp, Finset.sum_empty, map_zero]
  · have hM_ge : ∀ μ ∈ S, 0 ≤ (M : ℤ) + d.degree μ := fun μ hμ => by
      have hle : (d.degree μ).natAbs ≤ M := Finset.le_sup (f := fun ν => (d.degree ν).natAbs) hμ
      omega
    have hk_ge : 0 ≤ (M : ℤ) + k := by omega
    apply G.lieBasis.ext_elem
    intro i
    let P_L : K[X] := ∑ μ ∈ S, Polynomial.monomial ((M : ℤ) + d.degree μ).toNat
      (G.lieBasis.repr (localAd h (d.weightProj μ v)) i)
    let P_R : K[X] := ∑ μ ∈ S, Polynomial.monomial ((M : ℤ) + d.degree μ).toNat
      (G.lieBasis.repr (d.weightProj μ v) i)
    have hP_eq : P_L = P_R := by
      apply poly_units_ext
      intro z
      have hconj_fix : localAd ((F.T.τ (cocharacter d.η z))⁻¹ * h * F.T.τ (cocharacter d.η z)) v = v :=
        hfix _ (eta_normalizes_JX hs hex hw hh z)
      have hact_eq : localAd h (localAd (F.T.τ (cocharacter d.η z)) v) =
          localAd (F.T.τ (cocharacter d.η z)) v := by
        have h1 := congrArg (localAd (F.T.τ (cocharacter d.η z))) hconj_fix
        rw [← localAd_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, localAd_mul] at h1
        exact h1
      have hdecomp : localAd (F.T.τ (cocharacter d.η z)) v =
          ∑ μ ∈ S, (↑(z ^ d.degree μ) : K) • d.weightProj μ v := by
        conv_lhs => rw [← d.adSplit.sum_proj v, map_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hwμ := d.adEig.mp (d.adSplit.weight_proj μ v)
        rw [hwμ, character_pair]
        rfl
      have heval_i := congrArg (fun w : G.lie => (z : K) ^ M * G.lieBasis.coord i w) hact_eq
      rw [hdecomp, map_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum] at heval_i
      have hpow : ∀ μ ∈ S, (z : K) ^ M * (↑(z ^ d.degree μ) : K) =
          (z : K) ^ ((M : ℤ) + d.degree μ).toNat := fun μ hμ => by
        have hz_eq : z ^ M * z ^ d.degree μ = z ^ ((M : ℤ) + d.degree μ).toNat := by
          rw [← zpow_natCast z M, ← zpow_add, ← zpow_natCast z, Int.toNat_of_nonneg (hM_ge μ hμ)]
        have hv := congrArg (fun u : Kˣ => (u : K)) hz_eq
        simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using hv
      have hL : P_L.eval (z : K) =
          ∑ μ ∈ S, (z : K) ^ M * G.lieBasis.coord i (localAd h ((↑(z ^ d.degree μ) : K) • d.weightProj μ v)) := by
        dsimp only [P_L]
        rw [show eval (z : K) _ = Polynomial.evalRingHom (z : K) _ from rfl, map_sum]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        change eval (z : K) _ = _
        rw [eval_monomial, map_smul, map_smul, smul_eq_mul, ← mul_assoc, hpow μ hμ, mul_comm]
        rfl
      have hR : P_R.eval (z : K) =
          ∑ μ ∈ S, (z : K) ^ M * G.lieBasis.coord i ((↑(z ^ d.degree μ) : K) • d.weightProj μ v) := by
        dsimp only [P_R]
        rw [show eval (z : K) _ = Polynomial.evalRingHom (z : K) _ from rfl, map_sum]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        change eval (z : K) _ = _
        rw [eval_monomial, map_smul, smul_eq_mul, ← mul_assoc, hpow μ hμ, mul_comm]
        rfl
      rw [hL, hR]
      exact heval_i
    have hcoeff := congrArg (fun q : K[X] => q.coeff ((M : ℤ) + k).toNat) hP_eq
    dsimp only [P_L, P_R] at hcoeff
    rw [sum_coeff_up, sum_coeff_up] at hcoeff
    have hiff : ∀ μ ∈ S, ((M : ℤ) + d.degree μ).toNat = ((M : ℤ) + k).toNat ↔ d.degree μ = k :=
      fun μ hμ => by have h1 := hM_ge μ hμ; omega
    have hL_c : ∑ μ ∈ S, (Polynomial.monomial ((M : ℤ) + d.degree μ).toNat
          (G.lieBasis.repr (localAd h (d.weightProj μ v)) i)).coeff ((M : ℤ) + k).toNat =
        G.lieBasis.repr (localAd h (etaComponent d k v)) i := by
      unfold etaComponent
      change _ = G.lieBasis.coord i (localAd h _)
      rw [map_sum, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hdeg : d.degree μ = k
      · rw [ite_eq_left ((hiff μ hμ).mpr hdeg), ite_eq_left hdeg]; rfl
      · rw [ite_eq_right (fun he => hdeg ((hiff μ hμ).mp he)), ite_eq_right hdeg]
    have hR_c : ∑ μ ∈ S, (Polynomial.monomial ((M : ℤ) + d.degree μ).toNat
          (G.lieBasis.repr (d.weightProj μ v) i)).coeff ((M : ℤ) + k).toNat =
        G.lieBasis.repr (etaComponent d k v) i := by
      unfold etaComponent
      change _ = G.lieBasis.coord i _
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hdeg : d.degree μ = k
      · rw [ite_eq_left ((hiff μ hμ).mpr hdeg), ite_eq_left hdeg]; rfl
      · rw [ite_eq_right (fun he => hdeg ((hiff μ hμ).mp he)), ite_eq_right hdeg]
    rw [hL_c, hR_c] at hcoeff
    exact hcoeff

omit [Algebra.FiniteType K A] in
private theorem torus_fixed_fixes_X_up (hs : p.RootSpaces)
    {t : Fin F.rank → Kˣ} (ht : ∀ β ∈ d.cascade, character β t = 1) :
    localAd (F.T.τ t) (p.curve (hs.support.strong p)).tangent =
      (p.curve (hs.support.strong p)).tangent := by
  let hstr := hs.support.strong p
  rw [← p.tangent_sum hstr, map_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hwt : F.T.Weight (-β) (p.vectors β) := by
    rw [p.vectors_eq (d.recursion.subset hβ)]
    exact Parameter.vector_weight _
  rw [hwt, character_neg, ht β hβ, inv_one, Units.val_one, one_smul]

private theorem fixed_by_JX_weights_mem_Gamma_up (hs : p.RootSpaces) (hex : d.Expansion)
    (hw : d.InvolutiveLongest) {v : G.lie}
    (hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent → localAd h v = v) :
    ∀ μ : F.P, d.weightProj μ v ≠ 0 → μ ∈ d.Γ := by
  intro μ hvμ_ne
  have hμ : μ ∈ d.adSplit.support v := by
    by_contra hnot; exact hvμ_ne (weightProj_eq_zero_of_not_mem v hnot)
  have hpair0 : ∀ c : F.Y, Lattice.pair (μ + d.w₀ μ) c = 0 := by
    intro c
    let y : F.Y := (2 : ℤ) • c - ∑ β ∈ d.cascade, Lattice.pair β c • d.coroot β
    have hβ0 : ∀ β₀ ∈ d.cascade, Lattice.pair β₀ y = 0 := by
      intro β₀ hβ₀
      dsimp only [y]
      rw [pair_sub, pair_smul, pair_sum]
      rw [Finset.sum_eq_single β₀]
      · rw [pair_smul, (d.reflection β₀ (d.recursion.subset hβ₀)).1]; ring
      · intro β hβ hne
        rw [pair_smul, hex.orthogonal hw hβ₀ hβ (Ne.symm hne), mul_zero]
      · intro hnot; exact (hnot hβ₀).elim
    have hco : ∀ s : Kˣ, character μ (cocharacter y s) = 1 := by
      intro s
      have hfix_s : localAd (F.T.τ (cocharacter y s)) v = v :=
        hfix (F.T.τ (cocharacter y s)) (torus_fixed_fixes_X_up hs fun β hβ => by
          rw [character_pair, hβ0 β hβ, zpow_zero])
      have hproj := congrArg (d.weightProj μ) hfix_s
      have hcomm : d.weightProj μ (localAd (F.T.τ (cocharacter y s)) v) =
          (character μ (cocharacter y s) : K) • d.weightProj μ v := by
        conv_lhs => rw [← d.adSplit.sum_proj v, map_sum, map_sum]
        rw [Finset.sum_eq_single μ]
        · have hwμ := d.adEig.mp (d.adSplit.weight_proj μ v)
          rw [hwμ, map_smul, d.weightProj_same hwμ]; rfl
        · intro b _ hbμ
          have hwb := d.adEig.mp (d.adSplit.weight_proj b v)
          rw [hwb, map_smul, d.weightProj_other hbμ.symm hwb, smul_zero]
        · intro hnot; exact (hnot hμ).elim
      rw [hcomm] at hproj
      exact Units.ext (smul_left_injective K hvμ_ne (by
        change (character μ (cocharacter y s) : K) • d.weightProj μ v = (1 : K) • d.weightProj μ v
        rw [one_smul]; exact hproj))
    have hμy : Lattice.pair μ y = 0 := by
      by_contra hne
      have hpow : ∀ s : Kˣ, s ^ (Lattice.pair μ y).natAbs = 1 := fun s => by
        have hs := hco s
        rw [character_pair] at hs
        rcases Int.natAbs_eq (Lattice.pair μ y) with hpos | hneg
        · rw [hpos, zpow_natCast] at hs; exact hs
        · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hs; exact hs
      have hpos : 0 < (Lattice.pair μ y).natAbs := Int.natAbs_pos.mpr hne
      have hpoly_zero : (X ^ (Lattice.pair μ y).natAbs - 1 : K[X]) = 0 := by
        apply poly_units_ext; intro s
        rw [eval_sub, eval_pow, eval_X, eval_one, ← Units.val_pow_eq_pow_val, hpow s,
          Units.val_one, sub_self, eval_zero]
      have h0 := congrArg (fun q : K[X] => q.coeff 0) hpoly_zero
      rw [coeff_sub, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hpos), coeff_one, ite_eq_left rfl,
        coeff_zero, zero_sub, neg_eq_zero] at h0
      exact one_ne_zero h0
    have hcalc : Lattice.pair μ y = Lattice.pair (μ + d.w₀ μ) c := by
      have hexp := hex μ
      have h1 : Lattice.pair (μ - d.w₀ μ) c =
          ∑ β ∈ d.cascade, Lattice.pair μ (d.coroot β) * Lattice.pair β c := by
        rw [hexp, sum_pair]
        refine Finset.sum_congr rfl fun β _ => by rw [smul_pair]
      have h2 : Lattice.pair μ y =
          2 * Lattice.pair μ c - ∑ β ∈ d.cascade, Lattice.pair β c * Lattice.pair μ (d.coroot β) := by
        dsimp only [y]
        rw [pair_sub, pair_smul, pair_sum]
        congr 1
        refine Finset.sum_congr rfl fun β _ => by rw [pair_smul, mul_comm]
      have hsum_eq : ∑ β ∈ d.cascade, Lattice.pair β c * Lattice.pair μ (d.coroot β) =
          Lattice.pair (μ - d.w₀ μ) c := by
        rw [h1]
        refine Finset.sum_congr rfl fun β _ => mul_comm _ _
      rw [h2, hsum_eq, sub_pair, add_pair]
      ring
    linarith
  rw [d.mem_Γ]
  have hsum0 : μ + d.w₀ μ = 0 := by
    funext i
    have hi := hpair0 (Pi.single i 1)
    unfold Lattice.pair at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa [Pi.single_eq_same] using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  exact eq_neg_of_add_eq_zero_left hsum0

/-- Any `J_X`-fixed vector `v ∈ G.lie` of strictly positive pure `η`-weight `k > 0` vanishes.
Proved directly via `localOrbit` matrix coefficients, `OrbitOnExt.lie`, and `EtaDegree`. -/
theorem fixed_by_JX_pos_eta_zero (red : G.Reductive) (rc : d.CascadeParameters)
    (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    {k : ℤ} (hk : 0 < k) {v : G.lie}
    (hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent → localAd h v = v)
    (heta : ∀ z : Kˣ, localAd (F.T.τ (cocharacter d.η z))⁻¹ v = (↑(z ^ (-k)) : K) • v) :
    v = 0 := by
  let := red.domain
  let hstr := hs.support.strong p
  let X := (p.curve hstr).tangent
  have hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
  obtain ⟨_, hX_rc, _, o⟩ := (d.orbits red).manuscript rc
  obtain ⟨_, _, hX_eq⟩ := rc.realizes he
  have hX_eq' : X = rc.X := hX_eq hstr
  have hce : coneEval X hX = coneEval rc.X hX_rc := by
    apply AlgHom.ext; intro b
    obtain ⟨qpoly, rfl⟩ := G.polyD.restrict_surjective b
    rw [coneEval_poly, coneEval_poly, hX_eq']
  have hlie_X : (G.coneAction red.smooth).OrbitRow (coneEval X hX)
      red.extEvaluation.toAlgHom F d.D := by
    rw [hce]; exact o.lie
  have hdeg_X : ∀ (q : ℕ) (x : G.FirstExt), x ∈ G.FirstExtq q →
      d.EtaDegree q ((G.coneAction red.smooth).pullOrbit (coneEval X hX)
        red.extEvaluation.toAlgHom x) := fun q x hx => by
    rw [hce]
    exact ((o.degree q _).mp ⟨x, hx, rfl⟩).2
  set eX := (G.coneAction red.smooth).pullOrbit (coneEval X hX) red.extEvaluation.toAlgHom
  set JX := (G.coneAction red.smooth).stabilizer (coneEval X hX)
  apply G.lieBasis.ext_elem
  intro i
  rw [map_zero, Finsupp.zero_apply]
  let f : A := localOrbit (G := G) v (MvPolynomial.X i)
  have hf_inv : f ∈ G.rightInvariants JX := by
    intro h hh
    have hhX : localAd h X = X := (mem_cone_stabilizer_iff red.smooth hX h).mp hh
    apply G.separating_of_smooth red.smooth
    intro g
    change G.regular (G.regularR h f) g = G.regular f g
    rw [G.regular_right]
    change (g * h).eval f = g.eval f
    rw [localOrbit_eval, localOrbit_eval, localAd_mul, hfix h hhX]
  have hf2_range : f ^ 2 ∈ (eX.range : Set A) := by
    rw [hlie_X.image]
    exact ⟨f, hf_inv, rfl⟩
  obtain ⟨x, hx_eq⟩ := hf2_range
  obtain ⟨b, rfl⟩ := G.barExt.surjective x
  obtain ⟨N, hN⟩ := Bar.sum_components b
  let c : ℕ → K := fun q => (1 : G.Point K).eval (eX (G.barExt (Bar.component K G.Aug q b)))
  have hpoly : Polynomial.C ((G.lieBasis.repr v i) ^ 2) =
      ∑ q ∈ Finset.range N, Polynomial.monomial (2 * k.toNat + 2 * q) (c q) := by
    apply poly_units_ext
    intro z
    have htz : (F.T.τ (cocharacter d.η z))⁻¹.eval (eX (G.barExt b)) =
        (F.T.τ (cocharacter d.η z))⁻¹.eval (f ^ 2) := congrArg (fun a : A => (F.T.τ (cocharacter d.η z))⁻¹.eval a) hx_eq
    have hlhs_f : (F.T.τ (cocharacter d.η z))⁻¹.eval (f ^ 2) =
        (↑(z ^ (-k)) : K) ^ 2 * (G.lieBasis.repr v i) ^ 2 := by
      rw [map_pow, localOrbit_eval, heta z, Restricted.atVector_X, map_smul,
        Finsupp.smul_apply, smul_eq_mul, mul_pow]
      rfl
    have hrhs_eX : (F.T.τ (cocharacter d.η z))⁻¹.eval (eX (G.barExt b)) =
        ∑ q ∈ Finset.range N, (z : K) ^ (2 * q) * c q := by
      conv_lhs => rw [← hN, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq_mem : G.barExt (Bar.component K G.Aug q b) ∈ G.FirstExtq q :=
        (G.barExt_mem_iff q _).mpr (Bar.component_mem K G.Aug b q)
      have hdeg := hdeg_X q _ hq_mem (1 : G.Point K) z
      rw [one_mul] at hdeg
      exact hdeg
    have heq_z : (↑(z ^ (-k)) : K) ^ 2 * (G.lieBasis.repr v i) ^ 2 =
        ∑ q ∈ Finset.range N, (z : K) ^ (2 * q) * c q :=
      hlhs_f.symm.trans (htz.symm.trans hrhs_eX)
    have hmul := congrArg (fun t : K => (z : K) ^ (2 * k.toNat) * t) heq_z
    have hcancel : (z : K) ^ (2 * k.toNat) * (↑(z ^ (-k)) : K) ^ 2 = 1 := by
      have hu : z ^ (2 * k.toNat) * (z ^ (-k)) ^ 2 = 1 := by
        rw [← zpow_natCast z (2 * k.toNat), ← zpow_natCast (z ^ (-k)) 2, ← zpow_mul, ← zpow_add]
        have hexp : ((2 * k.toNat : ℕ) : ℤ) + (-k) * (2 : ℕ) = 0 := by
          push_cast; rw [Int.toNat_of_nonneg (le_of_lt hk)]; ring
        rw [hexp, zpow_zero]
      have hv := congrArg (fun u : Kˣ => (u : K)) hu
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] using hv
    rw [← mul_assoc, hcancel, one_mul, Finset.mul_sum] at hmul
    rw [eval_C, show eval (z : K) _ = Polynomial.evalRingHom (z : K) _ from rfl, map_sum]
    rw [hmul]
    refine Finset.sum_congr rfl fun q _ => ?_
    change _ = eval (z : K) _
    rw [eval_monomial, pow_add, ← mul_assoc, mul_comm (c q)]
  have hcoeff0 := congrArg (fun q : K[X] => q.coeff 0) hpoly
  rw [coeff_C_zero, sum_coeff_up] at hcoeff0
  have hk_pos : 0 < k.toNat := by omega
  have hrhs0 : ∑ q ∈ Finset.range N, (Polynomial.monomial (2 * k.toNat + 2 * q) (c q)).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  rw [hrhs0] at hcoeff0
  exact sq_eq_zero_iff.mp hcoeff0

/-- **Strengthened Lemma `lem:rigid` (`a204c0d0` L1256–1266, 100% UNCONDITIONAL):**
The ONLY possible `η`-weights in `g^{J_X}` are `0` and `-2`. -/
theorem lem_rigid_weights_zero_or_neg2 (fr : NCompatFrame p) (red : G.Reductive)
    (rc : d.CascadeParameters) (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus)
    {v : G.lie}
    (hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent → localAd h v = v)
    (μ : F.P) (h0 : d.degree μ ≠ 0) (hm2 : d.degree μ ≠ -2) :
    d.weightProj μ v = 0 := by
  by_contra hvμ_ne
  have hμΓ : μ ∈ d.Γ := fixed_by_JX_weights_mem_Gamma_up hs hex hw hfix μ hvμ_ne
  have hμ_nz : μ ≠ 0 := fun h => h0 (by rw [h, d.degree_zero])
  have hμ_signed : μ ∈ d.signedRoots := by
    rcases hs.support μ hμ_nz (d.weightProj μ v) hvμ_ne
        (d.adEig.mp (d.adSplit.weight_proj μ v)) with hpos | hneg
    · exact (d.mem_signedRoots μ).mpr (Or.inl hpos)
    · exact (d.mem_signedRoots μ).mpr (Or.inr hneg)
  have hμ_neg : μ ∈ Extension.RootWeights.negatedRoots d :=
    (Extension.RootWeights.mem_negatedRoots d).mpr
      ⟨hμ_signed, neg_eq_iff_eq_neg.mp ((d.mem_Γ μ).mp hμΓ).symm⟩
  have hbd := negatedRoots_degree_bounds d hex hμ_neg
  have hev := negatedRoots_degree_even d red hμ_neg
  obtain ⟨m, hm⟩ := hev
  have hcases : d.degree μ = -4 ∨ 0 < d.degree μ := by omega
  set k := d.degree μ
  have hvk_fix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent →
      localAd h (etaComponent d k v) = etaComponent d k v :=
    fun h hh => fixed_by_JX_etaComponent hs hex hw hfix k h hh
  have hvk_zero : etaComponent d k v = 0 := by
    rcases hcases with hk4 | hkpos
    · apply lem_rigid_at_X fr red rc hs he hnod hrank hex hp hw himp hopp hvk_fix
      intro ν hν4
      rw [weightProj_etaComponent]
      exact ite_eq_right (fun h => hν4 (h.trans hk4))
    · exact fixed_by_JX_pos_eta_zero red rc hs he hkpos hvk_fix
        (localAd_eta_inv_etaComponent k v)
  have hproj := congrArg (d.weightProj μ) hvk_zero
  rw [weightProj_etaComponent, ite_eq_left rfl, map_zero] at hproj
  exact hvμ_ne hproj

/-- Equivalent weight-support formulation of strengthened `lem:rigid` (`a204c0d0` L1256–1266):
every `T`-weight `μ` with nonzero projection in `v ∈ g^{J_X}` has `η`-degree `0` or `-2`. -/
theorem lem_rigid_eta_weights_subset (fr : NCompatFrame p) (red : G.Reductive)
    (rc : d.CascadeParameters) (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus)
    {v : G.lie}
    (hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent → localAd h v = v)
    {μ : F.P} (hμ : d.weightProj μ v ≠ 0) :
    d.degree μ = 0 ∨ d.degree μ = -2 := by
  by_contra hnot
  push Not at hnot
  exact hμ (lem_rigid_weights_zero_or_neg2 fr red rc hs he hnod hrank hex hp hw himp hopp
    hfix μ hnot.1 hnot.2)

/-- Decomposition corollary of strengthened `lem:rigid`: every `v ∈ g^{J_X}` is the sum of its
`η`-degree `0` and `η`-degree `-2` components. -/
theorem lem_rigid_eq_sum_zero_neg2 (fr : NCompatFrame p) (red : G.Reductive)
    (rc : d.CascadeParameters) (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus)
    {v : G.lie}
    (hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent → localAd h v = v) :
    v = etaComponent d 0 v + etaComponent d (-2) v := by
  apply sub_eq_zero.mp
  apply d.adSplit.zero_of_proj
  intro μ
  change d.weightProj μ (v - (etaComponent d 0 v + etaComponent d (-2) v)) = 0
  rw [map_sub, map_add, weightProj_etaComponent, weightProj_etaComponent]
  by_cases h0 : d.degree μ = 0
  · rw [ite_eq_left h0, ite_eq_right (by omega), add_zero, sub_self]
  · by_cases hm2 : d.degree μ = -2
    · rw [ite_eq_right h0, ite_eq_left hm2, zero_add, sub_self]
    · rw [ite_eq_right h0, ite_eq_right hm2, add_zero, sub_zero]
      exact lem_rigid_weights_zero_or_neg2 fr red rc hs he hnod hrank hex hp hw himp hopp
        hfix μ h0 hm2

end RigidStrengthened

/-! ### Section 2: Arbitrary-Field & Perfect-Field Levi Compatibility (`thm:main` / `cor:field`) -/

section LeviCompatGeneral

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- **Levi-subgroup compatibility over EVERY characteristic-two field `K` (`thm:main` / `cor:field`,
100% UNCONDITIONAL):**
Whenever `ι : L.Hom G` becomes a Levi subgroup inclusion after extending scalars to
`AlgebraicClosure K`, any splittings `φL` and `φG` over `K` commute with restriction along `ι`. -/
theorem splitting_commutes_levi_general (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G)
    (hι_inj : Function.Injective (ι.scalarExtension (AlgebraicClosure K)).tangent)
    (S : Set ((L.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K)))
    (hS_cent : ∀ s ∈ S, ∀ g : (L.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K),
      s * g = g * s)
    (hS_lie : ∀ v : (G.extendField (AlgebraicClosure K)).lie,
      (∀ s ∈ S, localAd ((ι.scalarExtension (AlgebraicClosure K)).point s) v = v) →
      ∃ w : (L.extendField (AlgebraicClosure K)).lie,
        (ι.scalarExtension (AlgebraicClosure K)).tangent w = v)
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G.FirstExt ≃ₐ[K] G.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G redG φG)
    (x : G.FirstExt) :
    ι.pullT (φG x) = φL (ι.pullExt x) := by
  let Lbar := AlgebraicClosure K
  apply (L.scalarT_extends Lbar).injective
  have h1 : L.scalarT Lbar (ι.pullT (φG x)) =
      (ι.scalarExtension Lbar).pullT (G.scalarT Lbar (φG x)) := by
    obtain ⟨a, ha⟩ := Symbol.cls_surjective G.σ.toRingHom (φG x)
    rw [← ha]
    rfl
  have h2 : L.scalarT Lbar (φL (ι.pullExt x)) =
      extendSplitting Lbar φL (L.scalarExt Lbar (ι.pullExt x)) :=
    (extendSplitting_scalar Lbar φL (ι.pullExt x)).symm
  have h3 : L.scalarExt Lbar (ι.pullExt x) =
      (ι.scalarExtension Lbar).pullExt (G.scalarExt Lbar x) := by
    obtain ⟨b, rfl⟩ := G.barExt.surjective x
    rw [ι.pullExt_barExt, L.scalarExt_bar, G.scalarExt_bar,
      (ι.scalarExtension Lbar).pullExt_barExt]
    exact congrArg (L.extendField Lbar).barExt (ι.scalarBarH_natural Lbar b).symm
  rw [h1, ← extendSplitting_scalar Lbar φG x, h2, h3]
  exact splitting_commutes_levi (redL.extendField Lbar) (redG.extendField Lbar)
    (ι.scalarExtension Lbar) hι_inj S hS_cent hS_lie
    (hφL.baseChange Lbar) (hφG.baseChange Lbar) (G.scalarExt Lbar x)

/-- **Perfect-field Levi compatibility (`cor:field`, 100% UNCONDITIONAL):**
Instantiation of `splitting_commutes_levi_general` to the canonical splittings over any perfect
characteristic-two field `K`. -/
theorem splitting_commutes_levi_perfect [PerfectField K]
    (redL : L.Reductive) (redG : G.Reductive) (ι : L.Hom G)
    (hι_inj : Function.Injective (ι.scalarExtension (AlgebraicClosure K)).tangent)
    (S : Set ((L.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K)))
    (hS_cent : ∀ s ∈ S, ∀ g : (L.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K),
      s * g = g * s)
    (hS_lie : ∀ v : (G.extendField (AlgebraicClosure K)).lie,
      (∀ s ∈ S, localAd ((ι.scalarExtension (AlgebraicClosure K)).point s) v = v) →
      ∃ w : (L.extendField (AlgebraicClosure K)).lie,
        (ι.scalarExtension (AlgebraicClosure K)).tangent w = v)
    (x : G.FirstExt) :
    ι.pullT (canonicalSplittingPerfect redG x) = canonicalSplittingPerfect redL (ι.pullExt x) :=
  splitting_commutes_levi_general redL redG ι hι_inj S hS_cent hS_lie
    (canonicalSplittingPerfect_spec redL) (canonicalSplittingPerfect_spec redG) x

end LeviCompatGeneral

/-! ### Section 3: Levi Surjectivity (`thm:main` L186, `thm:weights` L243–244, `cor:field` L1571) -/

/-! #### Part 3A (100% Unconditional): Root-System Chamber Perturbation & Self-Duality (`a204c0d0` L1496–1500) -/

section LeviChamberPerturbation

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open Classical in
/-- The perturbed positive system `P_new` of `d.signedRoots` defined lexicographically by
`(d.metric lam α, α ∈ d.roots)`. -/
def perturbedPositive (d : F.Data) (lam : F.P) : Finset F.P :=
  d.signedRoots.filter (fun α => 0 < d.metric lam α ∨ (d.metric lam α = 0 ∧ α ∈ d.roots))

private theorem metric_add_right (d : F.Data) (x y z : F.P) :
    d.metric x (y + z) = d.metric x y + d.metric x z := by
  rw [d.metric_symm, d.index_metric_add, d.metric_symm y x, d.metric_symm z x]

private theorem metric_neg_right (d : F.Data) (x y : F.P) :
    d.metric x (-y) = -d.metric x y := by
  rw [d.metric_symm, d.metric_neg, d.metric_symm]

omit [Infinite K] in
private theorem reflections_inv {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) :
    ∃ w_inv : Module.End ℤ F.P, w_inv ∈ d.reflections ∧ w * w_inv = 1 ∧ w_inv * w = 1 := by
  induction hw using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩
    exact ⟨d.rootReflection a, d.reflection_mem a ha,
      d.reflection_involution a ha, d.reflection_involution a ha⟩
  | one => exact ⟨1, d.reflections.one_mem, mul_one 1, mul_one 1⟩
  | mul u v _ _ hu hv =>
    obtain ⟨ui, hui, h1, h2⟩ := hu
    obtain ⟨vi, hvi, h3, h4⟩ := hv
    refine ⟨vi * ui, d.reflections.mul_mem hvi hui, ?_, ?_⟩
    · calc (u * v) * (vi * ui) = u * (v * vi) * ui := by simp [mul_assoc]
        _ = 1 := by rw [h3, mul_one, h1]
    · calc (vi * ui) * (u * v) = vi * (ui * u) * v := by simp [mul_assoc]
        _ = 1 := by rw [h2, mul_one, h4]

private theorem reflections_metric_invariant {w : Module.End ℤ F.P} (hw : w ∈ d.reflections)
    (x y : F.P) :
    d.metric (w x) (w y) = d.metric x y := by
  induction hw using Submonoid.closure_induction generalizing x y with
  | mem u hu =>
    rcases hu with ⟨a, ha, rfl⟩
    exact d.metric_invariant ha x y
  | one => rfl
  | mul u v _ _ hu hv => exact (hu (v x) (v y)).trans (hv x y)

omit [Infinite K] in
private theorem reflections_signedRoots (h : d.RootSupport) {w : Module.End ℤ F.P}
    (hw : w ∈ d.reflections) {α : F.P} (hα : α ∈ d.signedRoots) :
    w α ∈ d.signedRoots := by
  induction hw using Submonoid.closure_induction generalizing α with
  | mem u hu =>
    rcases hu with ⟨a, ha, rfl⟩
    rw [d.mem_signedRoots] at hα ⊢
    rcases hα with hpos | hneg
    · exact h.signed a ha α hpos
    · rcases h.signed a ha (-α) hneg with h1 | h2
      · rw [map_neg] at h1; exact Or.inr h1
      · rw [map_neg, neg_neg] at h2; exact Or.inl h2
  | one => exact hα
  | mul u v _ _ hu hv => exact hu (hv hα)

private theorem reflection_conj {u ui : Module.End ℤ F.P} (hu : u ∈ d.reflections)
    (huv : u * ui = 1) {β : F.P} (hβ : β ∈ d.roots) (huβ : u β ∈ d.roots) :
    u * d.rootReflection β * ui = d.rootReflection (u β) := by
  apply LinearMap.ext
  intro x
  have hux : u (ui x) = x := DFunLike.congr_fun huv x
  change u (d.rootReflection β (ui x)) = d.rootReflection (u β) x
  rw [d.reflection_apply β, map_sub, map_smul, hux, d.reflection_apply (u β)]
  congr 1; congr 1
  have hm_eq : d.metric (u β) (u β) = d.metric β β := reflections_metric_invariant hu β β
  have hm_pos : 0 < d.metric (u β) (u β) := d.metric_pos ((d.positive _).mp huβ).1
  have h1 : Lattice.pair (ui x) (d.coroot β) * d.metric β β = 2 * d.metric (ui x) β :=
    d.metric_pair hβ (ui x)
  have h2 : d.metric (ui x) β = d.metric x (u β) := by
    have := reflections_metric_invariant hu (ui x) β
    rw [hux] at this
    exact this.symm
  have h3 : Lattice.pair x (d.coroot (u β)) * d.metric (u β) (u β) = 2 * d.metric x (u β) :=
    d.metric_pair huβ x
  have hmul : Lattice.pair (ui x) (d.coroot β) * d.metric (u β) (u β) =
      Lattice.pair x (d.coroot (u β)) * d.metric (u β) (u β) := by
    calc Lattice.pair (ui x) (d.coroot β) * d.metric (u β) (u β)
        = Lattice.pair (ui x) (d.coroot β) * d.metric β β := by rw [hm_eq]
      _ = 2 * d.metric (ui x) β := h1
      _ = 2 * d.metric x (u β) := by rw [h2]
      _ = Lattice.pair x (d.coroot (u β)) * d.metric (u β) (u β) := h3.symm
  exact mul_right_cancel₀ hm_pos.ne' hmul

private def simpleReflSubmonoid (d : F.Data) : Submonoid (Module.End ℤ F.P) :=
  Submonoid.closure {s | ∃ α ∈ simpleRoots d.roots, s = d.rootReflection α}

private theorem reflections_eq_simpleRefl (h : d.RootSupport) (hd : d.NoDouble) :
    d.reflections = simpleReflSubmonoid d := by
  apply le_antisymm
  · refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨β, hβ, rfl⟩
    have aux : ∀ (n : ℕ) (γ : F.P), γ ∈ d.roots → d.height γ ≤ n →
        d.rootReflection γ ∈ simpleReflSubmonoid d := by
      intro n
      induction n with
      | zero =>
        intro γ hγ hle
        have hpos := h.positive γ hγ
        omega
      | succ n ih =>
        intro γ hγ hle
        by_cases hsimp : γ ∈ simpleRoots d.roots
        · exact Submonoid.subset_closure ⟨γ, hsimp, rfl⟩
        · have hcl : γ ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
            rw [← h.positive.simple_closure (Finset.Subset.refl _)]
            exact AddSubmonoid.subset_closure hγ
          have hex : ∃ α ∈ simpleRoots d.roots, 0 < d.metric γ α := by
            by_contra hall
            push Not at hall
            have hle_all : ∀ z ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P),
                d.metric γ z ≤ 0 := by
              intro z hz
              induction hz using AddSubmonoid.closure_induction with
              | mem α hα => exact hall α hα
              | zero => simp [Data.metric]
              | add x y _ _ hx hy => rw [metric_add_right]; omega
            have hle0 : d.metric γ γ ≤ 0 := hle_all γ hcl
            have hpos := d.metric_pos ((d.positive γ).mp hγ).1
            omega
          obtain ⟨α, hα_simp, hα_met⟩ := hex
          have hαr : α ∈ d.roots := (mem_simpleRoots.mp hα_simp).1
          have hne : α ≠ γ := fun he => hsimp (he ▸ hα_simp)
          have hpair_pos : 0 < Lattice.pair γ (d.coroot α) := by
            have hm := d.metric_pair hαr γ
            have hpos := d.metric_pos ((d.positive α).mp hαr).1
            nlinarith
          have hγ'_mem : d.rootReflection α γ ∈ d.roots := h.simple_reflects hd hα_simp hγ hne
          have hγ'_ht : d.height (d.rootReflection α γ) ≤ n := by
            rw [d.reflection_apply α γ, Data.height, sub_pair, smul_pair]
            have hα_ht : 0 < d.height α := h.positive α hαr
            change d.height γ - Lattice.pair γ (d.coroot α) * d.height α ≤ n
            push_cast at hle
            nlinarith
          have ihγ' : d.rootReflection (d.rootReflection α γ) ∈ simpleReflSubmonoid d :=
            ih _ hγ'_mem hγ'_ht
          have hconj : d.rootReflection α * d.rootReflection (d.rootReflection α γ) *
              d.rootReflection α = d.rootReflection γ := by
            have h1 := reflection_conj (d := d) (d.reflection_mem α hαr)
              (d.reflection_involution α hαr) hγ'_mem (by
                have hinv := DFunLike.congr_fun (d.reflection_involution α hαr) γ
                change d.rootReflection α (d.rootReflection α γ) = γ at hinv
                rwa [hinv])
            have hinv : d.rootReflection α (d.rootReflection α γ) = γ :=
              DFunLike.congr_fun (d.reflection_involution α hαr) γ
            rwa [hinv] at h1
          rw [← hconj]
          have hsα : d.rootReflection α ∈ simpleReflSubmonoid d :=
            Submonoid.subset_closure ⟨α, hα_simp, rfl⟩
          exact (simpleReflSubmonoid d).mul_mem
            ((simpleReflSubmonoid d).mul_mem hsα ihγ') hsα
    exact aux (d.height β).toNat β hβ (by omega)
  · refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact d.reflection_mem α (mem_simpleRoots.mp hα).1

private def prodSimpleRefl (d : F.Data) (l : List F.P) : Module.End ℤ F.P :=
  (l.map d.rootReflection).prod

omit [Infinite K] in
private theorem prodSimpleRefl_mem (l : List F.P) (hl : ∀ α ∈ l, α ∈ simpleRoots d.roots) :
    prodSimpleRefl d l ∈ d.reflections := by
  induction l with
  | nil => exact d.reflections.one_mem
  | cons a t ih =>
    simp only [prodSimpleRefl, List.map_cons, List.prod_cons]
    exact d.reflections.mul_mem
      (d.reflection_mem a (mem_simpleRoots.mp (hl a List.mem_cons_self)).1)
      (ih fun b hb => hl b (List.mem_cons_of_mem a hb))

private theorem exists_simple_word (h : d.RootSupport) (hd : d.NoDouble)
    {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) :
    ∃ l : List F.P, (∀ α ∈ l, α ∈ simpleRoots d.roots) ∧ prodSimpleRefl d l = w := by
  rw [reflections_eq_simpleRefl h hd] at hw
  induction hw using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨α, hα, rfl⟩
    refine ⟨[α], ?_, by simp [prodSimpleRefl]⟩
    intro β hβ
    rw [List.mem_singleton.mp hβ]; exact hα
  | one => exact ⟨[], fun _ h => by simp at h, rfl⟩
  | mul u v _ _ hu hv =>
    obtain ⟨lu, hlu, rfl⟩ := hu
    obtain ⟨lv, hlv, rfl⟩ := hv
    refine ⟨lu ++ lv, fun α hα => ?_, by simp [prodSimpleRefl]⟩
    rcases List.mem_append.mp hα with h1 | h2
    · exact hlu α h1
    · exact hlv α h2

private theorem word_delete_of_neg_root (h : d.RootSupport) (hd : d.NoDouble)
    (l : List F.P) (hl : ∀ α ∈ l, α ∈ simpleRoots d.roots)
    {α : F.P} (hα : α ∈ simpleRoots d.roots) (hneg : -(prodSimpleRefl d l α) ∈ d.roots) :
    ∃ l' : List F.P, (∀ β ∈ l', β ∈ simpleRoots d.roots) ∧ l'.length < l.length ∧
      prodSimpleRefl d l' = prodSimpleRefl d l * d.rootReflection α := by
  induction l with
  | nil =>
    exfalso
    change -α ∈ d.roots at hneg
    exact h.signed.asymmetric (mem_simpleRoots.mp hα).1 hneg
  | cons β m ih =>
    have hβ : β ∈ simpleRoots d.roots := hl β List.mem_cons_self
    have hm : ∀ γ ∈ m, γ ∈ simpleRoots d.roots := fun γ hγ => hl γ (List.mem_cons_of_mem β hγ)
    have hβr : β ∈ d.roots := (mem_simpleRoots.mp hβ).1
    have hαr : α ∈ d.roots := (mem_simpleRoots.mp hα).1
    have hms : prodSimpleRefl d m α ∈ d.signedRoots :=
      reflections_signedRoots h (prodSimpleRefl_mem m hm) ((d.mem_signedRoots α).mpr (Or.inl hαr))
    rcases (d.mem_signedRoots _).mp hms with hpos | hneg_m
    · -- `prodSimpleRefl d m α ∈ d.roots` and `s_β` sends it to a negative root, so it equals `β`!
      have heq_β : prodSimpleRefl d m α = β := by
        by_contra hne
        have hstay : d.rootReflection β (prodSimpleRefl d m α) ∈ d.roots :=
          h.simple_reflects hd hβ hpos (Ne.symm hne)
        have hneg' : -(d.rootReflection β (prodSimpleRefl d m α)) ∈ d.roots := by
          simpa [prodSimpleRefl] using hneg
        exact h.signed.asymmetric hstay hneg'
      refine ⟨m, hm, Nat.lt_succ_self m.length, ?_⟩
      obtain ⟨mi, _, hmul1, _⟩ := reflections_inv (prodSimpleRefl_mem m hm)
      have hconj : prodSimpleRefl d m * d.rootReflection α * mi = d.rootReflection β := by
        rw [← heq_β]
        exact reflection_conj (prodSimpleRefl_mem m hm) hmul1 hαr (heq_β.symm ▸ hβr)
      have hshift : prodSimpleRefl d m * d.rootReflection α =
          d.rootReflection β * prodSimpleRefl d m := by
        calc prodSimpleRefl d m * d.rootReflection α
            = (prodSimpleRefl d m * d.rootReflection α * mi) * prodSimpleRefl d m := by
                have h2 : mi * prodSimpleRefl d m = 1 := by
                  obtain ⟨m', _, _, hm2⟩ := reflections_inv (prodSimpleRefl_mem m hm)
                  have hmi_eq : mi = m' := by
                    calc mi = (m' * prodSimpleRefl d m) * mi := by rw [hm2, one_mul]
                      _ = m' * (prodSimpleRefl d m * mi) := by simp [mul_assoc]
                      _ = m' := by rw [hmul1, mul_one]
                  rw [hmi_eq]; exact hm2
                rw [mul_assoc, mul_assoc, h2, mul_one]
          _ = d.rootReflection β * prodSimpleRefl d m := by rw [hconj]
      change prodSimpleRefl d m = (d.rootReflection β * prodSimpleRefl d m) * d.rootReflection α
      rw [mul_assoc, hshift, ← mul_assoc, d.reflection_involution β hβr, one_mul]
    · obtain ⟨m', hm', hlen, heq⟩ := ih hm hneg_m
      refine ⟨β :: m', fun γ hγ => ?_, Nat.succ_lt_succ hlen, ?_⟩
      · rcases List.mem_cons.mp hγ with rfl | hmem
        · exact hβ
        · exact hm' γ hmem
      · change d.rootReflection β * prodSimpleRefl d m' =
          (d.rootReflection β * prodSimpleRefl d m) * d.rootReflection α
        rw [heq, mul_assoc]

private theorem eq_one_of_preserves_roots (h : d.RootSupport) (hd : d.NoDouble)
    {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) (hpres : ∀ α ∈ d.roots, w α ∈ d.roots) :
    w = 1 := by
  have hex_len : ∃ n : ℕ, ∃ l : List F.P, l.length = n ∧
      (∀ α ∈ l, α ∈ simpleRoots d.roots) ∧ prodSimpleRefl d l = w := by
    obtain ⟨l, hl, heq⟩ := exists_simple_word h hd hw
    exact ⟨l.length, l, rfl, hl, heq⟩
  classical
  let n := Nat.find hex_len
  obtain ⟨l, hlen, hl, hprod⟩ := Nat.find_spec hex_len
  cases hrev : l.reverse with
  | nil =>
    have hl_nil : l = [] := List.reverse_eq_nil_iff.mp hrev
    rw [← hprod, hl_nil]; rfl
  | cons α m_rev =>
    exfalso
    let m := m_rev.reverse
    have hl_eq : l = m ++ [α] := by
      have h1 := congrArg List.reverse hrev
      simpa [m] using h1
    have hα : α ∈ simpleRoots d.roots := hl α (by rw [hl_eq]; simp)
    have hm : ∀ β ∈ m, β ∈ simpleRoots d.roots := fun β hβ => hl β (by rw [hl_eq]; simp [hβ])
    have hw_eq : w = prodSimpleRefl d m * d.rootReflection α := by
      rw [← hprod, hl_eq]
      simp [prodSimpleRefl]
    have hαr : α ∈ d.roots := (mem_simpleRoots.mp hα).1
    have hneg : -(prodSimpleRefl d m α) ∈ d.roots := by
      have hwα := hpres α hαr
      rw [hw_eq] at hwα
      change prodSimpleRefl d m (d.rootReflection α α) ∈ d.roots at hwα
      rw [d.reflection_neg α hαr, map_neg] at hwα
      exact hwα
    obtain ⟨m', hm', hlt, heq'⟩ := word_delete_of_neg_root h hd m hm hα hneg
    have hlt_n : m'.length < n := by
      dsimp only [n]
      rw [← hlen, hl_eq, List.length_append, List.length_singleton]
      omega
    exact Nat.find_min hex_len hlt_n ⟨m', rfl, hm', heq'.trans hw_eq.symm⟩

private theorem dominant_unique_in_orbit (h : d.RootSupport) (hd : d.NoDouble)
    {x y : F.P} (hx : d.Dominant x) (hy : d.Dominant y)
    {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) (hwy : w x = y) :
    y = x := by
  classical
  have aux : ∀ (n : ℕ) (w : Module.End ℤ F.P), w ∈ d.reflections → w x = y →
      (d.roots.filter (fun β => -(w β) ∈ d.roots)).card ≤ n → y = x := by
    intro n
    induction n with
    | zero =>
      intro w hw hwy hcard
      have hemp : d.roots.filter (fun β => -(w β) ∈ d.roots) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hpres : ∀ β ∈ d.roots, w β ∈ d.roots := fun β hβ => by
        have hs := reflections_signedRoots h hw ((d.mem_signedRoots β).mpr (Or.inl hβ))
        refine ((d.mem_signedRoots _).mp hs).resolve_right fun hneg => ?_
        have hmem : β ∈ d.roots.filter (fun γ => -(w γ) ∈ d.roots) :=
          Finset.mem_filter.mpr ⟨hβ, hneg⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty β hmem
      have hw1 := eq_one_of_preserves_roots h hd hw hpres
      rw [← hwy, hw1]; rfl
    | succ n ih =>
      intro w hw hwy hcard
      by_cases h0 : (d.roots.filter (fun β => -(w β) ∈ d.roots)).card = 0
      · exact ih w hw hwy (by omega)
      · have hne : (d.roots.filter (fun β => -(w β) ∈ d.roots)).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hex_simp : ∃ α ∈ simpleRoots d.roots, -(w α) ∈ d.roots := by
          by_contra hall
          push Not at hall
          have hpos_all : ∀ γ ∈ d.roots, 0 < d.height (w γ) := by
            intro γ hγ
            have hcl : γ ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
              rw [← h.positive.simple_closure (Finset.Subset.refl _)]
              exact AddSubmonoid.subset_closure hγ
            have hnonneg : ∀ z ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P),
                0 ≤ d.height (w z) := by
              intro z hz
              induction hz using AddSubmonoid.closure_induction with
              | mem α hα =>
                have hs := reflections_signedRoots h hw
                  ((d.mem_signedRoots α).mpr (Or.inl (mem_simpleRoots.mp hα).1))
                have hwα : w α ∈ d.roots := ((d.mem_signedRoots _).mp hs).resolve_right (hall α hα)
                exact (h.positive _ hwα).le
              | zero => rw [map_zero, d.height_zero]
              | add a b _ _ ha hb => rw [map_add, d.height_add]; omega
            have hne0 : d.height (w γ) ≠ 0 := by
              have hs := reflections_signedRoots h hw ((d.mem_signedRoots γ).mpr (Or.inl hγ))
              rcases (d.mem_signedRoots _).mp hs with hp | hn
              · exact (h.positive _ hp).ne'
              · have := h.positive _ hn; rw [Data.height, neg_pair] at this; change -d.height (w γ) > 0 at this; omega
            have hnn := hnonneg γ hcl
            omega
          obtain ⟨β, hβ⟩ := hne
          obtain ⟨hβr, hβneg⟩ := Finset.mem_filter.mp hβ
          have h1 := hpos_all β hβr
          have h2 := h.positive _ hβneg
          rw [Data.height, neg_pair] at h2
          change 0 < -d.height (w β) at h2
          omega
        obtain ⟨α, hα_simp, hα_neg⟩ := hex_simp
        have hαr : α ∈ d.roots := (mem_simpleRoots.mp hα_simp).1
        -- Show `s_α x = x` since `x` and `y = w x` are both dominant while `-w α ∈ d.roots`.
        have hmxα_ge : 0 ≤ d.metric x α := by
          rw [d.metric_symm]; exact (metric_nonneg_iff hαr x).mpr (hx α hαr)
        have hmxα_le : d.metric x α ≤ 0 := by
          have hmy_ge : 0 ≤ d.metric y (-w α) := by
            rw [d.metric_symm]; exact (metric_nonneg_iff hα_neg y).mpr (hy (-w α) hα_neg)
          rw [metric_neg_right, ← hwy, reflections_metric_invariant hw] at hmy_ge
          omega
        have hmxα0 : d.metric x α = 0 := by omega
        have hpair0 : Lattice.pair x (d.coroot α) = 0 := by
          have hm := d.metric_pair hαr x
          rw [hmxα0, mul_zero] at hm
          exact (mul_eq_zero.mp hm).resolve_right (d.metric_pos ((d.positive α).mp hαr).1).ne'
        have hsx : d.rootReflection α x = x := by
          rw [d.reflection_apply α x, hpair0, zero_smul, sub_zero]
        let w' := w * d.rootReflection α
        have hw' : w' ∈ d.reflections := d.reflections.mul_mem hw (d.reflection_mem α hαr)
        have hw'y : w' x = y := by change w (d.rootReflection α x) = y; rw [hsx, hwy]
        -- `N(w * s_α) = N(w) - 1 ≤ n`.
        have hcard_lt : (d.roots.filter (fun β => -(w' β) ∈ d.roots)).card <
            (d.roots.filter (fun β => -(w β) ∈ d.roots)).card := by
          set A := d.roots.filter (fun β => -(w' β) ∈ d.roots)
          set B := d.roots.filter (fun β => -(w β) ∈ d.roots)
          have hα_in_B : α ∈ B := Finset.mem_filter.mpr ⟨hαr, hα_neg⟩
          have hα_not_A : α ∉ A := by
            intro hmem
            have hn := (Finset.mem_filter.mp hmem).2
            change -(w (d.rootReflection α α)) ∈ d.roots at hn
            rw [d.reflection_neg α hαr, map_neg, neg_neg] at hn
            exact h.signed.asymmetric hn hα_neg
          have hbij : A.card = (B.erase α).card := by
            apply Finset.card_bij (fun β _ => d.rootReflection α β)
            · intro β hβ
              obtain ⟨hβr, hβneg⟩ := Finset.mem_filter.mp hβ
              have hne : β ≠ α := fun he => hα_not_A (he ▸ hβ)
              have hsβr : d.rootReflection α β ∈ d.roots := h.simple_reflects hd hα_simp hβr hne.symm
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hsβr, hβneg⟩⟩
              intro heq
              have hinv : d.rootReflection α (d.rootReflection α β) = β :=
                DFunLike.congr_fun (d.reflection_involution α hαr) β
              rw [heq, d.reflection_neg α hαr] at hinv
              exact h.signed.asymmetric hαr (hinv ▸ hβr)
            · intro β₁ _ β₂ _ heq
              have h1 := DFunLike.congr_fun (d.reflection_involution α hαr) β₁
              have h2 := DFunLike.congr_fun (d.reflection_involution α hαr) β₂
              change d.rootReflection α (d.rootReflection α β₁) = β₁ at h1
              change d.rootReflection α (d.rootReflection α β₂) = β₂ at h2
              rw [← h1, ← h2, heq]
            · intro γ hγ
              obtain ⟨hγα, hγB⟩ := Finset.mem_erase.mp hγ
              obtain ⟨hγr, hγneg⟩ := Finset.mem_filter.mp hγB
              refine ⟨d.rootReflection α γ, Finset.mem_filter.mpr ⟨h.simple_reflects hd hα_simp hγr hγα.symm, ?_⟩, ?_⟩
              · change -(w (d.rootReflection α (d.rootReflection α γ))) ∈ d.roots
                have hinv : d.rootReflection α (d.rootReflection α γ) = γ :=
                  DFunLike.congr_fun (d.reflection_involution α hαr) γ
                rwa [hinv]
              · exact DFunLike.congr_fun (d.reflection_involution α hαr) γ
          rw [hbij]
          exact Finset.card_erase_lt_of_mem hα_in_B
        exact ih w' hw' hw'y (by omega)
  exact aux _ w hw hwy le_rfl

omit [Infinite K] in
private theorem w0_mem_reflections (hex : d.Expansion) (hw : d.InvolutiveLongest) :
    d.w₀.toLinearMap ∈ d.reflections := by
  have horth : d.OrthogonalSet d.cascade :=
    ⟨d.recursion.subset, fun _ ha _ hb hne => hex.orthogonal hw ha hb hne⟩
  have hmem := orthogonalSet_mem_reflections horth
  have heq : d.actionSet d.cascade = d.w₀.toLinearMap := by
    rw [← d.expansion_iff.mp hex]
    exact LinearMap.ext fun x => (d.cascadeAction_apply x).symm
  rwa [heq] at hmem

/-- **Root-system chamber perturbation & self-duality (`a204c0d0` L1496–1500, 100% UNCONDITIONAL):**
Given a standard Levi subset `J ⊆ simpleRoots d.roots` and a weight `lam : F.P` that is dominant
and self-dual for `Φ_J` (`∀ α ∈ J, 0 ≤ ⟨lam, α^∨⟩` and `w_J lam = -lam`), there exists a Weyl
element `u ∈ W(Φ)` sending `d.roots` to the perturbed positive system `P_new = perturbedPositive d lam`
such that:
1. `P_new` is a positive system (partitions `d.signedRoots` and is closed under root addition),
2. `subsystem d J ⊆ P_new` (`P_new` extends `Φ_J⁺`),
3. `lam` is dominant for `P_new`,
4. the longest element `w_new = u ∘ w₀ ∘ u⁻¹` of `P_new` reverses `P_new` and satisfies
   `w_new lam = -lam` (and equivalently `u⁻¹ lam ∈ d.Λ`). -/
theorem levi_chamber_extension_selfDual (h : d.RootSupport) (hd : d.NoDouble)
    (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    {lam : F.P} (hdom_J : ∀ α ∈ J, 0 ≤ Lattice.pair lam (d.coroot α))
    (hself_J : w_J h hJ lam = -lam) :
    let P_new := perturbedPositive d lam
    (∀ α ∈ d.signedRoots, α ∈ P_new ↔ -α ∉ P_new) ∧
    (∀ α ∈ P_new, ∀ β ∈ P_new, α + β ∈ d.signedRoots → α + β ∈ P_new) ∧
    (subsystem d J ⊆ P_new) ∧
    (∀ α ∈ P_new, 0 ≤ Lattice.pair lam (Extension.RootWeights.signedCoroot d α)) ∧
    ∃ u : F.P ≃ₗ[ℤ] F.P,
      u.toLinearMap ∈ d.reflections ∧
      u.symm.toLinearMap ∈ d.reflections ∧
      (∀ α : F.P, α ∈ d.roots ↔ u α ∈ P_new) ∧
      (let w_new := u.symm.trans (d.w₀.trans u)
       (∀ α ∈ P_new, -w_new α ∈ P_new) ∧
       w_new lam = -lam ∧
       u.symm lam ∈ d.Λ) := by
  classical
  intro P_new
  -- Linear functional separating `P_new` from `-P_new`: `φ(x) = M * d.metric lam x + d.height x`.
  let M : ℕ := 1 + d.signedRoots.sup (fun α => (d.height α).natAbs)
  let φ : F.P → ℤ := fun x => (M : ℤ) * d.metric lam x + d.height x
  have hφ_add : ∀ x y, φ (x + y) = φ x + φ y := fun x y => by
    dsimp only [φ]; rw [metric_add_right, d.height_add]; ring
  have hφ_neg : ∀ x, φ (-x) = -φ x := fun x => by
    dsimp only [φ]
    have hht : d.height (-x) = -d.height x := by rw [Data.height, neg_pair]; rfl
    rw [metric_neg_right, hht]; ring
  have hφ_pos_iff : ∀ α ∈ d.signedRoots, 0 < φ α ↔ α ∈ P_new := by
    intro α hα
    have hht_lt : |d.height α| < (M : ℤ) := by
      have hle : (d.height α).natAbs ≤ d.signedRoots.sup (fun γ => (d.height γ).natAbs) :=
        Finset.le_sup (f := fun γ => (d.height γ).natAbs) hα
      dsimp only [M]
      rw [Int.abs_eq_natAbs]
      omega
    have hht_pos_iff : 0 < d.height α ↔ α ∈ d.roots := by
      constructor
      · intro hp
        refine ((d.mem_signedRoots α).mp hα).resolve_right fun hneg => ?_
        have hn := h.positive (-α) hneg
        rw [Data.height, neg_pair] at hn
        change 0 < -d.height α at hn
        omega
      · exact h.positive α
    dsimp only [P_new, perturbedPositive]
    rw [Finset.mem_filter]
    constructor
    · intro hφp
      refine ⟨hα, ?_⟩
      by_cases hm : 0 < d.metric lam α
      · exact Or.inl hm
      · by_cases hm0 : d.metric lam α = 0
        · refine Or.inr ⟨hm0, hht_pos_iff.mp ?_⟩
          dsimp only [φ] at hφp
          rw [hm0, mul_zero, zero_add] at hφp
          exact hφp
        · exfalso
          have hmle : d.metric lam α ≤ -1 := by omega
          dsimp only [φ] at hφp
          have h1 : (M : ℤ) * d.metric lam α ≤ -(M : ℤ) := by nlinarith
          have h2 := abs_lt.mp hht_lt
          omega
    · rintro ⟨_, hm | ⟨hm0, hαr⟩⟩
      · dsimp only [φ]
        have hmge : 1 ≤ d.metric lam α := by omega
        have h1 : (M : ℤ) ≤ (M : ℤ) * d.metric lam α := by nlinarith
        have h2 := abs_lt.mp hht_lt
        omega
      · dsimp only [φ]
        rw [hm0, mul_zero, zero_add]
        exact h.positive α hαr
  have hφ_ne : ∀ α ∈ d.signedRoots, φ α ≠ 0 := fun α hα h0 => by
    have hnot : α ∉ P_new := fun hp => (lt_irrefl 0) (h0 ▸ (hφ_pos_iff α hα).mpr hp)
    have hneg_mem : -α ∈ d.signedRoots := by
      rw [d.mem_signedRoots, neg_neg]
      exact ((d.mem_signedRoots α).mp hα).symm
    have hneg_not : -α ∉ P_new := fun hp => by
      have hp' := (hφ_pos_iff (-α) hneg_mem).mpr hp
      rw [hφ_neg, h0, neg_zero] at hp'
      exact lt_irrefl 0 hp'
    rcases (d.mem_signedRoots α).mp hα with hpos | hneg
    · by_cases hm : 0 < d.metric lam α
      · exact hnot (Finset.mem_filter.mpr ⟨hα, Or.inl hm⟩)
      · by_cases hm0 : d.metric lam α = 0
        · exact hnot (Finset.mem_filter.mpr ⟨hα, Or.inr ⟨hm0, hpos⟩⟩)
        · exact hneg_not (Finset.mem_filter.mpr ⟨hneg_mem, Or.inl (by rw [metric_neg_right]; omega)⟩)
    · by_cases hm : 0 < d.metric lam α
      · exact hnot (Finset.mem_filter.mpr ⟨hα, Or.inl hm⟩)
      · by_cases hm0 : d.metric lam α = 0
        · exact hneg_not (Finset.mem_filter.mpr ⟨hneg_mem, Or.inr ⟨by rw [metric_neg_right, hm0, neg_zero], hneg⟩⟩)
        · exact hneg_not (Finset.mem_filter.mpr ⟨hneg_mem, Or.inl (by rw [metric_neg_right]; omega)⟩)
  -- Property 1: Partition of `d.signedRoots`.
  have hpart : ∀ α ∈ d.signedRoots, α ∈ P_new ↔ -α ∉ P_new := by
    intro α hα
    have hneg_mem : -α ∈ d.signedRoots := by
      rw [d.mem_signedRoots, neg_neg]
      exact ((d.mem_signedRoots α).mp hα).symm
    rw [← hφ_pos_iff α hα, ← hφ_pos_iff (-α) hneg_mem, hφ_neg]
    have hne := hφ_ne α hα
    omega
  -- Property 2: Closed under root addition.
  have hadd : ∀ α ∈ P_new, ∀ β ∈ P_new, α + β ∈ d.signedRoots → α + β ∈ P_new := by
    intro α hα β hβ hab
    have hαs : α ∈ d.signedRoots := (Finset.mem_filter.mp hα).1
    have hβs : β ∈ d.signedRoots := (Finset.mem_filter.mp hβ).1
    rw [← hφ_pos_iff _ hab, hφ_add]
    exact add_pos ((hφ_pos_iff α hαs).mpr hα) ((hφ_pos_iff β hβs).mpr hβ)
  -- Property 3: Extends `subsystem d J`.
  have hsub_J : subsystem d J ⊆ P_new := by
    intro α hα
    obtain ⟨hαr, hαcl⟩ := mem_subsystem.mp hα
    have hαs : α ∈ d.signedRoots := (d.mem_signedRoots α).mpr (Or.inl hαr)
    have hmet_nn : 0 ≤ d.metric lam α := by
      clear hα hαr hαs
      induction hαcl using AddSubmonoid.closure_induction with
      | mem β hβ =>
        have hβr : β ∈ d.roots := (mem_simpleRoots.mp (hJ hβ)).1
        rw [d.metric_symm]
        exact (metric_nonneg_iff hβr lam).mpr (hdom_J β hβ)
      | zero => simp [Data.metric]
      | add x y _ _ hx hy => rw [metric_add_right]; omega
    refine Finset.mem_filter.mpr ⟨hαs, ?_⟩
    rcases lt_or_eq_of_le hmet_nn with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, hαr⟩
  -- Property 4: `lam` is dominant for `P_new`.
  have hdom_new : ∀ α ∈ P_new, 0 ≤ Lattice.pair lam (Extension.RootWeights.signedCoroot d α) := by
    intro α hα
    obtain ⟨hαs, hm⟩ := Finset.mem_filter.mp hα
    have hmet_nn : 0 ≤ d.metric lam α := by rcases hm with h1 | ⟨h1, _⟩ <;> omega
    have hpair := signedCoroot_metric_pair d hαs lam
    have hpos := signedCoroot_metric_pos d hαs
    nlinarith
  -- Property 5: Existence of `u ∈ d.reflections` sending `d.roots` to `P_new`.
  have hex_u : ∃ u ∈ d.reflections, ∀ α ∈ d.roots, u α ∈ P_new := by
    have haux : ∀ (n : ℕ) (u : Module.End ℤ F.P), u ∈ d.reflections →
        (d.roots.filter (fun α => φ (u α) < 0)).card ≤ n →
        ∃ u' ∈ d.reflections, ∀ α ∈ d.roots, u' α ∈ P_new := by
      intro n
      induction n with
      | zero =>
        intro u hu hcard
        have hemp : d.roots.filter (fun α => φ (u α) < 0) = ∅ :=
          Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
        refine ⟨u, hu, fun α hα => ?_⟩
        have hus : u α ∈ d.signedRoots :=
          reflections_signedRoots h hu ((d.mem_signedRoots α).mpr (Or.inl hα))
        rw [← hφ_pos_iff _ hus]
        have hnotlt : ¬ φ (u α) < 0 := fun hlt => by
          have hmem : α ∈ d.roots.filter (fun γ => φ (u γ) < 0) := Finset.mem_filter.mpr ⟨hα, hlt⟩
          rw [hemp] at hmem; exact Finset.notMem_empty α hmem
        have hne := hφ_ne _ hus
        omega
      | succ n ih =>
        intro u hu hcard
        by_cases h0 : (d.roots.filter (fun α => φ (u α) < 0)).card = 0
        · exact ih u hu (by omega)
        · have hne : (d.roots.filter (fun α => φ (u α) < 0)).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          have hex_simp : ∃ α ∈ simpleRoots d.roots, φ (u α) < 0 := by
            by_contra hall
            push Not at hall
            have hnn_all : ∀ γ ∈ d.roots, 0 ≤ φ (u γ) := by
              intro γ hγ
              have hcl : γ ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
                rw [← h.positive.simple_closure (Finset.Subset.refl _)]
                exact AddSubmonoid.subset_closure hγ
              clear hγ
              induction hcl using AddSubmonoid.closure_induction with
              | mem α hα => exact hall α hα
              | zero => dsimp only [φ]; rw [map_zero, d.height_zero]; simp [Data.metric]
              | add a b _ _ ha hb => rw [map_add, hφ_add]; omega
            obtain ⟨β, hβ⟩ := hne
            obtain ⟨hβr, hβlt⟩ := Finset.mem_filter.mp hβ
            exact (not_lt.mpr (hnn_all β hβr)) hβlt
          obtain ⟨α, hα_simp, hα_lt⟩ := hex_simp
          have hαr : α ∈ d.roots := (mem_simpleRoots.mp hα_simp).1
          let u' := u * d.rootReflection α
          have hu' : u' ∈ d.reflections := d.reflections.mul_mem hu (d.reflection_mem α hαr)
          have hcard_lt : (d.roots.filter (fun β => φ (u' β) < 0)).card <
              (d.roots.filter (fun β => φ (u β) < 0)).card := by
            set A := d.roots.filter (fun β => φ (u' β) < 0)
            set B := d.roots.filter (fun β => φ (u β) < 0)
            have hα_in_B : α ∈ B := Finset.mem_filter.mpr ⟨hαr, hα_lt⟩
            have hα_not_A : α ∉ A := by
              intro hmem
              have hlt := (Finset.mem_filter.mp hmem).2
              change φ (u (d.rootReflection α α)) < 0 at hlt
              rw [d.reflection_neg α hαr, map_neg, hφ_neg] at hlt
              omega
            have hbij : A.card = (B.erase α).card := by
              apply Finset.card_bij (fun β _ => d.rootReflection α β)
              · intro β hβ
                obtain ⟨hβr, hβlt⟩ := Finset.mem_filter.mp hβ
                have hne : β ≠ α := fun he => hα_not_A (he ▸ hβ)
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨h.simple_reflects hd hα_simp hβr hne.symm, hβlt⟩⟩
                intro heq
                have hinv : d.rootReflection α (d.rootReflection α β) = β :=
                  DFunLike.congr_fun (d.reflection_involution α hαr) β
                rw [heq, d.reflection_neg α hαr] at hinv
                exact h.signed.asymmetric hαr (hinv ▸ hβr)
              · intro β₁ _ β₂ _ heq
                have h1 : d.rootReflection α (d.rootReflection α β₁) = β₁ :=
                  DFunLike.congr_fun (d.reflection_involution α hαr) β₁
                have h2 : d.rootReflection α (d.rootReflection α β₂) = β₂ :=
                  DFunLike.congr_fun (d.reflection_involution α hαr) β₂
                rw [← h1, ← h2, heq]
              · intro γ hγ
                obtain ⟨hγα, hγB⟩ := Finset.mem_erase.mp hγ
                obtain ⟨hγr, hγlt⟩ := Finset.mem_filter.mp hγB
                refine ⟨d.rootReflection α γ, Finset.mem_filter.mpr ⟨h.simple_reflects hd hα_simp hγr hγα.symm, ?_⟩,
                  DFunLike.congr_fun (d.reflection_involution α hαr) γ⟩
                change φ (u (d.rootReflection α (d.rootReflection α γ))) < 0
                have hinv : d.rootReflection α (d.rootReflection α γ) = γ :=
                  DFunLike.congr_fun (d.reflection_involution α hαr) γ
                rwa [hinv]
            rw [hbij]
            exact Finset.card_erase_lt_of_mem hα_in_B
          exact ih u' hu' (by omega)
    exact haux _ 1 d.reflections.one_mem le_rfl
  obtain ⟨u_lin, hu_mem, hu_maps⟩ := hex_u
  obtain ⟨ui_lin, hui_mem, hui_lr, hui_rl⟩ := reflections_inv hu_mem
  let u : F.P ≃ₗ[ℤ] F.P := LinearEquiv.ofLinearMap u_lin ui_lin hui_lr hui_rl
  have hu_iff : ∀ α : F.P, α ∈ d.roots ↔ u α ∈ P_new := by
    intro α
    constructor
    · exact hu_maps α
    · intro huα
      have hus : u α ∈ d.signedRoots := (Finset.mem_filter.mp huα).1
      have hαs : α ∈ d.signedRoots := by
        have h1 := reflections_signedRoots h hui_mem hus
        have h2 : ui_lin (u α) = α := DFunLike.congr_fun hui_rl α
        rwa [h2] at h1
      refine ((d.mem_signedRoots α).mp hαs).resolve_right fun hneg => ?_
      have hneg_in : -(u α) ∈ P_new := by
        have := hu_maps (-α) hneg
        rwa [map_neg] at this
      exact ((hpart (u α) hus).mp huα) hneg_in
  -- Show `x := u.symm lam` is dominant and self-dual for `d.roots` (`x ∈ d.Λ`), hence `w_new lam = -lam`!
  let x : F.P := u.symm lam
  have hx_dom : d.Dominant x := by
    intro α hα
    have huα : u α ∈ P_new := hu_maps α hα
    have hmet : 0 ≤ d.metric lam (u α) := by
      rcases (Finset.mem_filter.mp huα).2 with h1 | ⟨h1, _⟩ <;> omega
    have hmet_x : 0 ≤ d.metric x α := by
      have hinv := reflections_metric_invariant hu_mem x α
      change d.metric (u x) (u α) = d.metric x α at hinv
      rw [u.apply_symm_apply] at hinv
      rwa [← hinv]
    rw [d.metric_symm] at hmet_x
    exact (metric_nonneg_iff hα x).mp hmet_x
  have hopp : d.Opposes := h.signed.opposes hex
  have hw0_mem : d.w₀.toLinearMap ∈ d.reflections := w0_mem_reflections hex hw
  have hneg_w0x_dom : d.Dominant (-d.w₀ x) := by
    intro α hα
    have hα' : -d.w₀ α ∈ d.roots := hopp α hα
    have hmet_ge : 0 ≤ d.metric x (-d.w₀ α) := by
      rw [d.metric_symm]; exact (metric_nonneg_iff hα' x).mpr (hx_dom _ hα')
    have hmet_eq : d.metric (-d.w₀ x) α = d.metric x (-d.w₀ α) := by
      rw [d.metric_neg, metric_neg_right]
      have hi := reflections_metric_invariant hw0_mem x (d.w₀ α)
      change d.metric (d.w₀ x) (d.w₀ (d.w₀ α)) = d.metric x (d.w₀ α) at hi
      rw [hw α] at hi
      rw [hi]
    rw [← hmet_eq, d.metric_symm] at hmet_ge
    exact (metric_nonneg_iff hα (-d.w₀ x)).mp hmet_ge
  let w_conj : Module.End ℤ F.P := d.w₀.toLinearMap * (ui_lin * (w_J h hJ).toLinearMap * u_lin)
  have hw_conj_mem : w_conj ∈ d.reflections :=
    d.reflections.mul_mem hw0_mem
      (d.reflections.mul_mem (d.reflections.mul_mem hui_mem (w_J_mem_reflections h hJ)) hu_mem)
  have hw_conj_x : w_conj x = -d.w₀ x := by
    change d.w₀ (u.symm (w_J h hJ (u (u.symm lam)))) = -d.w₀ x
    rw [u.apply_symm_apply, hself_J, map_neg, map_neg]
  have hneg_w0x_eq : -d.w₀ x = x :=
    dominant_unique_in_orbit h hd hx_dom hneg_w0x_dom hw_conj_mem hw_conj_x
  have hw0_x : d.w₀ x = -x := by
    have := congrArg Neg.neg hneg_w0x_eq
    simpa using this
  have hx_Λ : x ∈ d.Λ := ⟨(d.mem_Γ x).mpr hneg_w0x_eq.symm, hx_dom⟩
  refine ⟨hpart, hadd, hsub_J, hdom_new, u, hu_mem, hui_mem, hu_iff, ?_, ?_, hx_Λ⟩
  · intro α hα
    have hαr : u.symm α ∈ d.roots := (hu_iff (u.symm α)).mpr (by simpa using hα)
    have hneg_r : -d.w₀ (u.symm α) ∈ d.roots := hopp _ hαr
    have hmapped : u (-d.w₀ (u.symm α)) ∈ P_new := hu_maps _ hneg_r
    simpa [LinearEquiv.trans_apply, map_neg] using hmapped
  · change u (d.w₀ (u.symm lam)) = -lam
    rw [hw0_x, map_neg, u.apply_symm_apply]

end LeviChamberPerturbation

/-! #### Part 3B (100% Unconditional): Levi Surjectivity Equivalences, Strictness, & Field Descent -/

section LeviSurjEquivalences

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- **Equivalence of `pullExt` and `pullT` surjectivity (`thm:main`, 100% UNCONDITIONAL):**
Over ANY characteristic-two field `K`, given splittings `φL, φG` commuting with `ι : L.Hom G`,
restriction is surjective on `FirstExt` if and only if it is surjective on `T`. -/
theorem levi_surj_ext_iff_tate (ι : L.Hom G)
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G.FirstExt ≃ₐ[K] G.T}
    (hcomm : ∀ x : G.FirstExt, ι.pullT (φG x) = φL (ι.pullExt x)) :
    Function.Surjective ι.pullExt ↔ Function.Surjective ι.pullT := by
  constructor
  · intro hE t
    obtain ⟨x, hx⟩ := hE (φL.symm t)
    exact ⟨φG x, (hcomm x).trans (by rw [hx, AlgEquiv.apply_symm_apply])⟩
  · intro hT y
    obtain ⟨t, ht⟩ := hT (φL y)
    refine ⟨φG.symm t, φL.injective ?_⟩
    rw [← hcomm (φG.symm t), AlgEquiv.apply_symm_apply, ht]

/-- **Graded surjectivity of `ι.pullExt` (100% UNCONDITIONAL):**
Whenever `ι.pullExt : G.FirstExt →ₐ[K] L.FirstExt` is surjective, it is surjective in every
cohomological degree `q : ℕ`. -/
theorem levi_pullExt_graded_surj (ι : L.Hom G) (hsurj : Function.Surjective ι.pullExt)
    (q : ℕ) {y : L.FirstExt} (hy : y ∈ L.FirstExtq q) :
    ∃ x : G.FirstExt, x ∈ G.FirstExtq q ∧ ι.pullExt x = y := by
  obtain ⟨c, rfl⟩ := L.barExt.surjective y
  have hc : c ∈ L.Hq q := (L.barExt_mem_iff q c).mp hy
  obtain ⟨x0, hx0⟩ := hsurj (L.barExt c)
  obtain ⟨b, rfl⟩ := G.barExt.surjective x0
  rw [ι.pullExt_barExt] at hx0
  have hbc : ι.pullH b = c := L.barExt.injective hx0
  obtain ⟨N, hN⟩ := Bar.sum_components b
  have hcomm_comp : Bar.component K L.Aug q (ι.pullH b) =
      ι.pullH (Bar.component K G.Aug q b) := by
    by_cases hqN : q < N
    · conv_lhs => rw [← hN, map_sum, map_sum]
      rw [Finset.sum_eq_single q]
      · exact Bar.component_same (ι.pullH_mem (Bar.component_mem K G.Aug b q))
      · intro i _ hiq
        exact Bar.component_other (ι.pullH_mem (Bar.component_mem K G.Aug b i)) hiq.symm
      · intro hnot; exact (hnot (Finset.mem_range.mpr hqN)).elim
    · have hbq0 : Bar.component K G.Aug q b = 0 := by
        conv_lhs => rw [← hN, map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hiN : i < N := Finset.mem_range.mp hi
        exact Bar.component_other (Bar.component_mem K G.Aug b i) (by omega)
      rw [hbq0, map_zero]
      conv_lhs => rw [← hN, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiN : i < N := Finset.mem_range.mp hi
      exact Bar.component_other (ι.pullH_mem (Bar.component_mem K G.Aug b i)) (by omega)
  refine ⟨G.barExt (Bar.component K G.Aug q b),
    (G.barExt_mem_iff q _).mpr (Bar.component_mem K G.Aug b q), ?_⟩
  rw [ι.pullExt_barExt, ← hcomm_comp, hbc, Bar.component_same hc]

/-- **Strictness of `ι.pullT` for the order filtration `F` (`thm:main`, 100% UNCONDITIONAL):**
Over ANY characteristic-two field `K`, whenever `ι.pullExt` is surjective and commutes with
splittings `φL, φG`, every `y ∈ L.F q` lifts to some `x ∈ G.F q` with `ι.pullT x = y`. -/
theorem levi_pullT_strict_of_surj (redL : L.Reductive) (redG : G.Reductive) (ι : L.Hom G)
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G.FirstExt ≃ₐ[K] G.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G redG φG)
    (hcomm : ∀ x : G.FirstExt, ι.pullT (φG x) = φL (ι.pullExt x))
    (hsurj : Function.Surjective ι.pullExt)
    (q : ℕ) {y : L.T} (hy : y ∈ L.F q) :
    ∃ x : G.T, x ∈ G.F q ∧ ι.pullT x = y := by
  classical
  let u : L.FirstExt := φL.symm y
  have hu_tail : u ∈ extTail L q :=
    (hφL.mem_F_iff q u).mp (by rwa [AlgEquiv.apply_symm_apply])
  obtain ⟨S, hS⟩ := extInternal_decompose_nat u
  have hlift : ∀ m : ℕ, ∃ v : G.FirstExt,
      v ∈ G.FirstExtq m ∧ ι.pullExt v = L.extInternal.proj (m : ℤ) u := fun m =>
    levi_pullExt_graded_surj ι hsurj m (extInternal_proj_mem_FirstExtq m u)
  choose v hv_deg hv_eq using hlift
  let S' := S.filter (fun m : ℕ => q ≤ m)
  refine ⟨∑ m ∈ S', φG (v m), ?_, ?_⟩
  · refine Ideal.sum_mem _ fun m hm => ?_
    have hqm : q ≤ m := (Finset.mem_filter.mp hm).2
    exact Filtration.down (W := G.F) hqm (hφG.mem_F (hv_deg m))
  · rw [map_sum]
    have h1 : ∑ m ∈ S', ι.pullT (φG (v m)) = φL (∑ m ∈ S', L.extInternal.proj (m : ℤ) u) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hcomm (v m), hv_eq m]
    rw [h1]
    have hsum_eq : ∑ m ∈ S', L.extInternal.proj (m : ℤ) u = u := by
      conv_rhs => rw [← hS]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hm_not => ?_
      have hlt : m < q := by
        by_contra hge
        exact hm_not (Finset.mem_filter.mpr ⟨hm, Nat.le_of_not_lt hge⟩)
      exact hu_tail m hlt
    rw [hsum_eq, AlgEquiv.apply_symm_apply]

/-- **Arbitrary-field descent of Levi surjectivity (`cor:field` L1571, 100% UNCONDITIONAL):**
Over ANY characteristic-two field `K` and ANY field extension `L_ext / K`, surjectivity of
`pullExt` or `pullT` after scalar extension to `L_ext` descends unconditionally to `K`. -/
theorem levi_surj_descend_field (L_ext : Type) [Field L_ext] [CharP L_ext 2] [Algebra K L_ext]
    (ι : L.Hom G) :
    (Function.Surjective (ι.scalarExtension L_ext).pullExt → Function.Surjective ι.pullExt) ∧
    (Function.Surjective (ι.scalarExtension L_ext).pullT → Function.Surjective ι.pullT) := by
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L_ext) ≠ 0)
  constructor
  · intro hsurj y
    obtain ⟨xL, hxL⟩ := hsurj (L.scalarExt L_ext y)
    refine ⟨(G.scalarExt_extends L_ext).part u xL, ?_⟩
    have hnat : ∀ a : G.FirstExt,
        (ι.scalarExtension L_ext).pullExt (G.scalarExt L_ext a) = L.scalarExt L_ext (ι.pullExt a) := by
      intro a
      obtain ⟨b, rfl⟩ := G.barExt.surjective a
      rw [ι.pullExt_barExt, L.scalarExt_bar, G.scalarExt_bar,
        (ι.scalarExtension L_ext).pullExt_barExt]
      exact congrArg (L.extendField L_ext).barExt (ι.scalarBarH_natural L_ext b)
    have hp := (G.scalarExt_extends L_ext).part_natural (L.scalarExt_extends L_ext)
      ι.pullExt (ι.scalarExtension L_ext).pullExt hnat u xL
    rw [← hp, hxL]
    have h1 : L.scalarExt L_ext y = (1 : L_ext) • L.scalarExt L_ext y := (one_smul L_ext _).symm
    rw [h1, (L.scalarExt_extends L_ext).part_smul u 1 y, hu, one_smul]
  · intro hsurj y
    obtain ⟨xL, hxL⟩ := hsurj (L.scalarT L_ext y)
    refine ⟨(G.scalarT_extends L_ext).part u xL, ?_⟩
    have hnat : ∀ a : G.T,
        (ι.scalarExtension L_ext).pullT (G.scalarT L_ext a) = L.scalarT L_ext (ι.pullT a) := by
      intro a
      obtain ⟨b, rfl⟩ := Symbol.cls_surjective G.σ.toRingHom a
      rfl
    have hp := (G.scalarT_extends L_ext).part_natural (L.scalarT_extends L_ext)
      ι.pullT (ι.scalarExtension L_ext).pullT hnat u xL
    rw [← hp, hxL]
    have h1 : L.scalarT L_ext y = (1 : L_ext) • L.scalarT L_ext y := (one_smul L_ext _).symm
    rw [h1, (L.scalarT_extends L_ext).part_smul u 1 y, hu, one_smul]

end LeviSurjEquivalences

/-! #### Part 3C (Category B: Explicit Compiled Reduction Under Donkin–Mathieu `[BK, Cor 4.2.15]`) -/

section LeviDonkinMathieu

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]

/-- **Donkin–Mathieu restriction hypothesis (`[BK, Cor 4.2.15]`, `a204c0d0` L1504–1505):**
The restriction of the untwisted `G`-algebra `G.extUntwist redG.smooth` to a Levi subgroup `L`
admits a good `L`-filtration. -/
def LeviGoodRestriction {L : AffineGroup K A} {G : AffineGroup K B}
    (redG : G.Reductive) (ι : L.Hom G) {FL : L.Flag} (dL : FL.Data) : Prop :=
  Nonempty (dL.GoodFiltration ((G.extUntwist redG.smooth).alongHom ι))

/-- **Highest-vector surjectivity hypothesis (`a204c0d0` L1496–1504, justified by Part 3A):**
Every `U_L`-highest vector in `L.extUntwist redL.smooth` lifts along `Untwist.extend ι.pullExt`
to a `U_L`-highest vector in `G.extUntwist redG.smooth`. -/
def LeviHighestSurjective {L : AffineGroup K A} {G : AffineGroup K B}
    (redL : L.Reductive) (redG : G.Reductive) (ι : L.Hom G) (FL : L.Flag) : Prop :=
  ∀ v ∈ (L.extUntwist redL.smooth).upperFixed FL,
    ∃ u ∈ ((G.extUntwist redG.smooth).alongHom ι).upperFixed FL,
      Untwist.extend ι.pullExt u = v

section GoodFiltrationMachinery

variable {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  {L : AffineGroup K A} {FL : L.Flag} {dL : FL.Data}

private theorem ama_coeff_finset_sum {ι R M : Type*} [CommSemiring R] [AddCommMonoid M]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.coeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Any nonzero `U_L`-invariant function in `dL.nabla a` has weight `a` and nonzero value at `1`. -/
private theorem nabla_upper_eq_weight (Bcell : BigCell dL.weights)
    {a j : FL.P} {f : dL.nabla a} (hf_ne : f ≠ 0)
    (hu : ∀ u ∈ dL.weights.upper, inducedAct dL.weights a u f = f)
    (hwt : f ∈ dL.weights.eig (inducedAct dL.weights a) j) :
    j = a := by
  have h1 : f.val 1 ≠ 0 := fun hz => hf_ne (Bcell.oppositeCell.zero f hu hz)
  by_contra hne
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
  have hL : (inducedAct dL.weights a (FL.T.τ t) f).val 1 = (character j t : K) * f.val 1 := by
    have hact := (dL.weights.mem_eig _).mp hwt (FL.T.τ t) ⟨t, rfl⟩
    rw [hact]
    change FL.T.χ j (FL.T.τ t) * f.val 1 = (character j t : K) * f.val 1
    rw [FL.T.χ_apply]
  have hR : (inducedAct dL.weights a (FL.T.τ t) f).val 1 = (character a t : K) * f.val 1 := by
    rw [inducedAct_apply, mul_one, ← one_mul (FL.T.τ t)⁻¹, f.property.2.2 1 (FL.T.τ t) ⟨t, rfl⟩]
    exact congrArg (· * f.val 1) (FL.T.χ_apply a t)
  have hchi : (character j t : K) = (character a t : K) :=
    mul_right_cancel₀ h1 (hL.symm.trans hR)
  exact ht (Units.ext hchi)

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Every weight of `dL.nabla a` has height `≤ dL.height a`, and if it equals `dL.height a` then
the weight must equal `a`. -/
private theorem nabla_weight_bound (Bcell : BigCell dL.weights) (hcon : dL.ContractsBoth)
    {a j : FL.P} {f : dL.nabla a} (hf_ne : f ≠ 0)
    (hwt : f ∈ dL.weights.eig (inducedAct dL.weights a) j) :
    dL.height j ≤ dL.height a ∧ (dL.height j = dL.height a → j = a) := by
  obtain ⟨x, hx⟩ := f.property.1
  change L.regular x = f.val at hx
  have hx_mem : x ∈ dL.inducedSpace a := dL.mem_inducedSpace.mpr (hx.symm ▸ f.property)
  have hx_ne : x ≠ 0 := fun h0 => hf_ne (Subtype.ext (by
    change f.val = 0
    rw [← hx, h0, map_zero]))
  have hx_eig : x ∈ dL.weights.eig L.regularL j := by
    intro t ht
    apply Bcell.regular_injective
    funext g
    rw [L.regular_left, map_smul, Pi.smul_apply, hx]
    have hact := (dL.weights.mem_eig _).mp hwt t ht
    exact congrArg (fun q : dL.nabla a => q.val g) hact
  have hle : dL.height j ≤ dL.height a := inducedSpace_height Bcell hcon hx_mem hx_eig hx_ne
  refine ⟨hle, fun heq => ?_⟩
  have hx_lvl : x ∈ dL.regular_split.level (dL.height a) := inducedSpace_level Bcell hcon a hx_mem
  have hx_hi : dL.weights.Highest L.regularL j x := by
    have h1 := dL.regular_split.proj_highest Bcell.up hx_lvl heq
    rwa [dL.regular_split.proj_same hx_eig] at h1
  have hf_u : ∀ u ∈ dL.weights.upper, inducedAct dL.weights a u f = f := by
    intro u hu
    apply Subtype.ext; funext g
    rw [inducedAct_apply, ← hx, ← L.regular_left, hx_hi.2 u hu]
  exact nabla_upper_eq_weight Bcell hf_ne hf_u hwt

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Decomposition of `f ∈ dL.nabla a` into weight vectors in `dL.nabla a`, and `f.val 1` only
sees the `a`-weight component. -/
private theorem nabla_eval_one_eq_proj (a : FL.P) (f : dL.nabla a) :
    ∃ (S : Finset FL.P) (g : FL.P → dL.nabla a),
      (∀ μ ∈ S, g μ ∈ dL.weights.eig (inducedAct dL.weights a) μ) ∧
      f = ∑ μ ∈ S, g μ ∧
      (∀ μ : FL.P, ∀ h : dL.nabla a, h ∈ dL.weights.eig (inducedAct dL.weights a) μ →
        μ ≠ a → h.val 1 = 0) := by
  obtain ⟨x, hx⟩ := f.property.1
  change L.regular x = f.val at hx
  have hx_mem : x ∈ dL.inducedSpace a := dL.mem_inducedSpace.mpr (hx.symm ▸ f.property)
  let s := dL.regular_split
  let g : FL.P → dL.nabla a := fun μ =>
    ⟨L.regular (s.proj μ x),
      dL.mem_inducedSpace.mp (s.proj_mem (S := dL.inducedSpace a)
        (fun t _ => dL.inducedSpace_stable a t) hx_mem μ)⟩
  refine ⟨s.support x, g, fun μ _ => ?_, ?_, fun μ h hh hne => ?_⟩
  · intro t ht
    apply Subtype.ext; funext y
    rw [inducedAct_apply]
    change L.regular (s.proj μ x) (t⁻¹ * y) = (dL.weights.χ μ t) * L.regular (s.proj μ x) y
    rw [← L.regular_left, (dL.weights.mem_eig _).mp (s.weight_proj μ x) t ht, map_smul, Pi.smul_apply, smul_eq_mul]
  · apply Subtype.ext
    rw [Submodule.coe_sum]
    have h1 : (∑ μ ∈ s.support x, (g μ).val) = L.regular (∑ μ ∈ s.support x, s.proj μ x) := by
      rw [map_sum]
    rw [h1, s.sum_proj x, hx]
  · obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
    have hL : (inducedAct dL.weights a (FL.T.τ t) h).val 1 = (character μ t : K) * h.val 1 := by
      have hact := (dL.weights.mem_eig _).mp hh (FL.T.τ t) ⟨t, rfl⟩
      rw [hact]
      exact congrArg (· * h.val 1) (FL.T.χ_apply μ t)
    have hR : (inducedAct dL.weights a (FL.T.τ t) h).val 1 = (character a t : K) * h.val 1 := by
      rw [inducedAct_apply, mul_one, ← one_mul (FL.T.τ t)⁻¹, h.property.2.2 1 (FL.T.τ t) ⟨t, rfl⟩]
      exact congrArg (· * h.val 1) (FL.T.χ_apply a t)
    by_contra h1
    exact ht (Units.ext (mul_right_cancel₀ h1 (hL.symm.trans hR)))

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- **Classification of `Hom_L(∇(b), ∇(i))` for `ht(b) ≤ ht(i)`:**
Every `L`-equivariant linear map `φ : dL.nabla b →ₗ[K] dL.nabla i` vanishes if `b ≠ i`, and is a
scalar multiple of `id` if `b = i`! -/
private theorem hom_nabla_classify (Bcell : BigCell dL.weights) (hcon : dL.ContractsBoth)
    {b i : FL.P} (hle : dL.height b ≤ dL.height i)
    (φ : dL.nabla b →ₗ[K] dL.nabla i)
    (heq : ∀ (g : L.Point K) (f : dL.nabla b),
      φ (inducedAct dL.weights b g f) = inducedAct dL.weights i g (φ f)) :
    (b ≠ i → φ = 0) ∧
    (b = i → ∃ c : K, ∀ f : dL.nabla b, (φ f).val = fun g => c * f.val g) := by
  have heval1_eq : ∀ (f : dL.nabla b),
      ∃ f_i : dL.nabla b, f_i ∈ dL.weights.eig (inducedAct dL.weights b) i ∧
        (φ f).val 1 = (φ f_i).val 1 ∧ (b = i → f.val 1 = f_i.val 1) := by
    intro f
    obtain ⟨S, g, hg_wt, hf_sum, hzero_b⟩ := nabla_eval_one_eq_proj b f
    have hφ_wt : ∀ μ ∈ S, φ (g μ) ∈ dL.weights.eig (inducedAct dL.weights i) μ := fun μ hμ t ht => by
      rw [← heq t (g μ), (dL.weights.mem_eig _).mp (hg_wt μ hμ) t ht, map_smul]
    have hzero : ∀ μ ∈ S, μ ≠ i → (φ (g μ)).val 1 = 0 := fun μ hμ hne => by
      obtain ⟨_, _, _, _, hz⟩ := nabla_eval_one_eq_proj i (φ (g μ))
      exact hz μ (φ (g μ)) (hφ_wt μ hμ) hne
    by_cases hiS : i ∈ S
    · refine ⟨g i, hg_wt i hiS, ?_, fun hbi => ?_⟩
      · conv_lhs => rw [hf_sum, map_sum]
        change (∑ μ ∈ S, φ (g μ)).val 1 = _
        rw [Submodule.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_single i (fun μ hμ hne => hzero μ hμ hne) (fun hnot => (hnot hiS).elim)
      · subst hbi
        conv_lhs => rw [hf_sum]
        rw [Submodule.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_single b (fun μ hμ hne => hzero_b μ (g μ) (hg_wt μ hμ) hne)
          (fun hnot => (hnot hiS).elim)
    · refine ⟨0, Submodule.zero_mem _, ?_, fun hbi => ?_⟩
      · rw [map_zero]
        conv_lhs => rw [hf_sum, map_sum]
        change (∑ μ ∈ S, φ (g μ)).val 1 = 0
        rw [Submodule.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun μ hμ => hzero μ hμ (fun h => hiS (h ▸ hμ))
      · subst hbi
        conv_lhs => rw [hf_sum]
        change (∑ μ ∈ S, g μ).val 1 = 0
        rw [Submodule.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun μ hμ => hzero_b μ (g μ) (hg_wt μ hμ) (fun h => hiS (h ▸ hμ))
  constructor
  · intro hne
    apply LinearMap.ext; intro f
    apply Subtype.ext; funext g
    change (φ f).val g = 0
    have h1 : (φ f).val g = (φ (inducedAct dL.weights b g⁻¹ f)).val 1 := by
      rw [heq g⁻¹ f, inducedAct_apply, inv_inv, mul_one]
    rw [h1]
    obtain ⟨fi, hfi_wt, hfi_eq, _⟩ := heval1_eq (inducedAct dL.weights b g⁻¹ f)
    rw [hfi_eq]
    have hfi0 : fi = 0 := by
      by_contra hfi_ne
      obtain ⟨h_le, h_eq⟩ := nabla_weight_bound Bcell hcon hfi_ne hfi_wt
      exact hne (h_eq (le_antisymm h_le hle)).symm
    rw [hfi0, map_zero]; rfl
  · rintro rfl
    by_cases hbot : dL.nabla b = ⊥
    · refine ⟨0, fun f => ?_⟩
      have hf0 : f = 0 := Subtype.ext ((Submodule.mem_bot K).mp (hbot ▸ f.property))
      rw [hf0, map_zero]; funext g; simp
    · obtain ⟨ns⟩ := normal_section Bcell hcon hbot
      let c : K := (φ ns.f).val 1
      refine ⟨c, fun f => funext fun g => ?_⟩
      have h1 : (φ f).val g = (φ (inducedAct dL.weights b g⁻¹ f)).val 1 := by
        rw [heq g⁻¹ f, inducedAct_apply, inv_inv, mul_one]
      rw [h1]
      obtain ⟨fb, hfb_wt, hfb_eq, hfb_val⟩ := heval1_eq (inducedAct dL.weights b g⁻¹ f)
      have hfb_u : ∀ u ∈ dL.weights.upper, inducedAct dL.weights b u fb = fb := by
        obtain ⟨x, hx⟩ := fb.property.1
        change L.regular x = fb.val at hx
        have hx_mem : x ∈ dL.inducedSpace b := dL.mem_inducedSpace.mpr (hx.symm ▸ fb.property)
        have hx_eig : x ∈ dL.weights.eig L.regularL b := fun t ht => by
          apply Bcell.regular_injective; funext y
          rw [L.regular_left, map_smul, Pi.smul_apply, hx]
          exact congrArg (fun q : dL.nabla b => q.val y) ((dL.weights.mem_eig _).mp hfb_wt t ht)
        have hx_hi := dL.regular_split.proj_highest Bcell.up (inducedSpace_level Bcell hcon b hx_mem) rfl
        rw [dL.regular_split.proj_same hx_eig] at hx_hi
        intro u hu
        apply Subtype.ext; funext y
        rw [inducedAct_apply, ← hx, ← L.regular_left, hx_hi.2 u hu]
      have hfb_line : fb = fb.val 1 • ns.f := ns.line Bcell.oppositeCell fb hfb_u
      have hfg : fb.val 1 = f.val g := by
        have h2 := (hfb_val rfl).symm
        rwa [inducedAct_apply, inv_inv, mul_one] at h2
      rw [hfb_eq, hfb_line, map_smul]
      change fb.val 1 * (φ ns.f).val 1 = c * f.val g
      rw [hfg, mul_comm]

/-- A single good-filtration step between `S ≤ T` with quotient `dL.nabla w`. -/
private def GoodStepData (dL : FL.Data) (X : L.AlgebraAction C)
    (S T : Submodule K C) (hT : ∀ g : L.Point K, ∀ x ∈ T, X.act g x ∈ T) (w : FL.P) : Prop :=
  S ≤ T ∧ dL.Dominant w ∧
    ∃ p : T →ₗ[K] dL.nabla w, Function.Surjective p ∧
      (∀ x : T, p x = 0 ↔ x.val ∈ S) ∧
      ∀ (g : L.Point K) (x : T),
        p ⟨X.act g x.val, hT g x.val x.property⟩ = inducedAct dL.weights w g (p x)

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem goodStepData_congr {X : L.AlgebraAction C}
    {S₁ T₁ S₂ T₂ : Submodule K C}
    {hT₁ : ∀ g : L.Point K, ∀ x ∈ T₁, X.act g x ∈ T₁}
    {hT₂ : ∀ g : L.Point K, ∀ x ∈ T₂, X.act g x ∈ T₂}
    {w₁ w₂ : FL.P}
    (hS : S₁ = S₂) (hT : T₁ = T₂) (hw : w₁ = w₂)
    (h : GoodStepData dL X S₁ T₁ hT₁ w₁) : GoodStepData dL X S₂ T₂ hT₂ w₂ := by
  subst hS; subst hT; subst hw; exact h

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- **Adjacent swap lemma for good filtrations (`lem:hull`, `a204c0d0` L612–615):**
Whenever `S ≤ T ≤ U` are `L`-stable submodules of a rational `L`-algebra `X` with
`T / S ≃ ∇(b)`, `U / T ≃ ∇(a)`, and `ht(a) ≤ ht(b)`, there exists an `L`-stable submodule `T'`
with `S ≤ T' ≤ U`, `T' / S ≃ ∇(a)`, and `U / T' ≃ ∇(b)`. -/
private theorem goodStep_swap (Bcell : BigCell dL.weights) (hcon : dL.ContractsBoth)
    (X : L.AlgebraAction C)
    {S T U : Submodule K C} (hST : S ≤ T) (hTU : T ≤ U)
    (hS_stab : ∀ g : L.Point K, ∀ x ∈ S, X.act g x ∈ S)
    (hT_stab : ∀ g : L.Point K, ∀ x ∈ T, X.act g x ∈ T)
    (hU_stab : ∀ g : L.Point K, ∀ x ∈ U, X.act g x ∈ U)
    {a b : FL.P} (ha_dom : dL.Dominant a) (hb_dom : dL.Dominant b)
    (hle : dL.height a ≤ dL.height b)
    (p₁ : T →ₗ[K] dL.nabla b) (hp₁_surj : Function.Surjective p₁)
    (hp₁_ker : ∀ x : T, p₁ x = 0 ↔ x.val ∈ S)
    (hp₁_eq : ∀ (g : L.Point K) (x : T),
      p₁ ⟨X.act g x.val, hT_stab g x.val x.property⟩ = inducedAct dL.weights b g (p₁ x))
    (p₂ : U →ₗ[K] dL.nabla a) (hp₂_surj : Function.Surjective p₂)
    (hp₂_ker : ∀ x : U, p₂ x = 0 ↔ x.val ∈ T)
    (hp₂_eq : ∀ (g : L.Point K) (x : U),
      p₂ ⟨X.act g x.val, hU_stab g x.val x.property⟩ = inducedAct dL.weights a g (p₂ x)) :
    ∃ (T' : Submodule K C) (hT'_stab : ∀ g : L.Point K, ∀ x ∈ T', X.act g x ∈ T'),
      GoodStepData dL X S T' hT'_stab a ∧ GoodStepData dL X T' U hU_stab b := by
  let s := dL.split X.rep
  obtain ⟨_, downX⟩ := hcon.rational X.rep
  let Tb : Submodule K C := T ⊓ dL.weight X.rep b
  let ev_T : Tb →ₗ[K] K :=
    { toFun := fun x => (p₁ ⟨x.val, x.property.1⟩).val 1
      map_add' := fun x y => by
        change (p₁ (⟨x.val, x.property.1⟩ + ⟨y.val, y.property.1⟩)).val 1 = _
        rw [map_add]; rfl
      map_smul' := fun c x => by
        change (p₁ (c • ⟨x.val, x.property.1⟩)).val 1 = _
        rw [map_smul]; rfl }
  obtain ⟨K_comp, hK_comp⟩ := Submodule.exists_isCompl Tb
  let ℓ : C →ₗ[K] K := ev_T.comp (Submodule.projectionOnto Tb K_comp hK_comp)
  have hℓ_Tb : ∀ (x : C) (hxT : x ∈ T) (hxb : x ∈ dL.weight X.rep b),
      ℓ x = (p₁ ⟨x, hxT⟩).val 1 := fun x hxT hxb => by
    dsimp only [ℓ]
    rw [LinearMap.comp_apply]
    have hproj := Submodule.projectionOnto_apply_left hK_comp ⟨x, hxT, hxb⟩
    exact congrArg ev_T hproj
  have hℓ_Sb : ∀ (x : C) (hxS : x ∈ S) (hxb : x ∈ dL.weight X.rep b), ℓ x = 0 := fun x hxS hxb => by
    rw [hℓ_Tb x (hST hxS) hxb]
    have h0 : p₁ ⟨x, hST hxS⟩ = 0 := (hp₁_ker ⟨x, hST hxS⟩).mpr hxS
    rw [h0]; rfl
  let Φ_raw : C →ₗ[K] (L.Point K → K) := s.matrix ℓ b
  have hΦ_apply : ∀ (x : C) (g : L.Point K), Φ_raw x g = ℓ (s.proj b (X.act g⁻¹ x)) := fun x g => by
    rw [Symbol.Weights.Split.matrix_apply, X.act_rep]
  have hΦ_reg : ∀ x : C, Φ_raw x ∈ L.regular.toLinearMap.range := fun x => by
    let f := ℓ.comp (s.proj b)
    refine ⟨L.σ (Representation.coeff X.rep f x), funext fun g => ?_⟩
    change g.eval (L.σ _) = _
    rw [← Point.inv_eval]
    exact Representation.coeff_eval X.rep f (L.pointDual g⁻¹) x
  have hΦ_mem : ∀ x ∈ U, Φ_raw x ∈ dL.nabla b := by
    intro x hxU
    refine ⟨hΦ_reg x, ?_, fun g _ ht => s.matrix_torus ℓ b x g ht⟩
    intro g u hu
    rw [hΦ_apply, hΦ_apply, mul_inv_rev, inv_inv, X.act_mul, AlgHom.comp_apply]
    set y := X.act g⁻¹ x
    have hyU : y ∈ U := hU_stab g⁻¹ x hxU
    have hsub0 : ℓ (s.proj b (X.act u y - y)) = 0 := by
      conv_lhs => rw [← s.sum_proj y, map_sum, ← Finset.sum_sub_distrib, map_sum, map_sum]
      refine Finset.sum_eq_zero fun μ _ => ?_
      set yμ := s.proj μ y
      have hyμ_wt : yμ ∈ dL.weight X.rep μ := s.weight_proj μ y
      have hyμ_U : yμ ∈ U := s.proj_mem (S := U) (fun t _ => by
        intro z hz; rw [X.act_rep]; exact hU_stab t z hz) hyU μ
      by_cases hμb : dL.height μ ≤ dL.height b
      · have h0 := downX u hu μ yμ hyμ_wt b hμb
        rw [X.act_rep] at h0
        rw [h0, map_zero]
      · have hgt_b : dL.height b < dL.height μ := not_le.mp hμb
        have hgt_a : dL.height a < dL.height μ := lt_of_le_of_lt hle hgt_b
        have hp2_wt : p₂ ⟨yμ, hyμ_U⟩ ∈ dL.weights.eig (inducedAct dL.weights a) μ := by
          intro t ht
          rw [← hp₂_eq t ⟨yμ, hyμ_U⟩]
          have hact : X.act t yμ = dL.weights.χ μ t • yμ := by
            rw [← X.act_rep]; exact (dL.weights.mem_eig _).mp hyμ_wt t ht
          have hsub : (⟨X.act t yμ, hU_stab t yμ hyμ_U⟩ : U) = dL.weights.χ μ t • ⟨yμ, hyμ_U⟩ :=
            Subtype.ext hact
          rw [hsub, map_smul]
        have hyμ_T : yμ ∈ T := by
          rw [← hp₂_ker ⟨yμ, hyμ_U⟩]
          by_contra hne
          have hle_a := (nabla_weight_bound Bcell hcon hne hp2_wt).1
          omega
        have hp1_wt : p₁ ⟨yμ, hyμ_T⟩ ∈ dL.weights.eig (inducedAct dL.weights b) μ := by
          intro t ht
          rw [← hp₁_eq t ⟨yμ, hyμ_T⟩]
          have hact : X.act t yμ = dL.weights.χ μ t • yμ := by
            rw [← X.act_rep]; exact (dL.weights.mem_eig _).mp hyμ_wt t ht
          have hsub : (⟨X.act t yμ, hT_stab t yμ hyμ_T⟩ : T) = dL.weights.χ μ t • ⟨yμ, hyμ_T⟩ :=
            Subtype.ext hact
          rw [hsub, map_smul]
        have hyμ_S : yμ ∈ S := by
          rw [← hp₁_ker ⟨yμ, hyμ_T⟩]
          by_contra hne
          have hle_b := (nabla_weight_bound Bcell hcon hne hp1_wt).1
          omega
        have hdiff_S : X.act u yμ - yμ ∈ S := Submodule.sub_mem S (hS_stab u yμ hyμ_S) hyμ_S
        have hproj_S : s.proj b (X.act u yμ - yμ) ∈ S :=
          s.proj_mem (S := S) (fun t _ z hz => by rw [X.act_rep]; exact hS_stab t z hz) hdiff_S b
        exact hℓ_Sb _ hproj_S (s.weight_proj b _)
    rw [map_sub, map_sub, sub_eq_zero] at hsub0
    exact hsub0
  let q₂ : U →ₗ[K] dL.nabla b := (Φ_raw.domRestrict U).codRestrict (dL.nabla b) fun x => hΦ_mem x.val x.property
  have hq₂_eq : ∀ (g : L.Point K) (x : U),
      q₂ ⟨X.act g x.val, hU_stab g x.val x.property⟩ = inducedAct dL.weights b g (q₂ x) := by
    intro g x
    apply Subtype.ext; funext y
    change Φ_raw (X.act g x.val) y = Φ_raw x.val (g⁻¹ * y)
    rw [hΦ_apply, hΦ_apply, mul_inv_rev, inv_inv, X.act_mul, AlgHom.comp_apply]
  have hq₂_on_T : ∀ (x : T), q₂ ⟨x.val, hTU x.property⟩ = p₁ x := by
    intro x
    apply Subtype.ext; funext g
    change Φ_raw x.val g = (p₁ x).val g
    rw [hΦ_apply]
    set y := X.act g⁻¹ x.val
    have hyT : y ∈ T := hT_stab g⁻¹ x.val x.property
    have hproj_T : s.proj b y ∈ T :=
      s.proj_mem (S := T) (fun t _ z hz => by rw [X.act_rep]; exact hT_stab t z hz) hyT b
    rw [hℓ_Tb _ hproj_T (s.weight_proj b y)]
    have hpy_val : (p₁ ⟨y, hyT⟩).val 1 = (p₁ x).val g := by
      have h1 := hp₁_eq g⁻¹ x
      have h2 : (⟨y, hyT⟩ : T) = ⟨X.act g⁻¹ x.val, hT_stab g⁻¹ x.val x.property⟩ := rfl
      rw [h2, h1, inducedAct_apply, inv_inv, mul_one]
    rw [← hpy_val]
    have hsum_T : (⟨y, hyT⟩ : T) = ∑ μ ∈ s.support y,
        (⟨s.proj μ y, s.proj_mem (S := T) (fun t _ z hz => by rw [X.act_rep]; exact hT_stab t z hz) hyT μ⟩ : T) := by
      apply Subtype.ext; rw [Submodule.coe_sum]; exact (s.sum_proj y).symm
    conv_rhs => rw [hsum_T, map_sum]
    change _ = (∑ μ ∈ s.support y, p₁ _).val 1
    rw [Submodule.coe_sum, Finset.sum_apply]
    have hterm_zero : ∀ μ ∈ s.support y, μ ≠ b →
        (p₁ ⟨s.proj μ y, s.proj_mem (S := T) (fun t _ z hz => by rw [X.act_rep]; exact hT_stab t z hz) hyT μ⟩).val 1 = 0 := by
      intro μ _ hne
      have hproj_μ_T : s.proj μ y ∈ T :=
        s.proj_mem (S := T) (fun t _ z hz => by rw [X.act_rep]; exact hT_stab t z hz) hyT μ
      have hwt_μ : p₁ ⟨s.proj μ y, hproj_μ_T⟩ ∈
          dL.weights.eig (inducedAct dL.weights b) μ := by
        intro t ht
        rw [← hp₁_eq t ⟨s.proj μ y, hproj_μ_T⟩]
        have hact : X.act t (s.proj μ y) = dL.weights.χ μ t • s.proj μ y := by
          rw [← X.act_rep]; exact (dL.weights.mem_eig _).mp (s.weight_proj μ y) t ht
        have hsub : (⟨X.act t (s.proj μ y), hT_stab t (s.proj μ y) hproj_μ_T⟩ : T) =
            dL.weights.χ μ t • ⟨s.proj μ y, hproj_μ_T⟩ := Subtype.ext hact
        rw [hsub, map_smul]
      obtain ⟨_, _, _, _, hz⟩ := nabla_eval_one_eq_proj b (p₁ ⟨s.proj μ y, hproj_μ_T⟩)
      exact hz μ _ hwt_μ hne
    by_cases hbS : b ∈ s.support y
    · exact (Finset.sum_eq_single b hterm_zero (fun hnot => (hnot hbS).elim)).symm
    · rw [Finset.sum_eq_zero (fun μ hμ => hterm_zero μ hμ (fun h => hbS (h ▸ hμ)))]
      have h0 : s.proj b y = 0 := s.zero_outside hbS
      have hsub0 : (⟨s.proj b y, hproj_T⟩ : T) = 0 := Subtype.ext h0
      rw [hsub0, map_zero]; rfl
  have hq₂_surj : Function.Surjective q₂ := fun z => by
    obtain ⟨t, ht⟩ := hp₁_surj z
    exact ⟨⟨t.val, hTU t.property⟩, (hq₂_on_T t).trans ht⟩
  let T' : Submodule K C := (LinearMap.ker q₂).map U.subtype
  have hT'_mem : ∀ x : C, x ∈ T' ↔ ∃ hxU : x ∈ U, q₂ ⟨x, hxU⟩ = 0 := by
    intro x
    simp only [T', Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨y, hyU⟩, hy0, rfl⟩; exact ⟨hyU, hy0⟩
    · rintro ⟨hxU, hx0⟩; exact ⟨⟨x, hxU⟩, hx0, rfl⟩
  have hST' : S ≤ T' := fun x hxS =>
    (hT'_mem x).mpr ⟨hTU (hST hxS), (hq₂_on_T ⟨x, hST hxS⟩).trans ((hp₁_ker ⟨x, hST hxS⟩).mpr hxS)⟩
  have hT'U : T' ≤ U := fun x hx => ((hT'_mem x).mp hx).1
  have hT'_stab : ∀ g : L.Point K, ∀ x ∈ T', X.act g x ∈ T' := fun g x hx => by
    obtain ⟨hxU, hx0⟩ := (hT'_mem x).mp hx
    refine (hT'_mem _).mpr ⟨hU_stab g x hxU, ?_⟩
    rw [hq₂_eq g ⟨x, hxU⟩, hx0, map_zero]
  let q₁ : T' →ₗ[K] dL.nabla a :=
    { toFun := fun x => p₂ ⟨x.val, hT'U x.property⟩
      map_add' := fun x y => map_add p₂ ⟨x.val, hT'U x.property⟩ ⟨y.val, hT'U y.property⟩
      map_smul' := fun c x => map_smul p₂ c ⟨x.val, hT'U x.property⟩ }
  refine ⟨T', hT'_stab, ⟨hST', ha_dom, q₁, ?_, ?_, ?_⟩, ⟨hT'U, hb_dom, q₂, hq₂_surj, ?_, hq₂_eq⟩⟩
  · intro z
    obtain ⟨u, hu⟩ := hp₂_surj z
    obtain ⟨t, ht⟩ := hp₁_surj (q₂ u)
    have hdiff_U : u.val - t.val ∈ U := Submodule.sub_mem U u.property (hTU t.property)
    have hdiff_T' : u.val - t.val ∈ T' := by
      refine (hT'_mem _).mpr ⟨hdiff_U, ?_⟩
      have hsub : (⟨u.val - t.val, hdiff_U⟩ : U) = u - ⟨t.val, hTU t.property⟩ := rfl
      rw [hsub, map_sub, hq₂_on_T t, ht, sub_self]
    refine ⟨⟨u.val - t.val, hdiff_T'⟩, ?_⟩
    change p₂ ⟨u.val - t.val, hdiff_U⟩ = z
    have hsub : (⟨u.val - t.val, hdiff_U⟩ : U) = u - ⟨t.val, hTU t.property⟩ := rfl
    rw [hsub, map_sub, (hp₂_ker ⟨t.val, hTU t.property⟩).mpr t.property, sub_zero, hu]
  · intro x
    change p₂ ⟨x.val, hT'U x.property⟩ = 0 ↔ x.val ∈ S
    rw [hp₂_ker]
    constructor
    · intro hxT
      obtain ⟨hxU, hx0⟩ := (hT'_mem x.val).mp x.property
      have hp10 : p₁ ⟨x.val, hxT⟩ = 0 := (hq₂_on_T ⟨x.val, hxT⟩).symm.trans hx0
      exact (hp₁_ker ⟨x.val, hxT⟩).mp hp10
    · exact fun hxS => hST hxS
  · intro g x
    exact hp₂_eq g ⟨x.val, hT'U x.property⟩
  · intro x
    rw [hT'_mem]
    constructor
    · intro h0; exact ⟨x.property, h0⟩
    · rintro ⟨_, h0⟩; exact h0

/-- A finite good filtration of length `n` inside `X : L.AlgebraAction C`: a chain
`stage 0 = ⊥ ≤ stage 1 ≤ ⋯ ≤ stage n` of `L`-stable submodules with `stage (k+1) / stage k ≃ ∇(wt k)`. -/
private structure FiniteGoodChain (dL : FL.Data) (X : L.AlgebraAction C) (n : ℕ) where
  stage : Fin (n + 1) → Submodule K C
  wt : Fin n → FL.P
  zero : stage 0 = ⊥
  stable : ∀ k : Fin (n + 1), ∀ g : L.Point K, ∀ x ∈ stage k, X.act g x ∈ stage k
  step : ∀ k : Fin n, GoodStepData dL X (stage k.castSucc) (stage k.succ) (stable k.succ) (wt k)

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem finiteGoodChain_mono {X : L.AlgebraAction C} {r : ℕ} (ch : FiniteGoodChain dL X r)
    {a b : Fin (r + 1)} (hab : a.val ≤ b.val) : ch.stage a ≤ ch.stage b := by
  have hstep : ∀ d : ℕ, ∀ t : Fin (r + 1), (ht : t.val + d ≤ r) →
      ch.stage t ≤ ch.stage ⟨t.val + d, Nat.lt_succ_of_le ht⟩ := by
    intro d
    induction d with
    | zero => intro t _; exact le_rfl
    | succ d ih =>
      intro t ht
      have h1 := ih t (by omega)
      let kf : Fin r := ⟨t.val + d, by omega⟩
      exact h1.trans (ch.step kf).1
  have hd : a.val + (b.val - a.val) ≤ r := by have := b.isLt; omega
  have h1 := hstep (b.val - a.val) a hd
  have heq : (⟨a.val + (b.val - a.val), Nat.lt_succ_of_le hd⟩ : Fin (r + 1)) = b :=
    Fin.ext (by dsimp; omega)
  rwa [heq] at h1

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Extract a `FiniteGoodChain` for `J.stage n` from `J : dL.GoodFiltration X` by collapsing
equal adjacent stages. -/
private theorem goodFiltration_to_chain (X : L.AlgebraAction C) (J : dL.GoodFiltration X) (n : ℕ) :
    ∃ (r : ℕ) (ch : FiniteGoodChain dL X r), ch.stage (Fin.last r) = J.stage n := by
  induction n with
  | zero =>
    refine ⟨0, {
      stage := fun _ => ⊥
      wt := Fin.elim0
      zero := rfl
      stable := fun _ g x hx => by rw [(Submodule.mem_bot K).mp hx, map_zero]; exact Submodule.zero_mem _
      step := fun k => k.elim0
    }, J.zero.symm⟩
  | succ n ih =>
    obtain ⟨r, ch, htop⟩ := ih
    rcases J.factor n with heq | ⟨a, ha_dom, p, hp_surj, hp_ker, hp_eq⟩
    · exact ⟨r, ch, htop.trans heq⟩
    · let stage' : Fin (r + 2) → Submodule K C := fun k =>
        if h : k.val ≤ r then ch.stage ⟨k.val, Nat.lt_succ_of_le h⟩ else J.stage (n + 1)
      let wt' : Fin (r + 1) → FL.P := fun k =>
        if h : k.val < r then ch.wt ⟨k.val, h⟩ else a
      have hstab' : ∀ k : Fin (r + 2), ∀ g : L.Point K, ∀ x ∈ stage' k, X.act g x ∈ stage' k := by
        intro k g x hx
        dsimp only [stage'] at hx ⊢
        split_ifs at hx ⊢ with h
        · exact ch.stable ⟨k.val, Nat.lt_succ_of_le h⟩ g x hx
        · exact J.stable (n + 1) g x hx
      refine ⟨r + 1, {
        stage := stage'
        wt := wt'
        zero := by
          dsimp only [stage']
          split_ifs with h
          · exact ch.zero
          · exact (h (Nat.zero_le r)).elim
        stable := hstab'
        step := fun k => by
          by_cases hk : k.val < r
          · have hs1 : stage' k.castSucc = ch.stage ⟨k.val, by omega⟩ := by
              dsimp only [stage']
              split_ifs with h
              · rfl
              · dsimp at h; omega
            have hs2 : stage' k.succ = ch.stage ⟨k.val + 1, by omega⟩ := by
              dsimp only [stage']
              split_ifs with h
              · rfl
              · dsimp at h; omega
            have hwk : wt' k = ch.wt ⟨k.val, hk⟩ := by
              dsimp only [wt']; split_ifs; rfl
            exact goodStepData_congr hs1.symm hs2.symm hwk.symm (ch.step ⟨k.val, hk⟩)
          · have hkr : k.val = r := by have := k.isLt; omega
            have hs1 : stage' k.castSucc = J.stage n := by
              have h1 : stage' k.castSucc = ch.stage (Fin.last r) := by
                dsimp only [stage']
                split_ifs with h
                · congr 1; exact Fin.ext hkr
                · dsimp at h; omega
              exact h1.trans htop
            have hs2 : stage' k.succ = J.stage (n + 1) := by
              dsimp only [stage']
              split_ifs with h
              · dsimp at h; omega
              · rfl
            have hwk : wt' k = a := by
              dsimp only [wt']; split_ifs; rfl
            exact goodStepData_congr (hT₁ := J.stable (n + 1)) hs1.symm hs2.symm hwk.symm
              ⟨J.mono (Nat.le_succ n), ha_dom, p, hp_surj, hp_ker, hp_eq⟩
      }, by
        dsimp only [stage']
        split_ifs with h
        · dsimp at h; omega
        · rfl⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Swap adjacent factors `k` and `k + 1` in a `FiniteGoodChain` when `ht(wt (k+1)) ≤ ht(wt k)`. -/
private theorem finiteGoodChain_swap (Bcell : BigCell dL.weights) (hcon : dL.ContractsBoth)
    (X : L.AlgebraAction C) {r : ℕ} (ch : FiniteGoodChain dL X r)
    (k : ℕ) (hk : k + 1 < r)
    (hle : dL.height (ch.wt ⟨k + 1, hk⟩) ≤ dL.height (ch.wt ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    ∃ ch' : FiniteGoodChain dL X r,
      ch'.stage (Fin.last r) = ch.stage (Fin.last r) ∧
      (∀ j : Fin r, ch'.wt j =
        if j.val = k then ch.wt ⟨k + 1, hk⟩
        else if j.val = k + 1 then ch.wt ⟨k, Nat.lt_of_succ_lt hk⟩
        else ch.wt j) := by
  classical
  let k0 : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩
  let k1 : Fin r := ⟨k + 1, hk⟩
  have hcs1 : k0.succ = k1.castSucc := Fin.ext rfl
  let S := ch.stage k0.castSucc
  let T := ch.stage k0.succ
  let U := ch.stage k1.succ
  obtain ⟨hST, hb_dom, p₁, hp₁_surj, hp₁_ker, hp₁_eq⟩ := ch.step k0
  have hstep1 : GoodStepData dL X T U (ch.stable k1.succ) (ch.wt k1) :=
    goodStepData_congr (congrArg ch.stage hcs1.symm) rfl rfl (ch.step k1)
  obtain ⟨hTU, ha_dom, p₂, hp₂_surj, hp₂_ker, hp₂_eq⟩ := hstep1
  obtain ⟨T', hT'_stab, hgood1, hgood2⟩ :=
    goodStep_swap Bcell hcon X hST hTU (ch.stable k0.castSucc) (ch.stable k0.succ) (ch.stable k1.succ)
      ha_dom hb_dom hle p₁ hp₁_surj hp₁_ker hp₁_eq p₂ hp₂_surj hp₂_ker hp₂_eq
  let stage' : Fin (r + 1) → Submodule K C := fun j =>
    if j.val = k + 1 then T' else ch.stage j
  let wt' : Fin r → FL.P := fun j =>
    if j.val = k then ch.wt k1 else if j.val = k + 1 then ch.wt k0 else ch.wt j
  have hstab' : ∀ j : Fin (r + 1), ∀ g : L.Point K, ∀ x ∈ stage' j, X.act g x ∈ stage' j := by
    intro j g x hx
    dsimp only [stage'] at hx ⊢
    split_ifs at hx ⊢ with h
    · exact hT'_stab g x hx
    · exact ch.stable j g x hx
  refine ⟨{
    stage := stage'
    wt := wt'
    zero := (ite_eq_right (by change (0 : ℕ) ≠ k + 1; omega)).trans ch.zero
    stable := hstab'
    step := fun j => by
      by_cases hjk0 : j.val = k
      · have hs1 : stage' j.castSucc = S :=
          (ite_eq_right (by change j.val ≠ k + 1; omega)).trans (congrArg ch.stage (Fin.ext hjk0))
        have hs2 : stage' j.succ = T' := ite_eq_left (by change j.val + 1 = k + 1; omega)
        have hwk : wt' j = ch.wt k1 := ite_eq_left hjk0
        exact goodStepData_congr hs1.symm hs2.symm hwk.symm hgood1
      · by_cases hjk1 : j.val = k + 1
        · have hs1 : stage' j.castSucc = T' := ite_eq_left (by change j.val = k + 1; exact hjk1)
          have hs2 : stage' j.succ = U :=
            (ite_eq_right (by change j.val + 1 ≠ k + 1; omega)).trans
              (congrArg ch.stage (Fin.ext (by change j.val + 1 = k + 1 + 1; omega)))
          have hwk : wt' j = ch.wt k0 := by
            dsimp only [wt']; rw [ite_eq_right hjk0, ite_eq_left hjk1]
          exact goodStepData_congr hs1.symm hs2.symm hwk.symm hgood2
        · have hs1 : stage' j.castSucc = ch.stage j.castSucc :=
            ite_eq_right (by change j.val ≠ k + 1; exact hjk1)
          have hs2 : stage' j.succ = ch.stage j.succ :=
            ite_eq_right (by change j.val + 1 ≠ k + 1; omega)
          have hwk : wt' j = ch.wt j := by
            dsimp only [wt']; rw [ite_eq_right hjk0, ite_eq_right hjk1]
          exact goodStepData_congr hs1.symm hs2.symm hwk.symm (ch.step j)
  }, ite_eq_right (by change r ≠ k + 1; omega), fun _ => rfl⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Bubble-sort a `FiniteGoodChain` by ANY priority key `key : FL.P → ℤ` that refines `dL.height`
(`key a < key b → dL.height a ≤ dL.height b`). -/
private theorem finiteGoodChain_sort (Bcell : BigCell dL.weights) (hcon : dL.ContractsBoth)
    (X : L.AlgebraAction C) {r : ℕ} (ch : FiniteGoodChain dL X r)
    (key : FL.P → ℤ) (hkey : ∀ a b : FL.P, key a < key b → dL.height a ≤ dL.height b) :
    ∃ ch' : FiniteGoodChain dL X r,
      ch'.stage (Fin.last r) = ch.stage (Fin.last r) ∧
      ∀ (j₁ j₂ : Fin r), j₁ ≤ j₂ → key (ch'.wt j₁) ≤ key (ch'.wt j₂) := by
  classical
  let invCount : FiniteGoodChain dL X r → ℕ := fun c =>
    ((Finset.univ : Finset (Fin r × Fin r)).filter
      (fun p => p.1 < p.2 ∧ key (c.wt p.2) < key (c.wt p.1))).card
  have haux : ∀ (m : ℕ) (c : FiniteGoodChain dL X r),
      c.stage (Fin.last r) = ch.stage (Fin.last r) → invCount c ≤ m →
      ∃ ch' : FiniteGoodChain dL X r,
        ch'.stage (Fin.last r) = ch.stage (Fin.last r) ∧
        ∀ (j₁ j₂ : Fin r), j₁ ≤ j₂ → key (ch'.wt j₁) ≤ key (ch'.wt j₂) := by
    intro m
    induction m with
    | zero =>
      intro c htop hcard
      have hemp : (Finset.univ : Finset (Fin r × Fin r)).filter
          (fun p => p.1 < p.2 ∧ key (c.wt p.2) < key (c.wt p.1)) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨c, htop, fun j₁ j₂ hle => ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · by_contra hgt
        have hmem : (j₁, j₂) ∈ (Finset.univ : Finset (Fin r × Fin r)).filter
            (fun p => p.1 < p.2 ∧ key (c.wt p.2) < key (c.wt p.1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, not_le.mp hgt⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
    | succ m ih =>
      intro c htop hcard
      by_cases hsorted : ∀ (k : ℕ) (hk : k + 1 < r),
          key (c.wt ⟨k, Nat.lt_of_succ_lt hk⟩) ≤ key (c.wt ⟨k + 1, hk⟩)
      · refine ⟨c, htop, fun j₁ j₂ hle => ?_⟩
        have hstep : ∀ d : ℕ, ∀ j : Fin r, (hj : j.val + d < r) →
            key (c.wt j) ≤ key (c.wt ⟨j.val + d, hj⟩) := by
          intro d
          induction d with
          | zero => intro j hj; exact le_rfl
          | succ d ihd =>
            intro j hj
            have hj1 : j.val + d < r := by omega
            exact (ihd j hj1).trans (hsorted (j.val + d) hj)
        have hle_val : j₁.val ≤ j₂.val := hle
        have hd : j₁.val + (j₂.val - j₁.val) < r := by have := j₂.isLt; omega
        have hres := hstep (j₂.val - j₁.val) j₁ hd
        have heq : (⟨j₁.val + (j₂.val - j₁.val), hd⟩ : Fin r) = j₂ := Fin.ext (by dsimp; omega)
        rwa [heq] at hres
      · push Not at hsorted
        obtain ⟨k, hk, hgt⟩ := hsorted
        have hle_ht : dL.height (c.wt ⟨k + 1, hk⟩) ≤ dL.height (c.wt ⟨k, Nat.lt_of_succ_lt hk⟩) :=
          hkey _ _ hgt
        obtain ⟨c', htop', hwt'⟩ := finiteGoodChain_swap Bcell hcon X c k hk hle_ht
        let k0 : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩
        let k1 : Fin r := ⟨k + 1, hk⟩
        let σ : Equiv.Perm (Fin r) := Equiv.swap k0 k1
        have hwt'_σ : ∀ j : Fin r, c'.wt j = c.wt (σ j) := fun j => by
          rw [hwt' j]
          by_cases h1 : j = k0
          · subst h1
            rw [ite_eq_left rfl, Equiv.swap_apply_left]
          · by_cases h2 : j = k1
            · subst h2
              rw [ite_eq_right (by change k + 1 ≠ k; omega), ite_eq_left rfl, Equiv.swap_apply_right]
            · have hn1 : j.val ≠ k := fun h => h1 (Fin.ext h)
              have hn2 : j.val ≠ k + 1 := fun h => h2 (Fin.ext h)
              rw [ite_eq_right hn1, ite_eq_right hn2, Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hswap_lt : ∀ (a b : Fin r), a < b → (a, b) ≠ (k0, k1) → σ a < σ b := by
          intro a b hlt hne
          change a.val < b.val at hlt
          change (σ a).val < (σ b).val
          by_cases ha0 : a = k0
          · subst ha0
            have hb1 : b ≠ k1 := fun h => hne (Prod.ext rfl h)
            have hb0 : b ≠ k0 := fun h => by subst h; exact lt_irrefl _ hlt
            have hbv : b.val ≠ k + 1 := fun h => hb1 (Fin.ext h)
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
            change k + 1 < b.val
            have : k < b.val := hlt
            omega
          · by_cases ha1 : a = k1
            · subst ha1
              have hb0 : b ≠ k0 := fun h => by subst h; change k + 1 < k at hlt; omega
              have hb1 : b ≠ k1 := fun h => by subst h; exact lt_irrefl _ hlt
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
              change k < b.val
              have : k + 1 < b.val := hlt
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
              have hav0 : a.val ≠ k := fun h => ha0 (Fin.ext h)
              by_cases hb0 : b = k0
              · subst hb0; rw [Equiv.swap_apply_left]; change a.val < k + 1; have : a.val < k := hlt; omega
              · by_cases hb1 : b = k1
                · subst hb1; rw [Equiv.swap_apply_right]; change a.val < k; have : a.val < k + 1 := hlt; omega
                · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact hlt
        have hinv_lt : invCount c' < invCount c := by
          set A := (Finset.univ : Finset (Fin r × Fin r)).filter
            (fun p => p.1 < p.2 ∧ key (c'.wt p.2) < key (c'.wt p.1))
          set B := (Finset.univ : Finset (Fin r × Fin r)).filter
            (fun p => p.1 < p.2 ∧ key (c.wt p.2) < key (c.wt p.1))
          have hk01_B : (k0, k1) ∈ B :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k, hgt⟩
          have hcard_eq : A.card = (B.erase (k0, k1)).card := by
            apply Finset.card_bij (fun p _ => (σ p.1, σ p.2))
            · intro ⟨a, b⟩ hab
              obtain ⟨_, hlt, hkey_lt⟩ := Finset.mem_filter.mp hab
              rw [hwt'_σ a, hwt'_σ b] at hkey_lt
              have hne_pair : (a, b) ≠ (k0, k1) := by
                intro heq
                have ha : a = k0 := congrArg Prod.fst heq
                have hb : b = k1 := congrArg Prod.snd heq
                subst ha; subst hb
                simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hkey_lt
                change key (c.wt k1) < key (c.wt k0) at hgt
                omega
              have hσ_ne : (σ a, σ b) ≠ (k0, k1) := by
                intro heq
                have ha : a = k1 := by
                  have h1 := congrArg σ (congrArg Prod.fst heq)
                  simpa [σ] using h1
                have hb : b = k0 := by
                  have h2 := congrArg σ (congrArg Prod.snd heq)
                  simpa [σ] using h2
                subst ha; subst hb
                change k + 1 < k at hlt
                omega
              exact Finset.mem_erase.mpr ⟨hσ_ne,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswap_lt a b hlt hne_pair, hkey_lt⟩⟩
            · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
              exact Prod.ext (σ.injective (congrArg Prod.fst heq)) (σ.injective (congrArg Prod.snd heq))
            · intro ⟨u, v⟩ huv
              obtain ⟨huv_ne, huv_B⟩ := Finset.mem_erase.mp huv
              obtain ⟨_, hlt, hkey_lt⟩ := Finset.mem_filter.mp huv_B
              refine ⟨(σ u, σ v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswap_lt u v hlt huv_ne, ?_⟩,
                by simp [σ]⟩
              rw [hwt'_σ (σ u), hwt'_σ (σ v)]
              simpa [σ] using hkey_lt
          change A.card < B.card
          rw [hcard_eq]
          exact Finset.card_erase_lt_of_mem hk01_B
        exact ih c' (htop'.trans htop) (by omega)
  exact haux (invCount ch) ch rfl le_rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem leading_congr_height (X : L.AlgebraAction D) {m₁ m₂ : ℤ} (hm : m₁ = m₂)
    (y : D) (h₁ : y ∈ dL.W X.rep m₁) (h₂ : y ∈ dL.W X.rep m₂) :
    dL.leading X m₁ y h₁ = dL.leading X m₂ y h₂ := by
  subst hm; rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem leading_congr_val (X : L.AlgebraAction D) (m : ℤ) {y₁ y₂ : D}
    (h₁ : y₁ ∈ dL.W X.rep m) (h₂ : y₂ ∈ dL.W X.rep m) (he : y₁ = y₂) :
    dL.leading X m y₁ h₁ = dL.leading X m y₂ h₂ := by
  subst he; rfl

/-- **Core good-filtration surjectivity theorem (`lem:hull` + `a204c0d0` L1504–1508):**
Given an `L`-equivariant algebra hom `res : C →ₐ[K] D` between rational `L`-algebras `X_M` and
`X_N`, if:
- `X_M` admits a good `L`-filtration `J : dL.GoodFiltration X_M`,
- `X_N` admits `dL.UpperIso X_N` and `dL.HeightIso X_N`, and
- `res` is surjective on `U_L`-highest vectors `X_N.upperFixed FL`,
then `res` is surjective (and strict for the height filtration `dL.W`)! -/
theorem surj_of_goodFiltration_and_upperSurj (redL : L.Reductive)
    (X_M : L.AlgebraAction C) (X_N : L.AlgebraAction D)
    (J : dL.GoodFiltration X_M)
    (uN : dL.UpperIso X_N) (hN : dL.HeightIso X_N)
    (res : C →ₐ[K] D)
    (hres_act : ∀ (g : L.Point K) (x : C), res (X_M.act g x) = X_N.act g (res x))
    (hres_upper : ∀ v ∈ X_N.upperFixed FL, ∃ u ∈ X_M.upperFixed FL, res u = v) :
    Function.Surjective res ∧ ∀ m : ℤ, ∀ y ∈ dL.W X_N.rep m, ∃ x ∈ dL.W X_M.rep m, res x = y := by
  classical
  let := redL.domain
  obtain ⟨rank, hr⟩ := root_structure K L redL FL dL
  let ord := rank.ordinary redL hr
  have hcon : dL.ContractsBoth := ord.parameters.contracts ord.positive
  have hsec : dL.HasSections := ord.ordinary.twoSided.has_sections
  let Bcell : BigCell dL.weights := ord.representative.bigCell hcon ord.dense
  obtain ⟨upN, _⟩ := hcon.rational X_N.rep
  have hres_W : ∀ (m : ℤ) (x : C), x ∈ dL.W X_M.rep m → res x ∈ dL.W X_N.rep m := fun m x hx =>
    (dL.split X_M.rep).level_map (dL.split X_N.rep) res.toLinearMap
      (fun g y => by rw [X_M.act_rep, X_N.act_rep]; exact hres_act g y) hx
  have hWN_neg : ∀ {m : ℤ}, m < 0 → dL.W X_N.rep m = ⊥ := by
    intro m hm
    by_contra hne
    let sN := dL.split X_N.rep
    obtain ⟨j, y, hy, hy_ne, hj⟩ := sN.highest upN (sN.level_stable m) (m := m)
      (fun _ h => sN.bound h) hne
    have hle := dL.W_weight X_N.rep hy hj.1 hy_ne
    let y_up : X_N.upperFixed FL := ⟨y, fun u hu => (X_N.act_rep u y).symm.trans (hj.2 u hu)⟩
    have hcoeff_ne : uN.equiv y_up ≠ 0 := fun h0 =>
      hy_ne (congrArg Subtype.val (uN.equiv.injective (h0.trans (map_zero uN.equiv).symm)))
    obtain ⟨i, hi_ne⟩ : ∃ i : dL.Λ, (uN.equiv y_up).coeff i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcoeff_ne (AddMonoidAlgebra.ext (Finsupp.ext hall))
    have hij : i.val = j := by
      by_contra hdiff
      exact hi_ne ((uN.weight j y_up).mp hj.1 i hdiff)
    have hnn : 0 ≤ dL.height j := hij ▸ dL.height_nonneg i
    omega
  have hfill_single : ∀ (i : dL.Λ) (f : dL.nabla i.val),
      ∃ (x : C) (hx : x ∈ dL.W X_M.rep (dL.height i.val)),
        hN.equiv (dL.leading X_N (dL.height i.val) (res x) (hres_W _ x hx)) =
          dL.cartanFamily.incl i f := by
    intro i f
    set m := dL.height i.val
    obtain ⟨f1, hf1⟩ := hsec i
    let elem : dL.Cartan := dL.cartanFamily.incl i f1
    have helem_ht : elem ∈ dL.cartanPiece dL.height m := fun j hj => by
      change (AddMonoidAlgebra.single i f1.val).coeff j = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h => hj (by rw [h]))]
    obtain ⟨z0, hz0⟩ := hN.equiv.surjective elem
    obtain ⟨y0, hy0_lead⟩ := (hN.height m z0).mp (hz0.symm ▸ helem_ht)
    let v_i_val : D := (dL.split X_N.rep).proj i.val y0.val
    have hv_i_W : v_i_val ∈ dL.W X_N.rep m := dL.proj_W X_N y0.property i.val
    have hv_i_hi : dL.weights.Highest X_N.rep.onPoints i.val v_i_val :=
      (dL.split X_N.rep).proj_highest upN y0.property rfl
    have hv_i_up : v_i_val ∈ X_N.upperFixed FL := fun u hu =>
      (X_N.act_rep u _).symm.trans (hv_i_hi.2 u hu)
    have hv_i_lead_ne : (hN.equiv (dL.leading X_N m v_i_val hv_i_W)).val.coeff i 1 ≠ 0 := by
      have hproj_other : ∀ (y : D) (hy : y ∈ dL.W X_N.rep m) (j : FL.P),
          y ∈ dL.weight X_N.rep j → j ≠ i.val →
          (hN.equiv (dL.leading X_N m y hy)).val.coeff i 1 = 0 := by
        intro y hy j hj hne
        obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
        have hact := hN.action m y hy (FL.T.τ t) i 1
        have hLHS : X_N.act (FL.T.τ t) y = (character j t : K) • y := by
          rw [← X_N.act_rep]; exact (dL.eig_iff X_N.rep).mp hj t
        have hL : (hN.equiv (dL.leading X_N m (X_N.act (FL.T.τ t) y) (dL.W_act X_N hy (FL.T.τ t)))).val.coeff i 1 =
            (character j t : K) * (hN.equiv (dL.leading X_N m y hy)).val.coeff i 1 := by
          have hlead : dL.leading X_N m (X_N.act (FL.T.τ t) y) (dL.W_act X_N hy (FL.T.τ t)) =
              (character j t : K) • dL.leading X_N m y hy := by
            have hsub : (⟨X_N.act (FL.T.τ t) y, dL.W_act X_N hy (FL.T.τ t)⟩ : (dL.heightFiltration X_N).space m) =
                (character j t : K) • ⟨y, hy⟩ := Subtype.ext hLHS
            change (dL.heightFiltration X_N).term m _ = _
            rw [hsub, map_smul]; rfl
          rw [hlead, map_smul]; rfl
        have hR : (hN.equiv (dL.leading X_N m y hy)).val.coeff i ((FL.T.τ t)⁻¹ * 1) =
            (character i.val t : K) * (hN.equiv (dL.leading X_N m y hy)).val.coeff i 1 := by
          rw [mul_one, ← one_mul (FL.T.τ t)⁻¹]
          have h1 := ((hN.equiv (dL.leading X_N m y hy)).property i).2.2 1 (FL.T.τ t) ⟨t, rfl⟩
          change _ = FL.T.χ i.val (FL.T.τ t) * _ at h1
          rwa [Torus.χ_apply] at h1
        rw [hL, hR] at hact
        have hdiff : ((character j t : K) - (character i.val t : K)) *
            (hN.equiv (dL.leading X_N m y hy)).val.coeff i 1 = 0 := by
          rw [sub_mul, hact, sub_self]
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr fun h => ht (Units.ext h))
      have hy0_eval : (hN.equiv (dL.leading X_N m y0.val y0.property)).val.coeff i 1 = 1 := by
        change (hN.equiv ((dL.heightFiltration X_N).term m y0)).val.coeff i 1 = 1
        rw [hy0_lead, hz0]
        change (AddMonoidAlgebra.single i f1.val).coeff i 1 = 1
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        exact hf1
      have hy0_eq : (hN.equiv (dL.leading X_N m y0.val y0.property)).val.coeff i 1 =
          (hN.equiv (dL.leading X_N m v_i_val hv_i_W)).val.coeff i 1 := by
        let sN := dL.split X_N.rep
        have hsum : dL.leading X_N m y0.val y0.property =
            ∑ j ∈ sN.support y0.val, dL.leading X_N m (sN.proj j y0.val) (dL.proj_W X_N y0.property j) := by
          have hsub : y0 = ∑ j ∈ sN.support y0.val, ⟨sN.proj j y0.val, dL.proj_W X_N y0.property j⟩ := by
            apply Subtype.ext; rw [Submodule.coe_sum]; exact (sN.sum_proj y0.val).symm
          conv_lhs => change (dL.heightFiltration X_N).term m y0; rw [hsub, map_sum]
          rfl
        rw [hsum, map_sum]
        have hcoe : (∑ j ∈ sN.support y0.val, hN.equiv (dL.leading X_N m (sN.proj j y0.val) (dL.proj_W X_N y0.property j))).val =
            ∑ j ∈ sN.support y0.val, (hN.equiv (dL.leading X_N m (sN.proj j y0.val) (dL.proj_W X_N y0.property j))).val :=
          map_sum dL.cartanFamily.sums.val _ _
        rw [hcoe]
        have hcoeff_sum : (∑ j ∈ sN.support y0.val,
            (hN.equiv (dL.leading X_N m (sN.proj j y0.val) (dL.proj_W X_N y0.property j))).val).coeff i 1 =
            ∑ j ∈ sN.support y0.val,
              (hN.equiv (dL.leading X_N m (sN.proj j y0.val) (dL.proj_W X_N y0.property j))).val.coeff i 1 := by
          rw [ama_coeff_finset_sum, Finset.sum_apply]
        rw [hcoeff_sum]
        by_cases hi_supp : i.val ∈ sN.support y0.val
        · exact Finset.sum_eq_single i.val (fun j _ hj => hproj_other _ _ j (sN.weight_proj j y0.val) hj)
            (fun hnot => (hnot hi_supp).elim)
        · rw [Finset.sum_eq_zero (fun j hj => hproj_other _ _ j (sN.weight_proj j y0.val) (fun h => hi_supp (h ▸ hj)))]
          have h0 : v_i_val = 0 := sN.zero_outside hi_supp
          have hsub0 : (⟨v_i_val, hv_i_W⟩ : (dL.heightFiltration X_N).space m) = 0 := Subtype.ext h0
          change 0 = (hN.equiv ((dL.heightFiltration X_N).term m ⟨v_i_val, hv_i_W⟩)).val.coeff i 1
          rw [hsub0, map_zero, map_zero]; rfl
      rw [← hy0_eq, hy0_eval]
      exact one_ne_zero
    obtain ⟨u0, hu0_up, hu0_eq⟩ := hres_upper v_i_val hv_i_up
    let u_i : C := (dL.split X_M.rep).proj i.val u0
    have hu_i_up : u_i ∈ X_M.upperFixed FL := dL.upper_proj X_M ⟨u0, hu0_up⟩ i.val
    have hu_i_wt : u_i ∈ dL.weight X_M.rep i.val := (dL.split X_M.rep).weight_proj i.val u0
    have hu_i_res : res u_i = v_i_val := by
      have hnat := (dL.split X_M.rep).natural (dL.split X_N.rep) res.toLinearMap
        (fun t _ x => by rw [X_M.act_rep, X_N.act_rep]; exact hres_act t x) i.val u0
      change res u_i = (dL.split X_N.rep).proj i.val (res u0) at hnat
      rw [hnat, hu0_eq, (dL.split X_N.rep).proj_same hv_i_hi.1]
    obtain ⟨N, hN_mem⟩ := J.exhaustive u_i
    obtain ⟨r, ch0, hch0_top⟩ := goodFiltration_to_chain X_M J N
    let key_i : FL.P → ℤ := fun a =>
      if dL.height a < m then 2 * dL.height a
      else if dL.height a = m then (if a = i.val then 2 * m else 2 * m + 1)
      else 2 * dL.height a + 2
    have hkey_mono : ∀ a b : FL.P, key_i a < key_i b → dL.height a ≤ dL.height b := by
      intro a b hlt
      dsimp only [key_i] at hlt
      split_ifs at hlt <;> omega
    obtain ⟨ch, hch_top, hch_sorted⟩ := finiteGoodChain_sort Bcell hcon X_M ch0 key_i hkey_mono
    have hu_i_top : u_i ∈ ch.stage (Fin.last r) := by rw [hch_top, hch0_top]; exact hN_mem
    have hex_cut : ∃ c : Fin (r + 1),
        (∀ k : Fin r, k.val < c.val → key_i (ch.wt k) ≤ 2 * m) ∧
        (∀ k : Fin r, c.val ≤ k.val → 2 * m < key_i (ch.wt k)) := by
      let S_lo := (Finset.univ : Finset (Fin r)).filter (fun k => key_i (ch.wt k) ≤ 2 * m)
      by_cases hemp : S_lo = ∅
      · refine ⟨0, fun k hk => (Nat.not_lt_zero k.val hk).elim, fun k _ => ?_⟩
        by_contra hle
        have hmem : k ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
        rw [hemp] at hmem; exact Finset.notMem_empty k hmem
      · have hne : S_lo.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        let kmax := S_lo.max' hne
        refine ⟨kmax.succ, fun k hk => ?_, fun k hk => ?_⟩
        · have hle_k : k ≤ kmax := Nat.le_of_lt_succ hk
          exact (hch_sorted k kmax hle_k).trans (Finset.mem_filter.mp (Finset.max'_mem S_lo hne)).2
        · by_contra hle
          have hmem : k ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
          have hle_max : k ≤ kmax := Finset.le_max' S_lo k hmem
          have h1 : kmax.val + 1 ≤ k.val := hk
          have h2 : k.val ≤ kmax.val := hle_max
          omega
    obtain ⟨c_idx, hc_lo, hc_hi⟩ := hex_cut
    have hc_le_W : ch.stage c_idx ≤ dL.W X_M.rep m := by
      have haux : ∀ (k : ℕ) (hk : k ≤ c_idx.val),
          ch.stage ⟨k, Nat.lt_of_le_of_lt hk c_idx.isLt⟩ ≤ dL.W X_M.rep m := by
        intro k
        induction k with
        | zero =>
          intro _
          have hz : ch.stage ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c_idx.isLt⟩ = ⊥ := ch.zero
          rw [hz]; exact bot_le
        | succ k ih =>
          intro hk
          have hk_r : k < r := by have := c_idx.isLt; omega
          let kf : Fin r := ⟨k, hk_r⟩
          have hprev : ch.stage kf.castSucc ≤ dL.W X_M.rep m := ih (by omega)
          have hkey_k : key_i (ch.wt kf) ≤ 2 * m := hc_lo kf hk
          have hht_k : dL.height (ch.wt kf) ≤ m := by
            dsimp only [key_i] at hkey_k; split_ifs at hkey_k <;> omega
          obtain ⟨_, _, pk, _, hpk_ker, hpk_eq⟩ := ch.step kf
          apply dL.W_maximal X_M.rep (fun g x hx => by
            rw [X_M.act_rep]; exact ch.stable kf.succ g x hx)
          intro j x hx hxj hx_ne
          by_contra hgt
          have hgt' : m < dL.height j := not_le.mp hgt
          have hp_wt : pk ⟨x, hx⟩ ∈ dL.weights.eig (inducedAct dL.weights (ch.wt kf)) j := by
            intro t ht
            rw [← hpk_eq t ⟨x, hx⟩]
            have hact : X_M.act t x = dL.weights.χ j t • x := by
              rw [← X_M.act_rep]; exact (dL.weights.mem_eig _).mp hxj t ht
            have hsub : (⟨X_M.act t x, ch.stable kf.succ t x hx⟩ : ch.stage kf.succ) =
                dL.weights.χ j t • ⟨x, hx⟩ := Subtype.ext hact
            rw [hsub, map_smul]
          have hp0 : pk ⟨x, hx⟩ = 0 := by
            by_contra hne
            have hle_j := (nabla_weight_bound Bcell hcon hne hp_wt).1
            omega
          have hx_prev : x ∈ ch.stage kf.castSucc := (hpk_ker ⟨x, hx⟩).mp hp0
          have hle_m := dL.W_weight X_M.rep (hprev hx_prev) hxj hx_ne
          omega
      exact haux c_idx.val le_rfl
    have hu_i_in_c : u_i ∈ ch.stage c_idx := by
      have hdown : ∀ (d : ℕ) (hd : c_idx.val + d ≤ r),
          u_i ∈ ch.stage ⟨c_idx.val + d, Nat.lt_succ_of_le hd⟩ → u_i ∈ ch.stage c_idx := by
        intro d
        induction d with
        | zero => intro _ h; exact h
        | succ d ih =>
          intro hd hu_mem
          let kf : Fin r := ⟨c_idx.val + d, by omega⟩
          have hkey_k : 2 * m < key_i (ch.wt kf) := hc_hi kf (Nat.le_add_right _ _)
          have hwt_ne : ch.wt kf ≠ i.val := by
            intro heq
            dsimp only [key_i] at hkey_k
            rw [heq, ite_eq_right (lt_irrefl m), ite_eq_left rfl, ite_eq_left rfl] at hkey_k
            omega
          obtain ⟨_, _, pk, _, hpk_ker, hpk_eq⟩ := ch.step kf
          have hpu_u : ∀ u ∈ dL.weights.upper,
              inducedAct dL.weights (ch.wt kf) u (pk ⟨u_i, hu_mem⟩) = pk ⟨u_i, hu_mem⟩ := by
            intro u hu
            rw [← hpk_eq u ⟨u_i, hu_mem⟩]
            congr 1; exact Subtype.ext (hu_i_up u hu)
          have hpu_wt : pk ⟨u_i, hu_mem⟩ ∈
              dL.weights.eig (inducedAct dL.weights (ch.wt kf)) i.val := by
            intro t ht
            rw [← hpk_eq t ⟨u_i, hu_mem⟩]
            have hact : X_M.act t u_i = dL.weights.χ i.val t • u_i := by
              rw [← X_M.act_rep]; exact (dL.weights.mem_eig _).mp hu_i_wt t ht
            have hsub : (⟨X_M.act t u_i, ch.stable kf.succ t u_i hu_mem⟩ : ch.stage kf.succ) =
                dL.weights.χ i.val t • ⟨u_i, hu_mem⟩ := Subtype.ext hact
            rw [hsub, map_smul]
          have hpu0 : pk ⟨u_i, hu_mem⟩ = 0 := by
            by_contra hne
            exact hwt_ne (nabla_upper_eq_weight Bcell hne hpu_u hpu_wt).symm
          exact ih (by omega) ((hpk_ker ⟨u_i, hu_mem⟩).mp hpu0)
      have htop_eq : (⟨c_idx.val + (r - c_idx.val), by have := c_idx.isLt; omega⟩ : Fin (r + 1)) = Fin.last r :=
        Fin.ext (by dsimp; have := c_idx.isLt; omega)
      exact hdown (r - c_idx.val) (by have := c_idx.isLt; omega) (htop_eq.symm ▸ hu_i_top)
    let ψ : ∀ j : dL.Λ, ch.stage c_idx →ₗ[K] dL.nabla j.val := fun j =>
      { toFun := fun x =>
          dL.cartanFamily.component j
            (hN.equiv (dL.leading X_N m (res x.val) (hres_W m x.val (hc_le_W x.property))))
        map_add' := fun x y => by
          have hlead : dL.leading X_N m (res (x.val + y.val)) (hres_W m _ (Submodule.add_mem _ (hc_le_W x.property) (hc_le_W y.property))) =
              dL.leading X_N m (res x.val) (hres_W m _ (hc_le_W x.property)) +
              dL.leading X_N m (res y.val) (hres_W m _ (hc_le_W y.property)) := by
            have hsub : (⟨res (x.val + y.val),
                hres_W m _ (Submodule.add_mem _ (hc_le_W x.property) (hc_le_W y.property))⟩ :
                (dL.heightFiltration X_N).space m) =
                ⟨res x.val, hres_W m _ (hc_le_W x.property)⟩ + ⟨res y.val, hres_W m _ (hc_le_W y.property)⟩ :=
              Subtype.ext (map_add res x.val y.val)
            change (dL.heightFiltration X_N).term m _ = _
            rw [hsub, map_add]; rfl
          change dL.cartanFamily.component j (hN.equiv (dL.leading X_N m (res (x.val + y.val)) _)) = _
          rw [hlead, map_add, map_add]; rfl
        map_smul' := fun c x => by
          have hlead : dL.leading X_N m (res (c • x.val)) (hres_W m _ (Submodule.smul_mem _ c (hc_le_W x.property))) =
              c • dL.leading X_N m (res x.val) (hres_W m _ (hc_le_W x.property)) := by
            have hsub : (⟨res (c • x.val),
                hres_W m _ (Submodule.smul_mem _ c (hc_le_W x.property))⟩ :
                (dL.heightFiltration X_N).space m) =
                c • ⟨res x.val, hres_W m _ (hc_le_W x.property)⟩ :=
              Subtype.ext (map_smul res c x.val)
            change (dL.heightFiltration X_N).term m _ = _
            rw [hsub, map_smul]; rfl
          change dL.cartanFamily.component j (hN.equiv (dL.leading X_N m (res (c • x.val)) _)) = _
          rw [hlead, map_smul, map_smul]; rfl }
    have hψ_eq : ∀ (j : dL.Λ) (g : L.Point K) (x : ch.stage c_idx),
        ψ j ⟨X_M.act g x.val, ch.stable c_idx g x.val x.property⟩ =
          inducedAct dL.weights j.val g (ψ j x) := by
      intro j g x
      apply Subtype.ext; funext y
      change (hN.equiv (dL.leading X_N m (res (X_M.act g x.val)) _)).val.coeff j y =
        (hN.equiv (dL.leading X_N m (res x.val) _)).val.coeff j (g⁻¹ * y)
      rw [leading_congr_val X_N m _ (dL.W_act X_N (hres_W m x.val (hc_le_W x.property)) g) (hres_act g x.val)]
      exact hN.action m (res x.val) (hres_W m x.val (hc_le_W x.property)) g j y
    -- Helper: factoring `ψ j` through `ch.proj kf` whenever `ψ j` vanishes on `ch.stage kf.castSucc`.
    have hfactor_step : ∀ (j : dL.Λ) (kf : Fin r) (hkf : kf.val + 1 ≤ c_idx.val),
        (∀ (x : C) (hx : x ∈ ch.stage kf.castSucc),
          ψ j ⟨x, finiteGoodChain_mono ch (by dsimp; omega) hx⟩ = 0) →
        ∃ (pk : ch.stage kf.succ →ₗ[K] dL.nabla (ch.wt kf))
          (φ : dL.nabla (ch.wt kf) →ₗ[K] dL.nabla j.val),
          Function.Surjective pk ∧
          (∀ (g : L.Point K) (z : dL.nabla (ch.wt kf)),
            φ (inducedAct dL.weights (ch.wt kf) g z) = inducedAct dL.weights j.val g (φ z)) ∧
          (∀ (x : ch.stage kf.succ),
            ψ j ⟨x.val, finiteGoodChain_mono ch hkf x.property⟩ = φ (pk x)) := by
      intro j kf hkf hprev0
      obtain ⟨_, _, pk, hpk_surj, hpk_ker, hpk_eq⟩ := ch.step kf
      have hpk_surj' := hpk_surj
      choose lift hlift using hpk_surj'
      have hwf : ∀ x : ch.stage kf.succ,
          ψ j ⟨x.val, finiteGoodChain_mono ch hkf x.property⟩ =
            ψ j ⟨(lift (pk x)).val, finiteGoodChain_mono ch hkf (lift (pk x)).property⟩ := by
        intro x
        have hker : (x - lift (pk x)).val ∈ ch.stage kf.castSucc :=
          (hpk_ker _).mp (by rw [map_sub, hlift, sub_self])
        have h0 := hprev0 _ hker
        have hsub : (⟨(x - lift (pk x)).val, finiteGoodChain_mono ch (by dsimp; omega) hker⟩ : ch.stage c_idx) =
            ⟨x.val, finiteGoodChain_mono ch hkf x.property⟩ -
            ⟨(lift (pk x)).val, finiteGoodChain_mono ch hkf (lift (pk x)).property⟩ := rfl
        rw [hsub, map_sub, sub_eq_zero] at h0
        exact h0
      let φ : dL.nabla (ch.wt kf) →ₗ[K] dL.nabla j.val :=
        { toFun := fun z => ψ j ⟨(lift z).val, finiteGoodChain_mono ch hkf (lift z).property⟩
          map_add' := fun z₁ z₂ => by
            have hker : (lift (z₁ + z₂) - (lift z₁ + lift z₂)).val ∈ ch.stage kf.castSucc :=
              (hpk_ker _).mp (by rw [map_sub, map_add, hlift, hlift, hlift, sub_self])
            have h0 := hprev0 _ hker
            have hsub : (⟨(lift (z₁ + z₂) - (lift z₁ + lift z₂)).val, _⟩ : ch.stage c_idx) =
                ⟨(lift (z₁ + z₂)).val, finiteGoodChain_mono ch hkf (lift (z₁ + z₂)).property⟩ -
                (⟨(lift z₁).val, finiteGoodChain_mono ch hkf (lift z₁).property⟩ +
                 ⟨(lift z₂).val, finiteGoodChain_mono ch hkf (lift z₂).property⟩) := rfl
            rw [hsub, map_sub, map_add, sub_eq_zero] at h0; exact h0
          map_smul' := fun c z => by
            have hker : (lift (c • z) - c • lift z).val ∈ ch.stage kf.castSucc :=
              (hpk_ker _).mp (by rw [map_sub, map_smul, hlift, hlift, sub_self])
            have h0 := hprev0 _ hker
            have hsub : (⟨(lift (c • z) - c • lift z).val, _⟩ : ch.stage c_idx) =
                ⟨(lift (c • z)).val, finiteGoodChain_mono ch hkf (lift (c • z)).property⟩ -
                c • ⟨(lift z).val, finiteGoodChain_mono ch hkf (lift z).property⟩ := rfl
            rw [hsub, map_sub, map_smul, sub_eq_zero] at h0; exact h0 }
      refine ⟨pk, φ, hpk_surj, fun g z => ?_, fun x => hwf x⟩
      have hker : (lift (inducedAct dL.weights (ch.wt kf) g z) -
          ⟨X_M.act g (lift z).val, ch.stable kf.succ g _ (lift z).property⟩).val ∈ ch.stage kf.castSucc :=
        (hpk_ker _).mp (by rw [map_sub, hlift, hpk_eq g (lift z), hlift, sub_self])
      have h0 := hprev0 _ hker
      have hsub : (⟨(lift (inducedAct dL.weights (ch.wt kf) g z) -
            ⟨X_M.act g (lift z).val, ch.stable kf.succ g _ (lift z).property⟩).val, _⟩ : ch.stage c_idx) =
          ⟨(lift (inducedAct dL.weights (ch.wt kf) g z)).val, finiteGoodChain_mono ch hkf (lift _).property⟩ -
          ⟨X_M.act g (lift z).val, ch.stable c_idx g _ (finiteGoodChain_mono ch hkf (lift z).property)⟩ := rfl
      have hact_eq := hψ_eq j g ⟨(lift z).val, finiteGoodChain_mono ch hkf (lift z).property⟩
      rw [hsub, map_sub, hact_eq, sub_eq_zero] at h0
      exact h0
    -- Property C: `ψ j = 0` for EVERY `j : dL.Λ` with `j ≠ i`!
    have hψ_other : ∀ (j : dL.Λ), j ≠ i → ∀ x : ch.stage c_idx, ψ j x = 0 := by
      intro j hji
      by_cases hj_ht : dL.height j.val = m
      · have haux : ∀ (k : ℕ) (hk : k ≤ c_idx.val) (x : C)
            (hx : x ∈ ch.stage ⟨k, Nat.lt_of_le_of_lt hk c_idx.isLt⟩),
            ψ j ⟨x, finiteGoodChain_mono ch hk hx⟩ = 0 := by
          intro k
          induction k with
          | zero =>
            intro hk x hx
            have hx0 : x = 0 := (Submodule.mem_bot K).mp (ch.zero ▸ hx)
            have hsub0 : (⟨x, finiteGoodChain_mono ch hk hx⟩ : ch.stage c_idx) = 0 := Subtype.ext hx0
            rw [hsub0, map_zero]
          | succ k ih =>
            intro hk x hx
            have hk_r : k < r := by have := c_idx.isLt; omega
            let kf : Fin r := ⟨k, hk_r⟩
            have hkey_k : key_i (ch.wt kf) ≤ 2 * m := hc_lo kf hk
            have hht_le : dL.height (ch.wt kf) ≤ dL.height j.val := by
              rw [hj_ht]; dsimp only [key_i] at hkey_k; split_ifs at hkey_k <;> omega
            have hwt_ne : ch.wt kf ≠ j.val := by
              intro heq
              dsimp only [key_i] at hkey_k
              rw [heq, hj_ht, ite_eq_right (lt_irrefl m), ite_eq_left rfl,
                ite_eq_right (fun h => hji (Subtype.ext h))] at hkey_k
              omega
            obtain ⟨pk, φ, _, hφ_eq, hφ_comp⟩ := hfactor_step j kf hk (fun y hy => ih (by omega) y hy)
            have hφ0 : φ = 0 := (hom_nabla_classify Bcell hcon hht_le φ hφ_eq).1 hwt_ne
            rw [hφ_comp ⟨x, hx⟩, hφ0]; rfl
        intro x
        exact haux c_idx.val le_rfl x.val x.property
      · intro x
        apply Subtype.ext
        have hpiece : hN.equiv (dL.leading X_N m (res x.val) (hres_W m x.val (hc_le_W x.property))) ∈
            dL.cartanPiece dL.height m :=
          (hN.height m _).mpr ⟨⟨res x.val, hres_W m x.val (hc_le_W x.property)⟩, rfl⟩
        exact hpiece j hj_ht
    -- Property D: `ψ i : ch.stage c_idx →ₗ[K] dL.nabla i.val` is SURJECTIVE!
    have hψ_i_ne : ψ i ⟨u_i, hu_i_in_c⟩ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : dL.nabla i.val => q.val 1) h0
      change (hN.equiv (dL.leading X_N m (res u_i) (hres_W m u_i (hc_le_W hu_i_in_c)))).val.coeff i 1 = 0 at h1
      rw [leading_congr_val X_N m _ hv_i_W hu_i_res] at h1
      exact hv_i_lead_ne h1
    have hex_nz : ∃ k : ℕ, ∃ hk : k ≤ c_idx.val,
        ∃ x : C, ∃ hx : x ∈ ch.stage ⟨k, Nat.lt_of_le_of_lt hk c_idx.isLt⟩,
          ψ i ⟨x, finiteGoodChain_mono ch hk hx⟩ ≠ 0 :=
      ⟨c_idx.val, le_rfl, u_i, hu_i_in_c, hψ_i_ne⟩
    let k_min := Nat.find hex_nz
    obtain ⟨hk_le, x0, hx0, hψx0_ne⟩ := Nat.find_spec hex_nz
    have hk_pos : 0 < k_min := by
      by_contra h0
      have hk0 : k_min = 0 := by omega
      have hch0 : ch.stage ⟨k_min, Nat.lt_of_le_of_lt hk_le c_idx.isLt⟩ = ⊥ := by
        have : (⟨k_min, Nat.lt_of_le_of_lt hk_le c_idx.isLt⟩ : Fin (r + 1)) = 0 := Fin.ext hk0
        rw [this]; exact ch.zero
      have hx0_bot : x0 = 0 := (Submodule.mem_bot K).mp (hch0 ▸ hx0)
      have hsub0 : (⟨x0, finiteGoodChain_mono ch hk_le hx0⟩ : ch.stage c_idx) = 0 := Subtype.ext hx0_bot
      rw [hsub0, map_zero] at hψx0_ne
      exact hψx0_ne rfl
    let kf : Fin r := ⟨k_min - 1, by have := c_idx.isLt; omega⟩
    have hkf_le : kf.val + 1 ≤ c_idx.val := by dsimp [kf]; omega
    have hkf_succ : kf.succ = ⟨k_min, Nat.lt_of_le_of_lt hk_le c_idx.isLt⟩ := Fin.ext (by dsimp [kf]; omega)
    have hprev_zero : ∀ (x : C) (hx : x ∈ ch.stage kf.castSucc),
        ψ i ⟨x, finiteGoodChain_mono ch (by dsimp [kf]; omega) hx⟩ = 0 := by
      intro x hx
      by_contra hne
      exact Nat.find_min hex_nz (by dsimp [kf]; omega : kf.val < k_min) ⟨by dsimp [kf]; omega, x, hx, hne⟩
    have hkey_kf : key_i (ch.wt kf) ≤ 2 * m := hc_lo kf hkf_le
    have hht_kf : dL.height (ch.wt kf) ≤ m := by dsimp only [key_i] at hkey_kf; split_ifs at hkey_kf <;> omega
    obtain ⟨pk, φ, hpk_surj, hφ_eq, hφ_comp⟩ := hfactor_step i kf hkf_le hprev_zero
    have hφ_ne : φ ≠ 0 := by
      intro hφ0
      have hx0_kf : x0 ∈ ch.stage kf.succ := hkf_succ.symm ▸ hx0
      have h1 := hφ_comp ⟨x0, hx0_kf⟩
      rw [hφ0] at h1
      exact hψx0_ne h1
    have hwt_eq : ch.wt kf = i.val := by
      by_contra hne
      exact hφ_ne ((hom_nabla_classify Bcell hcon hht_kf φ hφ_eq).1 hne)
    obtain ⟨c_sc, hc_sc⟩ := (hom_nabla_classify Bcell hcon hht_kf φ hφ_eq).2 hwt_eq
    have hc_ne : c_sc ≠ 0 := by
      intro h0
      apply hφ_ne
      apply LinearMap.ext; intro z
      apply Subtype.ext; rw [hc_sc z, h0]; funext g; simp
    let f_cast : dL.nabla (ch.wt kf) :=
      ⟨c_sc⁻¹ • f.val, hwt_eq.symm ▸ Submodule.smul_mem (dL.nabla i.val) c_sc⁻¹ f.property⟩
    obtain ⟨w_out, hw_out⟩ := hpk_surj f_cast
    let x_out : ch.stage c_idx := ⟨w_out.val, finiteGoodChain_mono ch hkf_le w_out.property⟩
    refine ⟨x_out.val, hc_le_W x_out.property, ?_⟩
    apply dL.cartan_ext
    intro j
    by_cases hji : j = i
    · subst hji
      change (ψ j x_out).val = (dL.cartanFamily.incl j f).val.coeff j
      erw [IndexedAlgebra.incl_val]
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      have h1 : ψ j x_out = φ f_cast := (hφ_comp w_out).trans (congrArg φ hw_out)
      rw [h1, hc_sc f_cast]
      funext g
      change c_sc * (c_sc⁻¹ * f.val g) = f.val g
      rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    · change (ψ j x_out).val = (dL.cartanFamily.incl i f).val.coeff j
      rw [hψ_other j hji x_out]
      erw [IndexedAlgebra.incl_val]
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hji]; rfl
  have hstrict_nat : ∀ (n : ℕ) (y : D), y ∈ dL.W X_N.rep ((n : ℤ) - 1) →
      ∃ x ∈ dL.W X_M.rep ((n : ℤ) - 1), res x = y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hy0 : y = 0 := (Submodule.mem_bot K).mp ((hWN_neg (by omega : ((0 : ℕ) : ℤ) - 1 < 0)) ▸ hy)
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hy0]⟩
    | succ n ih =>
      intro y hy
      set m : ℤ := (n : ℤ)
      have hm_eq : (((n + 1 : ℕ) : ℤ) - 1) = m := by push_cast; ring
      rw [hm_eq] at hy ⊢
      set z := hN.equiv (dL.leading X_N m y hy)
      have hz_piece : z ∈ dL.cartanPiece dL.height m := (hN.height m _).mpr ⟨⟨y, hy⟩, rfl⟩
      have hterm : ∀ i : dL.Λ, ∃ x : C, ∃ hx : x ∈ dL.W X_M.rep m,
          hN.equiv (dL.leading X_N m (res x) (hres_W m x hx)) =
            if dL.height i.val = m then dL.cartanFamily.incl i (dL.cartanFamily.component i z) else 0 := by
        intro i
        by_cases hi : dL.height i.val = m
        · obtain ⟨x, hx, hxe⟩ := hfill_single i (dL.cartanFamily.component i z)
          refine ⟨x, hi ▸ hx, ?_⟩
          rw [ite_eq_left hi, leading_congr_height X_N hi.symm (res x) _ (hres_W _ x hx)]
          exact hxe
        · refine ⟨0, Submodule.zero_mem _, ?_⟩
          rw [ite_eq_right hi, leading_congr_val X_N m _ (Submodule.zero_mem _) (map_zero res)]
          have h0 : dL.leading X_N m 0 (Submodule.zero_mem _) = 0 :=
            map_zero ((dL.heightFiltration X_N).term m)
          rw [h0, map_zero]
      choose xi hxi_W hxi_eq using hterm
      let S := z.val.coeff.support
      let x1 : C := ∑ i ∈ S, xi i
      have hx1_W : x1 ∈ dL.W X_M.rep m := Submodule.sum_mem _ fun i _ => hxi_W i
      have hx1_lead : hN.equiv (dL.leading X_N m (res x1) (hres_W m x1 hx1_W)) = z := by
        have hlead_sum : dL.leading X_N m (res x1) (hres_W m x1 hx1_W) =
            ∑ i ∈ S, dL.leading X_N m (res (xi i)) (hres_W m (xi i) (hxi_W i)) := by
          have hsub : (⟨res x1, hres_W m x1 hx1_W⟩ : (dL.heightFiltration X_N).space m) =
              ∑ i ∈ S, ⟨res (xi i), hres_W m (xi i) (hxi_W i)⟩ := by
            apply Subtype.ext; rw [Submodule.coe_sum]; exact map_sum res _ _
          conv_lhs => change (dL.heightFiltration X_N).term m _; rw [hsub, map_sum]
          rfl
        rw [hlead_sum, map_sum]
        apply dL.cartan_ext
        intro j
        have hcoe : (∑ i ∈ S, hN.equiv (dL.leading X_N m (res (xi i)) (hres_W m (xi i) (hxi_W i)))).val =
            ∑ i ∈ S, (hN.equiv (dL.leading X_N m (res (xi i)) (hres_W m (xi i) (hxi_W i)))).val :=
          map_sum dL.cartanFamily.sums.val _ _
        rw [hcoe, ama_coeff_finset_sum]
        by_cases hjS : j ∈ S
        · rw [Finset.sum_eq_single j]
          · change (hN.equiv (dL.leading X_N m (res (xi j)) (hres_W m (xi j) (hxi_W j)))).val.coeff j = _
            rw [hxi_eq j]
            have hj_ht : dL.height j.val = m := by
              by_contra hne
              exact (Finsupp.mem_support_iff.mp hjS) (hz_piece j hne)
            rw [ite_eq_left hj_ht, IndexedAlgebra.incl_val, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; rfl
          · intro i _ hij
            change (hN.equiv (dL.leading X_N m (res (xi i)) (hres_W m (xi i) (hxi_W i)))).val.coeff j = 0
            rw [hxi_eq i]
            split_ifs
            · rw [IndexedAlgebra.incl_val, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hij.symm]
            · rfl
          · intro hnot; exact (hnot hjS).elim
        · rw [Finset.sum_eq_zero]
          · exact (Finsupp.notMem_support_iff.mp hjS).symm
          · intro i hi
            change (hN.equiv (dL.leading X_N m (res (xi i)) (hres_W m (xi i) (hxi_W i)))).val.coeff j = 0
            rw [hxi_eq i]
            split_ifs
            · rw [IndexedAlgebra.incl_val, AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_of_ne (fun h : j = i => hjS (h.symm ▸ hi))]
            · rfl
      have hdiff_prev : y - res x1 ∈ dL.W X_N.rep (m - 1) := by
        rw [← dL.leading_zero_iff X_N (Submodule.sub_mem _ hy (hres_W m x1 hx1_W))]
        apply hN.equiv.injective
        rw [map_zero]
        have hsub : (⟨y - res x1, Submodule.sub_mem _ hy (hres_W m x1 hx1_W)⟩ : (dL.heightFiltration X_N).space m) =
            ⟨y, hy⟩ - ⟨res x1, hres_W m x1 hx1_W⟩ := rfl
        have hlead_sub : dL.leading X_N m (y - res x1) (Submodule.sub_mem _ hy (hres_W m x1 hx1_W)) =
            dL.leading X_N m y hy - dL.leading X_N m (res x1) (hres_W m x1 hx1_W) := by
          change (dL.heightFiltration X_N).term m _ = _
          rw [hsub, map_sub]; rfl
        rw [hlead_sub, map_sub, hx1_lead, sub_self]
      obtain ⟨x2, hx2_W, hx2_eq⟩ := ih (y - res x1) hdiff_prev
      refine ⟨x1 + x2, Submodule.add_mem _ hx1_W (dL.W_mono X_M.rep (by omega) hx2_W), ?_⟩
      rw [map_add, hx2_eq, add_sub_cancel]
  have hstrict : ∀ m : ℤ, ∀ y ∈ dL.W X_N.rep m, ∃ x ∈ dL.W X_M.rep m, res x = y := by
    intro m y hy
    by_cases hm : m < 0
    · have hy0 : y = 0 := (Submodule.mem_bot K).mp ((hWN_neg hm) ▸ hy)
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hy0]⟩
    · have hmeq : ((m.toNat + 1 : ℕ) : ℤ) - 1 = m := by omega
      have := hstrict_nat (m.toNat + 1) y (hmeq.symm ▸ hy)
      rwa [hmeq] at this
  refine ⟨fun y => ?_, hstrict⟩
  obtain ⟨m, hm⟩ := dL.W_exhaustive X_N.rep y
  obtain ⟨x, _, hx⟩ := hstrict m y hm
  exact ⟨x, hx⟩

end GoodFiltrationMachinery

/-- **Compiled Levi surjectivity reduction under Donkin–Mathieu (`thm:main` L186, `thm:weights`
L243–244, Category B):**
Over `[IsAlgClosed K]`, given a Levi subgroup `ι : L.Hom G` with flag data `dL` on `L`:
under `LeviGoodRestriction redG ι dL` (Donkin–Mathieu `[BK, Cor 4.2.15]`) and
`LeviHighestSurjective redL redG ι FL` (justified by Part 3A's chamber perturbation),
restriction `ι.pullExt` and `ι.pullT` are BOTH surjective, and `ι.pullT` is strict for the
order filtration `F^q`! -/
theorem levi_surjective_of_good_and_highest
    {L : AffineGroup K A} {G : AffineGroup K B}
    (redL : L.Reductive) (redG : G.Reductive) (ι : L.Hom G)
    (hι_inj : Function.Injective ι.tangent)
    (S : Set (L.Point K)) (hS_cent : ∀ s ∈ S, ∀ x : L.Point K, s * x = x * s)
    (hS_lie : ∀ v : G.lie, (∀ s ∈ S, localAd (ι.point s) v = v) → ∃ w : L.lie, ι.tangent w = v)
    {FL : L.Flag} (dL : FL.Data)
    (hgood : LeviGoodRestriction redG ι dL)
    (hhighest : LeviHighestSurjective redL redG ι FL) :
    Function.Surjective ι.pullExt ∧
    Function.Surjective ι.pullT ∧
    (∀ (q : ℕ) (y : L.T), y ∈ L.F q → ∃ x : G.T, x ∈ G.F q ∧ ι.pullT x = y) := by
  obtain ⟨J⟩ := hgood
  have hwtL := (dL.schemeWeights_iff redL (L.extUntwist redL.smooth)).mp
    (dL.weights_and_degrees redL).ext
  obtain ⟨uN⟩ := hwtL.upper
  obtain ⟨hN⟩ := hwtL.height
  have hres_act : ∀ (g : L.Point K) (x : Untwist K G.FirstExt),
      Untwist.extend ι.pullExt (((G.extUntwist redG.smooth).alongHom ι).act g x) =
        (L.extUntwist redL.smooth).act g (Untwist.extend ι.pullExt x) := by
    intro g x
    apply (Untwist.of K L.FirstExt).symm.injective
    have h1 : (((G.extUntwist redG.smooth).alongHom ι).act g x) =
        (G.extUntwist redG.smooth).act (ι.point g) x := by
      rw [AlgebraAction.act, AlgebraAction.alongHom_point, AlgebraAction.act]
      have hbase : ι.point (base (Untwist K G.FirstExt) g) =
          base (Untwist K G.FirstExt) (ι.point g) :=
        Point.ext (AlgHom.ext fun _ => rfl)
      rw [hbase]
    rw [h1]
    change ι.pullExt (((G.extUntwist redG.smooth).act (ι.point g) x).val) =
      ((L.extUntwist redL.smooth).act g (Untwist.extend ι.pullExt x)).val
    unfold AffineGroup.extUntwist
    rw [AlgebraAction.untwist_act, AlgebraAction.untwist_act]
    change ι.pullExt (G.extAction.act (ι.point g) x.val) = L.extAction.act g (ι.pullExt x.val)
    rw [← AlgebraAction.act_rep, ← AlgebraAction.act_rep]
    have hdual : ι.dual (L.pointDual g) = G.pointDual (ι.point g) := by
      apply Dual.ext; intro b; exact (Hom.point_eval ι g b).symm
    have h := (AlgebraAction.over_action.mp ι.ext_over (L.pointDual g) x.val).symm
    rwa [hdual] at h
  have hsurj_untwist : Function.Surjective (Untwist.extend ι.pullExt) :=
    (surj_of_goodFiltration_and_upperSurj redL
      ((G.extUntwist redG.smooth).alongHom ι) (L.extUntwist redL.smooth)
      J uN hN (Untwist.extend ι.pullExt) hres_act hhighest).1
  have hsurj_ext : Function.Surjective ι.pullExt := fun y => by
    obtain ⟨ux, hux⟩ := hsurj_untwist (Untwist.of K L.FirstExt y)
    exact ⟨ux.val, (Untwist.of K L.FirstExt).injective hux⟩
  have hcomm : ∀ x : G.FirstExt,
      ι.pullT (canonicalSplittingAlgClosed redG x) =
        canonicalSplittingAlgClosed redL (ι.pullExt x) := fun x =>
    splitting_commutes_levi redL redG ι hι_inj S hS_cent hS_lie
      (canonicalSplittingAlgClosed_spec redL) (canonicalSplittingAlgClosed_spec redG) x
  have hsurj_tate : Function.Surjective ι.pullT :=
    (levi_surj_ext_iff_tate ι hcomm).mp hsurj_ext
  refine ⟨hsurj_ext, hsurj_tate, fun q y hy =>
    levi_pullT_strict_of_surj redL redG ι
      (canonicalSplittingAlgClosed_spec redL) (canonicalSplittingAlgClosed_spec redG)
      hcomm hsurj_ext q hy⟩

end LeviDonkinMathieu

/-! ### Section 4: Rational Open-Orbit Pair Descent (`cor:field`) — 100% Unconditional -/

section RationalOpenOrbitDescent

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem base_ground_u {L B : Type} [Field L] [CommRing B] [Algebra L B]
    {H : AffineGroup L B} (g : H.Point L) : base L g = g := by
  ext u
  exact Algebra.algebraMap_self_apply _

private theorem conj_sq_one_u {M : Type*} [Group M] {g n : M} (hn : n ^ 2 = 1) :
    (g * n * g⁻¹) ^ 2 = 1 := by
  rw [sq] at hn ⊢
  calc g * n * g⁻¹ * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by group
    _ = 1 := by rw [hn, mul_one, mul_inv_cancel]

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Base change of a `K`-rational point `y : G.Point K` to `(G.extendField L).Point L`. -/
def extendPoint (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    (y : G.Point K) : (G.extendField L).Point L :=
  (G.restrictPoint L L).symm (base L y)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem extendPoint_sq_one (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    {y : G.Point K} (hy : y ^ 2 = 1) :
    (extendPoint G L y) ^ 2 = 1 := by
  apply (G.restrictPoint L L).injective
  rw [map_pow, map_one, extendPoint, MulEquiv.apply_symm_apply, sq]
  unfold base
  rw [← map_mul, ← sq, hy, map_one]

omit [CharP K 2] [Algebra.FiniteType K A] in
private def extendLin (_G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    (v : A →ₗ[K] K) : L ⊗[K] A →ₗ[L] L :=
  let b : L →ₗ[K] A →ₗ[K] L :=
    { toFun := fun c =>
        { toFun := fun a => c * algebraMap K L (v a)
          map_add' := fun a₁ a₂ => by rw [map_add, map_add, mul_add]
          map_smul' := fun k a => by
            rw [map_smul, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
            ring }
      map_add' := fun c₁ c₂ => LinearMap.ext fun a => by dsimp; ring
      map_smul' := fun k c => LinearMap.ext fun a => by
        dsimp; rw [Algebra.smul_def, Algebra.smul_def]; ring }
  let fK : L ⊗[K] A →ₗ[K] L := TensorProduct.lift b
  { toFun := fK
    map_add' := fK.map_add
    map_smul' := fun c t => by
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      | tmul d a =>
        change fK ((c * d) ⊗ₜ[K] a) = c * fK (d ⊗ₜ[K] a)
        simp only [fK, TensorProduct.lift.tmul, b, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc] }

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem extendLin_tmul (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    (v : A →ₗ[K] K) (c : L) (a : A) :
    extendLin G L v (c ⊗ₜ[K] a) = c * algebraMap K L (v a) := rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem extendLin_one (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    (v : A →ₗ[K] K) (a : A) :
    extendLin G L v ((1 : L) ⊗ₜ[K] a) = algebraMap K L (v a) := by
  rw [extendLin_tmul, one_mul]

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Base change of a `K`-rational Lie algebra element `x : G.lie` to `(G.extendField L).lie`. -/
def extendLie (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    (x : G.lie) : (G.extendField L).lie :=
  ⟨Dual.ofLin (G.extendField L) (extendLin G L x.val.lin), by
    intro t s
    rw [Dual.lin_ofLin]
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [add_mul, map_add, map_add, map_add, h₁, h₂]
      ring
    | tmul c a =>
      induction s using TensorProduct.inductionOn with
      | add s₁ s₂ h₁ h₂ =>
        rw [mul_add, map_add, map_add, map_add, h₁, h₂]
        ring
      | tmul d b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, extendLin_tmul, extendLin_tmul, extendLin_tmul,
          G.extendField_ε_tmul, G.extendField_ε_tmul, x.property a b,
          map_add, map_mul, map_mul]
        ring⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem extendLie_lin_one (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    (x : G.lie) (a : A) :
    (extendLie G L x).val.lin ((1 : L) ⊗ₜ[K] a) = algebraMap K L (x.val.lin a) := by
  change extendLin G L x.val.lin ((1 : L) ⊗ₜ[K] a) = _
  exact extendLin_one G L x.val.lin a

omit [Algebra.FiniteType K A] in
/-- Base change of a restricted square-zero element `x ∈ N(K)` remains in `N(L)`. -/
theorem extendLie_rsq_zero (G : AffineGroup K A) (L : Type) [Field L] [CharP L 2] [Algebra K L]
    {x : G.lie} (hx : G.rsq x = 0) :
    (G.extendField L).rsq (extendLie G L x) = 0 := by
  apply Subtype.ext
  apply Dual.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, h₁, h₂, ← map_add]
  | tmul c a =>
    rw [← Scalar.smul_one, map_smul, smul_eq_mul]
    have h1 : ((G.extendField L).rsq (extendLie G L x)).val.lin ((1 : L) ⊗ₜ[K] a) = 0 := by
      change (G.extendField L).conv (extendLie G L x).val.lin (extendLie G L x).val.lin
        ((1 : L) ⊗ₜ[K] a) = 0
      rw [G.restrict_conv L (u := (Algebra.ofId K L).toLinearMap.comp x.val.lin)
        (v := (Algebra.ofId K L).toLinearMap.comp x.val.lin)
        (fun b => extendLie_lin_one G L x b)
        (fun b => extendLie_lin_one G L x b) a]
      have hconv := LinearMap.congr_fun
        (G.conv_extend (Algebra.ofId K L) x.val.lin x.val.lin).symm a
      rw [hconv]
      change algebraMap K L ((G.rsq x).val.lin a) = 0
      rw [hx]
      exact map_zero _
    rw [h1, mul_zero]; rfl

/-- Helper: `eT` extends over `Lbar = AlgebraicClosure K` to `eTL` at `extendPoint G Lbar y`. -/
private theorem pullOrbit_tate_baseChange {G : AffineGroup K A} (red : G.Reductive)
    (y : G.Point K) (hy : y ^ 2 = 1) (t : G.T) :
    let Lbar := AlgebraicClosure K
    let Gext := G.extendField Lbar
    let redL := red.extendField Lbar
    let yL := extendPoint G Lbar y
    let hyL := extendPoint_sq_one G Lbar hy
    ((1 : Lbar) ⊗ₜ[K]
      ((G.involutionAction red.smooth).pullOrbit (involutionEval y hy) red.tateEvaluation.toAlgHom t)) =
    (Gext.involutionAction redL.smooth).pullOrbit (involutionEval yL hyL) redL.tateEvaluation.toAlgHom
      (G.scalarT Lbar t) := by
  intro Lbar Gext redL yL hyL
  obtain ⟨a, rfl⟩ := Symbol.cls_surjective G.σ.toRingHom t
  apply Gext.separating_of_smooth redL.smooth
  intro g
  have hLHS : g.eval ((1 : Lbar) ⊗ₜ[K]
      ((G.involutionAction red.smooth).pullOrbit (involutionEval y hy) red.tateEvaluation.toAlgHom
        (Symbol.cls G.σ.toRingHom a))) =
      (G.restrictPoint Lbar Lbar g * base Lbar y * (G.restrictPoint Lbar Lbar g)⁻¹).eval a.val := by
    rw [← G.restrictPoint_eval Lbar Lbar g, AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom,
      red.tateEvaluation_fixed a]
    have htest := DFunLike.congr_fun
      (involution_orbit_test y hy red.smooth (G.restrictPoint Lbar Lbar g)) a.val
    exact htest
  have hRHS : g.eval ((Gext.involutionAction redL.smooth).pullOrbit (involutionEval yL hyL)
      redL.tateEvaluation.toAlgHom (G.scalarT Lbar (Symbol.cls G.σ.toRingHom a))) =
      (G.restrictPoint Lbar Lbar g * base Lbar y * (G.restrictPoint Lbar Lbar g)⁻¹).eval a.val := by
    let aL : fixedRing Gext.σ.toRingHom :=
      mapFixed (Scalar.incl K Lbar A) (G.extendField_inv Lbar) a
    have hsc : G.scalarT Lbar (Symbol.cls G.σ.toRingHom a) = Symbol.cls Gext.σ.toRingHom aL := rfl
    rw [hsc, AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom, redL.tateEvaluation_fixed aL]
    have htest := DFunLike.congr_fun
      (involution_orbit_test (G := Gext) yL hyL redL.smooth g) aL.val
    change ((g.eval.comp ((Gext.involutionAction redL.smooth).orbitAt (involutionEval yL hyL))).comp
      (Inversion.restrict Gext.σ)) aL.val = _
    rw [htest]
    change (g * base Lbar yL * g⁻¹).eval ((1 : Lbar) ⊗ₜ[K] a.val) = _
    rw [← G.restrictPoint_eval Lbar Lbar, map_mul, map_mul, map_inv, base_ground_u yL,
      show G.restrictPoint Lbar Lbar yL = base Lbar y from
        (G.restrictPoint Lbar Lbar).apply_symm_apply (base Lbar y)]
  exact hLHS.trans hRHS.symm

/-- Helper: `eE` extends over `Lbar = AlgebraicClosure K` to `eEL` at `extendLie G Lbar x`. -/
private theorem pullOrbit_ext_baseChange {G : AffineGroup K A} (red : G.Reductive)
    (x : G.lie) (hx : G.rsq x = 0) (a : G.FirstExt) :
    let Lbar := AlgebraicClosure K
    let Gext := G.extendField Lbar
    let redL := red.extendField Lbar
    let xL := extendLie G Lbar x
    let hxL := extendLie_rsq_zero G Lbar hx
    ((1 : Lbar) ⊗ₜ[K]
      ((G.coneAction red.smooth).pullOrbit (coneEval x hx) red.extEvaluation.toAlgHom a)) =
    (Gext.coneAction redL.smooth).pullOrbit (coneEval xL hxL) redL.extEvaluation.toAlgHom
      (G.scalarExt Lbar a) := by
  intro Lbar Gext redL xL hxL
  obtain ⟨b, rfl⟩ := G.barExt.surjective a
  apply Gext.separating_of_smooth redL.smooth
  intro g
  rw [← G.restrictPoint_eval Lbar Lbar g, AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom,
    red.extEvaluation_bar, G.scalarExt_bar, AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom,
    redL.extEvaluation_bar, ← G.scalarH_eq_bar Lbar red.smooth]
  let p₁ : G.Cone →ₐ[K] Lbar :=
    (G.restrictPoint Lbar Lbar g).eval.comp ((G.coneAction red.smooth).orbitAt (coneEval x hx))
  let p₂ : G.Cone →ₐ[K] Lbar :=
    G.scalarConePoint Lbar red.smooth
      (g.eval.comp ((Gext.coneAction redL.smooth).orbitAt (coneEval xL hxL)))
  change p₁ (G.evalH b) =
    (g.eval.comp ((Gext.coneAction redL.smooth).orbitAt (coneEval xL hxL)))
      (Gext.evalH (G.scalarH Lbar red.smooth b))
  rw [← G.scalarCone_eval Lbar red.smooth]
  change p₁ (G.evalH b) = p₂ (G.evalH b)
  suffices hp : p₁ = p₂ by rw [hp]
  apply AlgHom.ext
  intro c
  obtain ⟨q, rfl⟩ := G.polyD.restrict_surjective c
  have hcomp : p₁.comp G.polyD.restrict = p₂.comp G.polyD.restrict := by
    apply G.vector_injective
    apply LinearMap.ext
    intro r
    have h1 : G.vector (p₁.comp G.polyD.restrict) r =
        G.adj (G.restrictPoint Lbar Lbar g)⁻¹ (G.scalarLie Lbar x) r :=
      LinearMap.congr_fun (cone_orbit_test red.smooth x hx (G.restrictPoint Lbar Lbar g)) r
    have h2 : G.vector (p₂.comp G.polyD.restrict) r =
        G.adj (G.restrictPoint Lbar Lbar g)⁻¹ (G.scalarLie Lbar x) r := by
      rw [G.vector_apply, AlgHom.comp_apply]
      change (g.eval.comp ((Gext.coneAction redL.smooth).orbitAt (coneEval xL hxL)))
        (G.scalarCone Lbar red.smooth (G.polyD.restrict (G.linearJet r))) = _
      rw [G.scalarCone_restrict, G.scalarQ_linear]
      change Gext.vector ((g.eval.comp ((Gext.coneAction redL.smooth).orbitAt (coneEval xL hxL))).comp
        Gext.polyD.restrict) ((1 : Lbar) ⊗ₜ[K] r) = _
      rw [cone_orbit_test (G := Gext) redL.smooth xL hxL g]
      have hlin : ∀ u : A, Gext.scalarLie Lbar xL ((1 : Lbar) ⊗ₜ[K] u) = G.scalarLie Lbar x u := by
        intro u
        change algebraMap Lbar Lbar (xL.val.lin ((1 : Lbar) ⊗ₜ[K] u)) = algebraMap K Lbar (x.val.lin u)
        rw [Algebra.algebraMap_self_apply]
        exact extendLie_lin_one G Lbar x u
      rw [G.restrict_adj Lbar g⁻¹ hlin r, map_inv]
    exact h1.trans h2.symm
  exact DFunLike.congr_fun hcomp q

/-- **Rational basepoint descent over ANY (possibly imperfect) char-2 field (`cor:field`, 100% UNCONDITIONAL):**
Given concrete `K`-rational points `y : G.Point K` (`y ^ 2 = 1`) and `x : G.lie` (`G.rsq x = 0`)
such that `(expPoint (red.extendField K̄) x_K̄).1 = y_K̄` and orbit pullback at `y` is injective on
`G.T`, `G` admits a unique multiplicative splitting `φ : G.FirstExt ≃ₐ[K] G.T` over `K`. -/
theorem existsUnique_splitting_of_rational_pair {G : AffineGroup K A} (red : G.Reductive)
    (y : G.Point K) (hy : y ^ 2 = 1) (x : G.lie) (hx : G.rsq x = 0)
    (hexp : (expPoint (red.extendField (AlgebraicClosure K))
        ⟨extendLie G (AlgebraicClosure K) x, extendLie_rsq_zero G (AlgebraicClosure K) hx⟩).1 =
      extendPoint G (AlgebraicClosure K) y)
    (heT_inj : Function.Injective
      ((G.involutionAction red.smooth).pullOrbit (involutionEval y hy) red.tateEvaluation.toAlgHom)) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ := by
  let Lbar := AlgebraicClosure K
  let Gext := G.extendField Lbar
  let redL := red.extendField Lbar
  let yL := extendPoint G Lbar y
  let hyL := extendPoint_sq_one G Lbar hy
  let xL := extendLie G Lbar x
  let hxL := extendLie_rsq_zero G Lbar hx
  let eT := (G.involutionAction red.smooth).pullOrbit (involutionEval y hy) red.tateEvaluation.toAlgHom
  let eE := (G.coneAction red.smooth).pullOrbit (coneEval x hx) red.extEvaluation.toAlgHom
  let eTL := (Gext.involutionAction redL.smooth).pullOrbit (involutionEval yL hyL) redL.tateEvaluation.toAlgHom
  let eEL := (Gext.coneAction redL.smooth).pullOrbit (coneEval xL hxL) redL.extEvaluation.toAlgHom
  let φbar := canonicalSplittingAlgClosed redL
  have heT_ext : ∀ w : Lbar ⊗[K] G.T,
      Algebra.TensorProduct.map (AlgHom.id Lbar Lbar) eT w =
        eTL ((G.scalarT_extends Lbar).equiv w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | tmul c t =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← Scalar.smul_one,
        (G.scalarT_extends Lbar).equiv_tmul, map_smul, pullOrbit_tate_baseChange red y hy t]
  have heTL_φbar : ∀ z : Gext.FirstExt, eTL (φbar z) = eEL z := by
    intro z
    apply Gext.separating_of_smooth redL.smooth
    intro g
    have hgx_rsq : Gext.rsq (localAd g xL) = 0 := by rw [localAd_sq, hxL, map_zero]
    have hgy_sq : (g * yL * g⁻¹) ^ 2 = 1 := conj_sq_one_u hyL
    have hexp_g : (expPoint redL ⟨localAd g xL, hgx_rsq⟩).1 = g * yL * g⁻¹ := by
      rw [expPoint_equivariant redL g ⟨xL, hxL⟩, hexp]
    have hL : g.eval (eTL (φbar z)) =
        involutionEval (g * yL * g⁻¹) hgy_sq (redL.tateEvaluation (φbar z)).val := by
      rw [AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom, AlgebraAction.orbitAt_eval,
        ← AlgHom.comp_apply, ← involutionEval_translate redL.smooth hyL hgy_sq g rfl]
    have hR : g.eval (eEL z) =
        coneEval (localAd g xL) hgx_rsq (redL.extEvaluation z).val := by
      rw [AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom, AlgebraAction.orbitAt_eval,
        ← AlgHom.comp_apply, ← coneEval_translate redL.smooth xL hxL g hgx_rsq rfl]
    rw [hL, hR]
    have hinv_eq : involutionEval (g * yL * g⁻¹) hgy_sq =
        involutionEval (expPoint redL ⟨localAd g xL, hgx_rsq⟩).1
          (expPoint redL ⟨localAd g xL, hgx_rsq⟩).2 := by
      apply AlgHom.ext; intro b
      obtain ⟨r, rfl⟩ := Inversion.restrict_surjective Gext.σ b
      rw [involutionEval_restrict, involutionEval_restrict, hexp_g]
    rw [hinv_eq]
    exact expPoint_pullback_eq_splitting redL ⟨localAd g xL, hgx_rsq⟩ z
  refine existsUnique_splitting_of_split_basepoints red eT eE (fun a => ?_) heT_inj
  change Algebra.TensorProduct.map (AlgHom.id Lbar Lbar) eT
      ((G.scalarT_extends Lbar).equiv.symm (φbar (G.scalarExt Lbar a))) =
    (1 : Lbar) ⊗ₜ[K] (eE a)
  rw [heT_ext, AlgEquiv.apply_symm_apply, heTL_φbar, ← pullOrbit_ext_baseChange red x hx a]

/-- **Rational open-orbit pair descent over ANY (possibly imperfect) char-2 field (`cor:field`, 100% UNCONDITIONAL):**
Whenever `G` over ANY characteristic-two field `K` possesses a single `K`-rational pair
`(y, x)` (`y ^ 2 = 1`, `G.rsq x = 0`) whose base change to `K̄` lies on the open `G(K̄)`-orbit
and satisfies `E(x_K̄) = y_K̄`, `G` unconditionally admits a unique multiplicative splitting
`φ : G.FirstExt ≃ₐ[K] G.T` over `K`! -/
theorem existsUnique_splitting_of_rational_open_pair {G : AffineGroup K A} (red : G.Reductive)
    (y : G.Point K) (hy : y ^ 2 = 1) (x : G.lie) (hx : G.rsq x = 0)
    (hexp : (expPoint (red.extendField (AlgebraicClosure K))
        ⟨extendLie G (AlgebraicClosure K) x, extendLie_rsq_zero G (AlgebraicClosure K) hx⟩).1 =
      extendPoint G (AlgebraicClosure K) y)
    (hopen : ∃ (F : (G.extendField (AlgebraicClosure K)).Flag) (d : F.Data)
        (n : (G.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K))
        (hn : n ^ 2 = 1)
        (g : (G.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K)),
      g * n * g⁻¹ = extendPoint G (AlgebraicClosure K) y ∧
      ((G.extendField (AlgebraicClosure K)).involutionAction
          (red.extendField (AlgebraicClosure K)).smooth).OrbitRow
        (involutionEval n hn) (red.extendField (AlgebraicClosure K)).tateEvaluation.toAlgHom F d.D) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ := by
  let Lbar := AlgebraicClosure K
  let Gext := G.extendField Lbar
  let redL := red.extendField Lbar
  let yL := extendPoint G Lbar y
  let hyL := extendPoint_sq_one G Lbar hy
  obtain ⟨F, d, n, hn, g, hgy, hrow⟩ := hopen
  have heTL_inj : Function.Injective
      ((Gext.involutionAction redL.smooth).pullOrbit (involutionEval yL hyL) redL.tateEvaluation.toAlgHom) :=
    (pullOrbit_tate_translate_props redL hn hyL g hgy hrow).1
  have heT_inj : Function.Injective
      ((G.involutionAction red.smooth).pullOrbit (involutionEval y hy) red.tateEvaluation.toAlgHom) := by
    intro t₁ t₂ h
    apply (G.scalarT_extends Lbar).injective
    apply heTL_inj
    rw [← pullOrbit_tate_baseChange red y hy t₁, ← pullOrbit_tate_baseChange red y hy t₂, h]
  exact existsUnique_splitting_of_rational_pair red y hy x hx hexp heT_inj

/-- **Constant extended Rees isomorphism over ANY (possibly imperfect) char-2 field (`cor:field`, `eq:constant`):**
Instant corollary of `existsUnique_splitting_of_rational_open_pair`. -/
def constantReesEquiv_of_rational_open_pair {G : AffineGroup K A} (red : G.Reductive)
    (y : G.Point K) (hy : y ^ 2 = 1) (x : G.lie) (hx : G.rsq x = 0)
    (hexp : (expPoint (red.extendField (AlgebraicClosure K))
        ⟨extendLie G (AlgebraicClosure K) x, extendLie_rsq_zero G (AlgebraicClosure K) hx⟩).1 =
      extendPoint G (AlgebraicClosure K) y)
    (hopen : ∃ (F : (G.extendField (AlgebraicClosure K)).Flag) (d : F.Data)
        (n : (G.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K))
        (hn : n ^ 2 = 1)
        (g : (G.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K)),
      g * n * g⁻¹ = extendPoint G (AlgebraicClosure K) y ∧
      ((G.extendField (AlgebraicClosure K)).involutionAction
          (red.extendField (AlgebraicClosure K)).smooth).OrbitRow
        (involutionEval n hn) (red.extendField (AlgebraicClosure K)).tateEvaluation.toAlgHom F d.D) :
    Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees :=
  ((existsUnique_splitting_of_rational_open_pair red y hy x hx hexp hopen).choose_spec.1).constantReesEquiv

end RationalOpenOrbitDescent

end
end CharTwo.ExtensionA204.SplittingUpgrades

-- Axiom audit for every public definition and theorem:
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.etaComponent
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.fixed_by_JX_etaComponent
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.fixed_by_JX_pos_eta_zero
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.lem_rigid_weights_zero_or_neg2
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.lem_rigid_eta_weights_subset
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.lem_rigid_eq_sum_zero_neg2
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.splitting_commutes_levi_general
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.splitting_commutes_levi_perfect
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.perturbedPositive
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_chamber_extension_selfDual
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_surj_ext_iff_tate
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_pullExt_graded_surj
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_pullT_strict_of_surj
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_surj_descend_field
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.LeviGoodRestriction
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.LeviHighestSurjective
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.surj_of_goodFiltration_and_upperSurj
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_surjective_of_good_and_highest
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.extendPoint
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.extendPoint_sq_one
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.extendLie
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.extendLie_rsq_zero
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.existsUnique_splitting_of_rational_pair
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.existsUnique_splitting_of_rational_open_pair
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.constantReesEquiv_of_rational_open_pair
