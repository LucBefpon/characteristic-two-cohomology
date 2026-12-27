import Extension2C.ParabolicSubalgebra
import Extension.WeylInvolutions

/-!
# Parabolic restriction at nonzero weights: brackets, degree 1, and degree-2 cycle structure

This module formalizes Paragraphs 2, 3, and 5 of Proposition 11.8 (`prop:parabolic`,
`inputs/cohomology.tex` L3494–3508 and L3519–3532) for ANY connected reductive group `G`
in characteristic two and ANY root-addition-closed subset `S ⊆ Φ` containing `Φ^+`
(in particular every standard negative parabolic `S_J = parabolicRoots d J`):

1. **Root geometry and unconditional Lie brackets (`Section 1`):**
   - `pair_eq_zero_of_add_eq_two_mul`: distinct roots `a, b ∈ Φ` with `a + b = 2λ ≠ 0`
     satisfy `a ⊥ b` and `⟨λ, a^∨⟩ = ⟨λ, b^∨⟩ = 1`.
   - `bracketCoeff_ne_zero_of_sub_not_mem_and_odd`: master 4-line Jacobi nonvanishing lemma
     (`r, u, r + u ∈ Φ`, `r - u ∉ Φ`, `r ≠ u`, `Odd ⟨r, u^∨⟩` ⇒ `bracketCoeff p h r u ≠ 0`).
   - **Bracket 2 (`bracketCoeff_ne_zero_of_perp_sum_mem`)** and
     **Bracket 1 (`bracketCoeff_eq_zero_of_perp_sum_mem`)**: when `a ⊥ b` and `a + b ∈ Φ`,
     `[E_{-a}, E_{-(b-a)}] ≠ 0` and `[E_{-a}, E_{-b}] = 0` — 100% unconditional!
   - **Paragraph 5 bridge & Bracket 3 (`distinct_pairs_bridge`)**: for distinct pairs
     `a + b = c + d = 2λ ∉ Φ`, constructs `u = a₁ - c₁ = d₁ - b₁ ∈ Φ^+ ⊆ S` with `u ⊥ λ`,
     `c₁ - u ∉ Φ`, `b₁ - u ∉ Φ`, `bracketCoeff p h c₁ u ≠ 0`, and `bracketCoeff p h b₁ u ≠ 0`.

2. **Degree-1 surjectivity and degree-2 zero boundaries (`Section 2`):**
   - `subD_cVar_two_mul_eq_zero`: `d_Q(c_{2λ}) = 0` on `Q(S)` (even on `Q(Φ)`) for `2λ ≠ 0`.
   - **`resH_surj_degree_one`**: 100% unconditional surjectivity `H^1(Q(Φ)) ↠ H^1(Q(S))`!
   - `coboundary_two_eq_zero_of_two_mul_ne_zero`: `B^2(Q(S))_{2λ} = 0` for all `2λ ≠ 0`,
     hence cycles in `Q(S)_{2, 2λ}` inject into `H^2(Q(S))_{2λ}`.

3. **Degree-2 cycle analysis at every `2λ ≠ 0` (`Section 3`):**
   - `cycle_two_coeff_h_c_eq_zero`: no `h_i c_{2λ}` terms in degree-2 cycles.
   - `cVar_sq_cycle` & `cVar_sq_lifts`: `c_λ^2` (`λ ∈ S`) is a cycle and lifts directly.
   - **Paragraph 3 (`cycle_two_mixed_eq_zero_of_two_mul_mem_signedRoots`,
     `Hqw_two_eq_bot_of_two_mul_mem_signedRoots`)**: when `2λ ∈ Φ`, all mixed terms vanish
     and `H^2(Q(S))_{2λ} = ⊥`.
   - **Paragraph 5 (`cycle_two_mixed_coupled`, `cycle_two_mixed_zero_of_one_zero`,
     `cycle_two_decomp_of_mixed_witness`)**: unconditionally, the mixed cycle space at
     `2λ ∉ Φ` has dimension `≤ 1`, and any cycle with a single nonzero mixed coefficient
     is nonzero on EVERY mixed pair and spans the mixed part!
   - **Exact Chevalley basis formula (`ChevalleyNormalized`, `cycle_two_mixed_eq_const_mul_mixedSum`)**:
     under Chevalley normalization `eq:string` (`bracketCoeff r u = 1` when `r - u ∉ Φ, r + u ∈ Φ`),
     all mixed coefficients are equal, giving the exact manuscript sum `∑_{{a,b} ⊆ S, a ≠ b, a+b=2λ} c_a c_b`.
-/

namespace CharTwo.Extension2C.ParabolicNonzeroWeights
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open CharTwo.Extension2C.ParabolicSubalgebra
open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ### Section 1: Root Geometry and Unconditional Lie Brackets -/

section RootGeometryAndBrackets

variable {K A : Type} [Field K] [Infinite K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [Infinite K] [CharP K 2] in
private theorem coeff_zero' {ι : Type*} (m : ι →₀ ℕ) : (0 : MvPolynomial ι K).coeff m = 0 := by
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

omit [Infinite K] [CharP K 2] in
private theorem coeff_add' {ι : Type*} (f g : MvPolynomial ι K) (m : ι →₀ ℕ) :
    (f + g).coeff m = f.coeff m + g.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

omit [Infinite K] [CharP K 2] in
private theorem X_mul_X_eq_monomial {ι : Type*} (a b : ι) :
    (X a : MvPolynomial ι K) * X b =
      MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  change MvPolynomial.monomial (Finsupp.single a 1) (1 : K) *
    MvPolynomial.monomial (Finsupp.single b 1) 1 = _
  rw [MvPolynomial.monomial_mul_monomial, mul_one]

omit [Infinite K] [CharP K 2] in
private theorem X_sq_eq_monomial {ι : Type*} (a : ι) :
    (X a : MvPolynomial ι K) ^ 2 = MvPolynomial.monomial (Finsupp.single a 2) 1 := by
  rw [pow_two, X_mul_X_eq_monomial, ← Finsupp.single_add]

private theorem weight_one_eq_sum {ι : Type*} (m : ι →₀ ℕ) :
    (Finsupp.weight 1) m = m.sum (fun _ n => n) := by
  simp [Finsupp.weight_apply]

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- **Paragraph 2 root orthogonality**: if `a, b ∈ Φ` are distinct roots with `a + b = 2λ ≠ 0`,
then `a ⊥ b`, `⟨λ, a^∨⟩ = 1`, `⟨λ, b^∨⟩ = 1`, and `d.metric a b = 0`. -/
theorem pair_eq_zero_of_add_eq_two_mul (hs : d.Signed) (hd : d.NoDouble)
    {a b lam : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hne : a ≠ b) (hsum : a + b = 2 • lam) (h2ne : 2 • lam ≠ 0) :
    Lattice.pair a (signedCoroot d b) = 0 ∧
    Lattice.pair b (signedCoroot d a) = 0 ∧
    Lattice.pair lam (signedCoroot d a) = 1 ∧
    Lattice.pair lam (signedCoroot d b) = 1 ∧
    d.metric a b = 0 := by
  have hneg : a ≠ -b := fun h => h2ne (by rw [← hsum, h, neg_add_cancel])
  have hp_a : Lattice.pair a (signedCoroot d a) = 2 := pair_signedCoroot_self hs ha
  have hp_b : Lattice.pair b (signedCoroot d b) = 2 := pair_signedCoroot_self hs hb
  have hba_even : 2 ∣ Lattice.pair b (signedCoroot d a) := by
    have h1 := congrArg (fun x => Lattice.pair x (signedCoroot d a)) hsum
    rw [add_pair, hp_a, two_smul, add_pair] at h1
    refine ⟨Lattice.pair lam (signedCoroot d a) - 1, by omega⟩
  have hab_even : 2 ∣ Lattice.pair a (signedCoroot d b) := by
    have h1 := congrArg (fun x => Lattice.pair x (signedCoroot d b)) hsum
    rw [add_pair, hp_b, two_smul, add_pair] at h1
    refine ⟨Lattice.pair lam (signedCoroot d b) - 1, by omega⟩
  have hbd := pair_mul_pair_bounds hs hd ha hb hne hneg
  rcases hab_even with ⟨k₁, hk₁⟩
  rcases hba_even with ⟨k₂, hk₂⟩
  have hmul0 : Lattice.pair a (signedCoroot d b) * Lattice.pair b (signedCoroot d a) = 0 := by
    rw [hk₁, hk₂] at hbd ⊢
    have h4 : 4 * (k₁ * k₂) = 2 * k₁ * (2 * k₂) := by ring
    omega
  have hab0 : Lattice.pair a (signedCoroot d b) = 0 := by
    rcases mul_eq_zero.mp hmul0 with h0 | h0
    · exact h0
    · exact (pair_zero_iff_signed hs ha hb).mpr h0
  have hba0 : Lattice.pair b (signedCoroot d a) = 0 := (pair_zero_iff_signed hs ha hb).mp hab0
  have hla : Lattice.pair lam (signedCoroot d a) = 1 := by
    have h1 := congrArg (fun x => Lattice.pair x (signedCoroot d a)) hsum
    rw [add_pair, hp_a, hba0, add_zero, two_smul, add_pair] at h1
    omega
  have hlb : Lattice.pair lam (signedCoroot d b) = 1 := by
    have h1 := congrArg (fun x => Lattice.pair x (signedCoroot d b)) hsum
    rw [add_pair, hp_b, hab0, zero_add, two_smul, add_pair] at h1
    omega
  have hmet0 : d.metric a b = 0 := by
    have hm := metric_pair_signed hs hb a
    rw [hab0, zero_mul] at hm
    omega
  exact ⟨hab0, hba0, hla, hlb, hmet0⟩

/-- Coroot tangent vector `h_a ∈ Lie T` for any signed root `a ∈ Φ` (equals `h_{-a}` in char 2). -/
def signedCorootTangent (p : d.RootGroups) (a : F.P) (ha : a ∈ d.signedRoots) : G.lie :=
  if hap : a ∈ d.roots then
    (p.root a hap).corootTangent
  else
    (p.root (-a) ((d.mem_signedRoots a).mp ha |>.resolve_left hap)).corootTangent

theorem ad_rootVec_neg (p : d.RootGroups) (h : p.RootSpaces) {a : F.P} (ha : a ∈ d.signedRoots) :
    G.model.ad (rootVec p a ha) (rootVec p (-a) (d.signed_neg ha)) =
      signedCorootTangent p a ha := by
  unfold signedCorootTangent
  by_cases hap : a ∈ d.roots
  · rw [dite_eq_left hap]
    exact rootVec_ad_opposite p h hap
  · rw [dite_eq_right hap]
    have hna : -a ∈ d.roots := (d.mem_signedRoots a).mp ha |>.resolve_left hap
    rw [G.model.ad_symm]
    have hopp := rootVec_ad_opposite p h hna
    have haux : ∀ (x : F.P) (hx : x ∈ d.signedRoots), x = a → rootVec p x hx = rootVec p a ha := by
      rintro _ _ rfl; rfl
    rw [haux (- -a) _ (neg_neg a)] at hopp
    exact hopp

theorem ad_signedCorootTangent (p : d.RootGroups) (hs : d.Signed)
    {a b : F.P} (ha : a ∈ d.signedRoots) {v : G.lie} (hv : F.T.Weight b v) :
    G.model.ad (signedCorootTangent p a ha) v =
      (Lattice.pair b (signedCoroot d a) : K) • v := by
  unfold signedCorootTangent
  by_cases hap : a ∈ d.roots
  · rw [dite_eq_left hap, signedCoroot_of_mem_roots d hap]
    exact (p.root a hap).coroot_action hv
  · rw [dite_eq_right hap]
    have hna : -a ∈ d.roots := (d.mem_signedRoots a).mp ha |>.resolve_left hap
    have hcast : (Lattice.pair b (signedCoroot d a) : K) = (Lattice.pair b (d.coroot (-a)) : K) := by
      rw [signedCoroot_of_neg_mem_roots hs hna, pair_neg, Int.cast_neg, CharTwo.neg_eq]
    rw [hcast]
    exact (p.root (-a) hna).coroot_action hv

/-- **Master Jacobi nonvanishing lemma (100% unconditional in char 2)**:
if `r, u, r + u ∈ Φ`, `r - u ∉ Φ`, `r ≠ u`, and `⟨r, u^∨⟩` is odd, then
`[E_{-r}, E_{-u}] ≠ 0`, i.e., `bracketCoeff p h r u ≠ 0`. -/
theorem bracketCoeff_ne_zero_of_sub_not_mem_and_odd (p : d.RootGroups) (h : p.RootSpaces)
    {r u : F.P} (hr : r ∈ d.signedRoots) (hu : u ∈ d.signedRoots)
    (hru : r + u ∈ d.signedRoots) (hsub : r - u ∉ d.signedRoots)
    (hne : r ≠ u) (hodd : Odd (Lattice.pair r (signedCoroot d u))) :
    bracketCoeff p h r u ≠ 0 := by
  rw [bracketCoeff_ne_zero_iff p h hr hu hru]
  intro had0
  have hjac := G.model.ad_ad (rootVec p (-u) (d.signed_neg hu)) (rootVec p r hr) (rootVec p u hu)
  rw [had0, map_zero] at hjac
  have h1 : G.model.ad (rootVec p (-u) (d.signed_neg hu)) (rootVec p r hr) = 0 := by
    apply ad_rootVec_eq_zero_of_not_mem p h (d.signed_neg hu) hr
    · intro h0; exact hne (by have : -u + r = 0 := h0; exact eq_of_sub_eq_zero (by abel_nf at this ⊢; exact this))
    · intro hmem
      have hneg : -(-u + r) ∈ d.signedRoots := d.signed_neg hmem
      have heq : -(-u + r) = -(r - u) := by abel
      rw [heq] at hneg
      exact hsub (by simpa only [neg_neg] using d.signed_neg hneg)
  rw [h1, G.model.ad_symm 0, map_zero, zero_add] at hjac
  rw [G.model.ad_symm (rootVec p (-u) _), ad_rootVec_neg p h hu, G.model.ad_symm,
    ad_signedCorootTangent p h.support.signed hu (rootVec_weight p hr)] at hjac
  have hcast1 : (Lattice.pair (-r) (signedCoroot d u) : K) = 1 := by
    rcases hodd with ⟨k, hk⟩
    rw [neg_pair, hk, Int.cast_neg, CharTwo.neg_eq]
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  rw [hcast1, one_smul] at hjac
  exact rootVec_ne p h hr hjac.symm

/-- **Unconditional Bracket 2 (`a ⊥ b`, `a + b ∈ Φ` ⇒ `[E_{-a}, E_{-(b-a)}] ≠ 0`)**:
also establishes `b - a ∈ Φ`, `|a|^2 = |b|^2`, and `b - 2a ∉ Φ`. -/
theorem bracketCoeff_ne_zero_of_perp_sum_mem (p : d.RootGroups) (h : p.RootSpaces)
    (hd : d.NoDouble) {a b : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hab : a + b ∈ d.signedRoots) (hperp : Lattice.pair a (signedCoroot d b) = 0) :
    b - a ∈ d.signedRoots ∧
    d.metric a a = d.metric b b ∧
    bracketCoeff p h a (b - a) ≠ 0 := by
  have hs := h.support.signed
  have hba0 : Lattice.pair b (signedCoroot d a) = 0 := (pair_zero_iff_signed hs ha hb).mp hperp
  have hmet_ab : d.metric a b = 0 := by
    have hm := metric_pair_signed hs hb a
    rw [hperp, zero_mul] at hm; omega
  have hma := signedRoot_metric_pos ha
  have hmb := signedRoot_metric_pos hb
  have hmab := signedRoot_metric_pos hab
  -- `s_a(a + b) = b - a ∈ Φ`.
  have hba_mem : b - a ∈ d.signedRoots := by
    have href := signedReflection_mem_signedRoots hs ha hab
    have hpair : Lattice.pair (a + b) (signedCoroot d a) = 2 := by
      rw [add_pair, pair_signedCoroot_self hs ha, hba0, add_zero]
    rw [signedReflection_apply, hpair] at href
    have heq : a + b - (2 : ℤ) • a = b - a := by rw [two_zsmul]; abel
    rwa [heq] at href
  -- Compute `⟨a, (a+b)^∨⟩ = 1` and `⟨b, (a+b)^∨⟩ = 1`, hence `|a|^2 = |b|^2`.
  have hm_sum : d.metric (a + b) (a + b) = d.metric a a + d.metric b b := by
    rw [d.index_metric_add, metric_add_right, metric_add_right, d.metric_symm b a, hmet_ab]
    omega
  have hpa_pos : 0 < Lattice.pair a (signedCoroot d (a + b)) := by
    have hm := metric_pair_signed hs hab a
    rw [hm_sum, metric_add_right, hmet_ab, add_zero] at hm
    nlinarith
  have hpb_pos : 0 < Lattice.pair b (signedCoroot d (a + b)) := by
    have hm := metric_pair_signed hs hab b
    rw [hm_sum, metric_add_right, d.metric_symm b a, hmet_ab, zero_add] at hm
    nlinarith
  have hsum2 : Lattice.pair a (signedCoroot d (a + b)) +
      Lattice.pair b (signedCoroot d (a + b)) = 2 := by
    rw [← add_pair, pair_signedCoroot_self hs hab]
  have hpa1 : Lattice.pair a (signedCoroot d (a + b)) = 1 := by omega
  have hpb1 : Lattice.pair b (signedCoroot d (a + b)) = 1 := by omega
  have hmet_eq : d.metric a a = d.metric b b := by
    have hm1 := metric_pair_signed hs hab a
    have hm2 := metric_pair_signed hs hab b
    rw [hpa1, one_mul, hm_sum, metric_add_right, hmet_ab, add_zero] at hm1
    rw [hpb1, one_mul, hm_sum, metric_add_right, d.metric_symm b a, hmet_ab, zero_add] at hm2
    omega
  -- Check `⟨a, (b-a)^∨⟩ = -1` (odd) and `a - (b-a) = 2a - b ∉ Φ`.
  have hm_diff : d.metric (b - a) (b - a) = 2 * d.metric a a := by
    rw [d.metric_sub, metric_sub_right, metric_sub_right, d.metric_symm b a, hmet_ab, hmet_eq]
    omega
  have hpair_a_ba : Lattice.pair a (signedCoroot d (b - a)) = -1 := by
    have hm := metric_pair_signed hs hba_mem a
    rw [hm_diff, metric_sub_right, hmet_ab, zero_sub] at hm
    nlinarith
  have hsub_not : a - (b - a) ∉ d.signedRoots := by
    intro hmem
    have hbd := abs_pair_le_three hs hd hmem ha
    have h4 : Lattice.pair (a - (b - a)) (signedCoroot d a) = 4 := by
      have heq : a - (b - a) = (2 : ℤ) • a - b := by rw [two_zsmul]; abel
      rw [heq, sub_pair, smul_pair, pair_signedCoroot_self hs ha, hba0]
      ring
    omega
  have hne : a ≠ b - a := by
    intro he
    have := congrArg (fun x => Lattice.pair x (signedCoroot d a)) he
    rw [pair_signedCoroot_self hs ha, sub_pair, hba0, pair_signedCoroot_self hs ha] at this
    omega
  have hadd_eq : a + (b - a) = b := add_sub_cancel a b
  have hadd_mem : a + (b - a) ∈ d.signedRoots := by rwa [hadd_eq]
  have hbr : bracketCoeff p h a (b - a) ≠ 0 :=
    bracketCoeff_ne_zero_of_sub_not_mem_and_odd p h ha hba_mem hadd_mem hsub_not hne
      ⟨-1, by omega⟩
  exact ⟨hba_mem, hmet_eq, hbr⟩

/-- **Unconditional Bracket 1 (`a ⊥ b`, `a + b ∈ Φ` ⇒ `[E_{-a}, E_{-b}] = 0`)**:
immediate from Bracket 2 and `(ad E_{-a})^2 = 0` (since `E_{-a}^{[2]} = 0`). -/
theorem bracketCoeff_eq_zero_of_perp_sum_mem (p : d.RootGroups) (h : p.RootSpaces)
    (hd : d.NoDouble) {a b : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hab : a + b ∈ d.signedRoots) (hperp : Lattice.pair a (signedCoroot d b) = 0) :
    bracketCoeff p h a b = 0 := by
  obtain ⟨hba_mem, _, hbr_ne⟩ := bracketCoeff_ne_zero_of_perp_sum_mem p h hd ha hb hab hperp
  have hadd_eq : a + (b - a) = b := add_sub_cancel a b
  have hadd_mem : a + (b - a) ∈ d.signedRoots := by rwa [hadd_eq]
  have had_ba := ad_rootVec_eq_bracketCoeff p h ha hba_mem hadd_mem
  have haux : rootVec p (a + (b - a)) hadd_mem = rootVec p b hb := by
    have aux : ∀ (x : F.P) (hx : x ∈ d.signedRoots), x = b → rootVec p x hx = rootVec p b hb := by
      rintro _ _ rfl; rfl
    exact aux (a + (b - a)) hadd_mem hadd_eq
  rw [haux] at had_ba
  have hsq0 : G.model.squareMap (rootVec p a ha) = 0 := by
    rw [G.model_rsq]; exact rootVec_rsq p h ha
  have had2 : G.model.ad (rootVec p a ha) (G.model.ad (rootVec p a ha) (rootVec p (b - a) hba_mem)) = 0 :=
    G.model.ad_sq _ hsq0 _
  rw [had_ba, map_smul, ad_rootVec_eq_bracketCoeff p h ha hb hab, smul_smul] at had2
  have hprod0 := (smul_eq_zero.mp had2).resolve_right (rootVec_ne p h hab)
  exact (mul_eq_zero.mp hprod0).resolve_left hbr_ne

/-- **Paragraph 5 root-system bridge and Bracket 3 (100% unconditional)**:
for any two distinct unordered pairs `s(a, b) ≠ s(c, d')` in `mixedPairs S (2 • lam)`
(`2 • lam ≠ 0`, `2 • lam ∉ Φ`), there exists an orientation `(a₁, b₁)` of `{a, b}` and
`(c₁, d₁)` of `{c, d'}` (or swapped between the two pairs) with `u = a₁ - c₁ = d₁ - b₁ ∈ Φ^+`,
`u ⊥ λ`, `c₁ - u ∉ Φ`, `b₁ - u ∉ Φ`, `bracketCoeff p h c₁ u ≠ 0`, and `bracketCoeff p h b₁ u ≠ 0`. -/
theorem distinct_pairs_bridge (p : d.RootGroups) (h : p.RootSpaces) (hd : d.NoDouble)
    {a b c d' lam : F.P}
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hd' : d' ∈ d.signedRoots)
    (hab_ne : a ≠ b) (hcd_ne : c ≠ d')
    (hab_sum : a + b = 2 • lam) (hcd_sum : c + d' = 2 • lam)
    (h2ne : 2 • lam ≠ 0)
    (hdiff : ¬((a = c ∧ b = d') ∨ (a = d' ∧ b = c))) :
    ∃ (a₁ b₁ c₁ d₁ u : F.P),
      (((a₁ = a ∧ b₁ = b) ∨ (a₁ = b ∧ b₁ = a)) ∧ ((c₁ = c ∧ d₁ = d') ∨ (c₁ = d' ∧ d₁ = c)) ∨
       ((a₁ = c ∧ b₁ = d') ∨ (a₁ = d' ∧ b₁ = c)) ∧ ((c₁ = a ∧ d₁ = b) ∨ (c₁ = b ∧ d₁ = a))) ∧
      u ∈ d.roots ∧
      a₁ = c₁ + u ∧ d₁ = b₁ + u ∧
      Lattice.pair lam (signedCoroot d u) = 0 ∧
      c₁ - u ∉ d.signedRoots ∧ b₁ - u ∉ d.signedRoots ∧
      c₁ ≠ u ∧ b₁ ≠ u ∧
      bracketCoeff p h c₁ u ≠ 0 ∧ bracketCoeff p h b₁ u ≠ 0 := by
  have hs := h.support.signed
  -- Helper proving the claim once `a` has maximal squared length among `{a, b, c, d'}`.
  have go : ∀ (a₀ b₀ c₀ d₀ : F.P),
      a₀ ∈ d.signedRoots → b₀ ∈ d.signedRoots → c₀ ∈ d.signedRoots → d₀ ∈ d.signedRoots →
      a₀ ≠ b₀ → c₀ ≠ d₀ →
      a₀ + b₀ = 2 • lam → c₀ + d₀ = 2 • lam →
      ¬((a₀ = c₀ ∧ b₀ = d₀) ∨ (a₀ = d₀ ∧ b₀ = c₀)) →
      d.metric b₀ b₀ ≤ d.metric a₀ a₀ →
      d.metric c₀ c₀ ≤ d.metric a₀ a₀ →
      d.metric d₀ d₀ ≤ d.metric a₀ a₀ →
      ∃ (a₁ b₁ c₁ d₁ u : F.P),
        (((a₁ = a₀ ∧ b₁ = b₀) ∨ (a₁ = b₀ ∧ b₁ = a₀)) ∧ ((c₁ = c₀ ∧ d₁ = d₀) ∨ (c₁ = d₀ ∧ d₁ = c₀)) ∨
         ((a₁ = c₀ ∧ b₁ = d₀) ∨ (a₁ = d₀ ∧ b₁ = c₀)) ∧ ((c₁ = a₀ ∧ d₁ = b₀) ∨ (c₁ = b₀ ∧ d₁ = a₀))) ∧
        u ∈ d.roots ∧
        a₁ = c₁ + u ∧ d₁ = b₁ + u ∧
        Lattice.pair lam (signedCoroot d u) = 0 ∧
        c₁ - u ∉ d.signedRoots ∧ b₁ - u ∉ d.signedRoots ∧
        c₁ ≠ u ∧ b₁ ≠ u ∧
        bracketCoeff p h c₁ u ≠ 0 ∧ bracketCoeff p h b₁ u ≠ 0 := by
    intro a₀ b₀ c₀ d₀ ha₀ hb₀ hc₀ hd₀ hab₀ hcd₀ hsab hscd hneq hba_le hca_le hda_le
    obtain ⟨_, _, hla₀, _, hmet_ab₀⟩ :=
      pair_eq_zero_of_add_eq_two_mul hs hd ha₀ hb₀ hab₀ hsab h2ne
    obtain ⟨_, _, hlc₀, hld₀, hmet_cd₀⟩ :=
      pair_eq_zero_of_add_eq_two_mul hs hd hc₀ hd₀ hcd₀ hscd h2ne
    have hma := signedRoot_metric_pos ha₀
    have hmb := signedRoot_metric_pos hb₀
    have hmc := signedRoot_metric_pos hc₀
    have hmd := signedRoot_metric_pos hd₀
    -- Show `c₀ ≠ ±a₀` and `d₀ ≠ ±a₀`.
    have hca_ne : c₀ ≠ a₀ := fun he => hneq (Or.inl ⟨he.symm, by
      have h1 : a₀ + b₀ = c₀ + d₀ := hsab.trans hscd.symm
      rw [he] at h1; exact add_left_cancel h1⟩)
    have hda_ne : d₀ ≠ a₀ := fun he => hneq (Or.inr ⟨he.symm, by
      have h1 : a₀ + b₀ = c₀ + d₀ := hsab.trans hscd.symm
      rw [he, add_comm c₀ a₀] at h1; exact add_left_cancel h1⟩)
    have hca_neg : c₀ ≠ -a₀ := fun he => by
      have h1 : d₀ = 2 • lam + a₀ := by
        have := congrArg (· + a₀) hscd
        rw [he] at this; abel_nf at this ⊢; exact this
      have h4 : Lattice.pair d₀ (signedCoroot d a₀) = 4 := by
        rw [h1, add_pair, two_smul, add_pair, hla₀, pair_signedCoroot_self hs ha₀]; norm_num
      have hbd := abs_pair_le_three hs hd hd₀ ha₀
      omega
    have hda_neg : d₀ ≠ -a₀ := fun he => by
      have h1 : c₀ = 2 • lam + a₀ := by
        have := congrArg (· + a₀) hscd
        rw [he] at this; abel_nf at this ⊢; exact this
      have h4 : Lattice.pair c₀ (signedCoroot d a₀) = 4 := by
        rw [h1, add_pair, two_smul, add_pair, hla₀, pair_signedCoroot_self hs ha₀]; norm_num
      have hbd := abs_pair_le_three hs hd hc₀ ha₀
      omega
    -- Show `⟨c₀, a₀^∨⟩ ≤ 1` and `⟨d₀, a₀^∨⟩ ≤ 1`, hence both equal `1`.
    have hle1 : ∀ r : F.P, r ∈ d.signedRoots → r ≠ a₀ → r ≠ -a₀ →
        d.metric r r ≤ d.metric a₀ a₀ → Lattice.pair r (signedCoroot d a₀) ≤ 1 := by
      intro r hr hne1 hne2 hle
      have hbd := pair_mul_pair_bounds hs hd hr ha₀ hne1 hne2
      have hmr := signedRoot_metric_pos hr
      have hm1 := metric_pair_signed hs ha₀ r
      have hm2 := metric_pair_signed hs hr a₀
      rw [d.metric_symm a₀ r] at hm2
      have hsq : (Lattice.pair r (signedCoroot d a₀)) ^ 2 * d.metric a₀ a₀ =
          (Lattice.pair r (signedCoroot d a₀) * Lattice.pair a₀ (signedCoroot d r)) * d.metric r r := by
        have heq : Lattice.pair r (signedCoroot d a₀) * d.metric a₀ a₀ =
            Lattice.pair a₀ (signedCoroot d r) * d.metric r r := hm1.trans hm2.symm
        calc (Lattice.pair r (signedCoroot d a₀)) ^ 2 * d.metric a₀ a₀
            = Lattice.pair r (signedCoroot d a₀) * (Lattice.pair r (signedCoroot d a₀) * d.metric a₀ a₀) := by ring
          _ = Lattice.pair r (signedCoroot d a₀) * (Lattice.pair a₀ (signedCoroot d r) * d.metric r r) := by rw [heq]
          _ = (Lattice.pair r (signedCoroot d a₀) * Lattice.pair a₀ (signedCoroot d r)) * d.metric r r := by ring
      have h3 : (Lattice.pair r (signedCoroot d a₀)) ^ 2 * d.metric a₀ a₀ ≤ 3 * d.metric a₀ a₀ := by
        calc _ = (Lattice.pair r (signedCoroot d a₀) * Lattice.pair a₀ (signedCoroot d r)) * d.metric r r := hsq
          _ ≤ 3 * d.metric r r := mul_le_mul_of_nonneg_right hbd.2 hmr.le
          _ ≤ 3 * d.metric a₀ a₀ := mul_le_mul_of_nonneg_left hle (by decide)
      have hsq3 : (Lattice.pair r (signedCoroot d a₀)) ^ 2 ≤ 3 :=
        le_of_mul_le_mul_right h3 hma
      nlinarith
    have hpc_le := hle1 c₀ hc₀ hca_ne hca_neg hca_le
    have hpd_le := hle1 d₀ hd₀ hda_ne hda_neg hda_le
    have hpcd_sum : Lattice.pair c₀ (signedCoroot d a₀) + Lattice.pair d₀ (signedCoroot d a₀) = 2 := by
      rw [← add_pair, hscd, two_smul, add_pair, hla₀]; norm_num
    have hpc1 : Lattice.pair c₀ (signedCoroot d a₀) = 1 := by omega
    have hpd1 : Lattice.pair d₀ (signedCoroot d a₀) = 1 := by omega
    -- Squared-length sum equality `|c₀|^2 + |d₀|^2 = |a₀|^2 + |b₀|^2`.
    have hsum_len : d.metric c₀ c₀ + d.metric d₀ d₀ = d.metric a₀ a₀ + d.metric b₀ b₀ := by
      have h1 : d.metric (a₀ + b₀) (a₀ + b₀) = d.metric a₀ a₀ + d.metric b₀ b₀ := by
        rw [d.index_metric_add, metric_add_right, metric_add_right, d.metric_symm b₀ a₀, hmet_ab₀]; omega
      have h2 : d.metric (c₀ + d₀) (c₀ + d₀) = d.metric c₀ c₀ + d.metric d₀ d₀ := by
        rw [d.index_metric_add, metric_add_right, metric_add_right, d.metric_symm d₀ c₀, hmet_cd₀]; omega
      rw [← h1, ← h2, hsab, hscd]
    -- One of `c₀, d₀` has squared length equal to `|a₀|^2`.
    have hlen_eq : d.metric c₀ c₀ = d.metric a₀ a₀ ∨ d.metric d₀ d₀ = d.metric a₀ a₀ := by
      by_contra hboth
      push Not at hboth
      have hclt : d.metric c₀ c₀ < d.metric a₀ a₀ := lt_of_le_of_ne hca_le hboth.1
      have hdlt : d.metric d₀ d₀ < d.metric a₀ a₀ := lt_of_le_of_ne hda_le hboth.2
      have h2c : 2 * d.metric c₀ c₀ ≤ d.metric a₀ a₀ := by
        have hm1 := metric_pair_signed hs ha₀ c₀
        have hm2 := metric_pair_signed hs hc₀ a₀
        rw [hpc1, one_mul] at hm1
        rw [d.metric_symm a₀ c₀] at hm2
        have hpa_c : 2 ≤ Lattice.pair a₀ (signedCoroot d c₀) := by nlinarith
        nlinarith
      have h2d : 2 * d.metric d₀ d₀ ≤ d.metric a₀ a₀ := by
        have hm1 := metric_pair_signed hs ha₀ d₀
        have hm2 := metric_pair_signed hs hd₀ a₀
        rw [hpd1, one_mul] at hm1
        rw [d.metric_symm a₀ d₀] at hm2
        have hpa_d : 2 ≤ Lattice.pair a₀ (signedCoroot d d₀) := by nlinarith
        nlinarith
      omega
    -- Finish once `(c', d')` is chosen from `{(c₀, d₀), (d₀, c₀)}` with `|c'|^2 = |a₀|^2`.
    have finish : ∀ (c' d'' : F.P),
        ((c' = c₀ ∧ d'' = d₀) ∨ (c' = d₀ ∧ d'' = c₀)) →
        c' ∈ d.signedRoots → d'' ∈ d.signedRoots →
        c' + d'' = 2 • lam →
        Lattice.pair c' (signedCoroot d a₀) = 1 →
        d.metric c' c' = d.metric a₀ a₀ →
        ∃ (a₁ b₁ c₁ d₁ u : F.P),
          (((a₁ = a₀ ∧ b₁ = b₀) ∨ (a₁ = b₀ ∧ b₁ = a₀)) ∧ ((c₁ = c₀ ∧ d₁ = d₀) ∨ (c₁ = d₀ ∧ d₁ = c₀)) ∨
           ((a₁ = c₀ ∧ b₁ = d₀) ∨ (a₁ = d₀ ∧ b₁ = c₀)) ∧ ((c₁ = a₀ ∧ d₁ = b₀) ∨ (c₁ = b₀ ∧ d₁ = a₀))) ∧
          u ∈ d.roots ∧
          a₁ = c₁ + u ∧ d₁ = b₁ + u ∧
          Lattice.pair lam (signedCoroot d u) = 0 ∧
          c₁ - u ∉ d.signedRoots ∧ b₁ - u ∉ d.signedRoots ∧
          c₁ ≠ u ∧ b₁ ≠ u ∧
          bracketCoeff p h c₁ u ≠ 0 ∧ bracketCoeff p h b₁ u ≠ 0 := by
      intro c' d'' hcd_or hc' hd'' hscd' hpc'1 hmc'_eq
      have hpa_c' : Lattice.pair a₀ (signedCoroot d c') = 1 := by
        have hm1 := metric_pair_signed hs ha₀ c'
        have hm2 := metric_pair_signed hs hc' a₀
        rw [hpc'1, one_mul] at hm1
        rw [d.metric_symm a₀ c', hmc'_eq] at hm2
        nlinarith
      let u0 : F.P := a₀ - c'
      have hu0_mem : u0 ∈ d.signedRoots := by
        have href := signedReflection_mem_signedRoots hs hc' ha₀
        rwa [signedReflection_apply, hpa_c', one_smul] at href
      have hu0_db : d'' - b₀ = u0 := by
        have h1 : a₀ + b₀ = c' + d'' := hsab.trans hscd'.symm
        change d'' - b₀ = a₀ - c'
        have := congrArg (fun x => x - b₀ - c') h1
        abel_nf at this ⊢; exact this.symm
      -- Common helper given an oriented triple `(A, B, C, D, U)` with `U = A - C = D - B ∈ Φ^+`,
      -- `|A| = |C| = |U|`, `A + B = C + D = 2λ`, `A ⊥ B`, `C ⊥ D`, `⟨C, A^∨⟩ = 1`.
      have orient : ∀ (A B C D U : F.P),
          A ∈ d.signedRoots → B ∈ d.signedRoots → C ∈ d.signedRoots → D ∈ d.signedRoots →
          U ∈ d.roots →
          A + B = 2 • lam → C + D = 2 • lam →
          A = C + U → D = B + U →
          d.metric A A = d.metric C C →
          Lattice.pair C (signedCoroot d A) = 1 →
          Lattice.pair A (signedCoroot d B) = 0 →
          Lattice.pair C (signedCoroot d D) = 0 →
          Lattice.pair lam (signedCoroot d U) = 0 ∧
          C - U ∉ d.signedRoots ∧ B - U ∉ d.signedRoots ∧
          C ≠ U ∧ B ≠ U ∧
          bracketCoeff p h C U ≠ 0 ∧ bracketCoeff p h B U ≠ 0 := by
        intro A B C D U hA hB hC hD hU hsAB hsCD hACU hDBU hmAC hpCA hAB0 hCD0
        have hUs : U ∈ d.signedRoots := (d.mem_signedRoots U).mpr (Or.inl hU)
        have hmA := signedRoot_metric_pos hA
        have hmB := signedRoot_metric_pos hB
        have hmC := signedRoot_metric_pos hC
        have hmU := signedRoot_metric_pos hUs
        have hmCA : 2 * d.metric C A = d.metric A A := by
          have := metric_pair_signed hs hA C; rw [hpCA, one_mul] at this; exact this.symm
        have hmAB : d.metric A B = 0 := by
          have := metric_pair_signed hs hB A; rw [hAB0, zero_mul] at this; omega
        have hmCD : d.metric C D = 0 := by
          have := metric_pair_signed hs hD C; rw [hCD0, zero_mul] at this; omega
        have hU_eq : U = A - C := by rw [hACU]; abel
        have hmUU : d.metric U U = d.metric C C := by
          rw [hU_eq, d.metric_sub, metric_sub_right, metric_sub_right, d.metric_symm A C]
          omega
        have hm2lA : 2 * d.metric lam A = d.metric A A := by
          have h1 : d.metric (2 • lam) A = d.metric (A + B) A := by rw [hsAB]
          rw [two_smul, d.index_metric_add, d.index_metric_add, d.metric_symm B A, hmAB, add_zero] at h1
          omega
        have hm2lC : 2 * d.metric lam C = d.metric C C := by
          have h1 : d.metric (2 • lam) C = d.metric (C + D) C := by rw [hsCD]
          rw [two_smul, d.index_metric_add, d.index_metric_add, d.metric_symm D C, hmCD, add_zero] at h1
          omega
        have hm2lB : 2 * d.metric lam B = d.metric B B := by
          have h1 : d.metric (2 • lam) B = d.metric (A + B) B := by rw [hsAB]
          rw [two_smul, d.index_metric_add, d.index_metric_add, hmAB, zero_add] at h1
          omega
        have hm_lU : d.metric lam U = 0 := by
          rw [hU_eq, metric_sub_right]; omega
        have hplU : Lattice.pair lam (signedCoroot d U) = 0 := by
          have hm := metric_pair_signed hs hUs lam
          rw [hm_lU, mul_zero] at hm
          exact (mul_eq_zero.mp hm).resolve_right hmU.ne'
        have hmCU : 2 * d.metric C U = -d.metric U U := by
          conv_lhs => rw [hU_eq, metric_sub_right, mul_sub]
          omega
        have hmBU : 2 * d.metric B U = -d.metric U U := by
          have hmBC : 2 * d.metric B C = d.metric C C := by
            have h1 : d.metric (A + B) C = d.metric (2 • lam) C := by rw [hsAB]
            rw [d.index_metric_add, d.metric_symm A C, two_smul, d.index_metric_add] at h1
            omega
          conv_lhs => rw [hU_eq, metric_sub_right, d.metric_symm B A, hmAB, mul_sub]
          omega
        have hpCU : Lattice.pair C (signedCoroot d U) = -1 := by
          have hm := metric_pair_signed hs hUs C
          rw [hmCU] at hm; nlinarith
        have hpBU : Lattice.pair B (signedCoroot d U) = -1 := by
          have hm := metric_pair_signed hs hUs B
          rw [hmBU] at hm; nlinarith
        have hnot_sub : ∀ r : F.P, r ∈ d.signedRoots →
            2 * d.metric lam r = d.metric r r → 2 * d.metric r U = -d.metric U U →
            r - U ∉ d.signedRoots := by
          intro r hr hlr hru hmem
          have hmr := signedRoot_metric_pos hr
          have hmw : d.metric (r - U) (r - U) = d.metric r r + 2 * d.metric U U := by
            rw [d.metric_sub, metric_sub_right, metric_sub_right, d.metric_symm U r]
            omega
          have hmlw : 2 * d.metric lam (r - U) = d.metric r r := by
            rw [metric_sub_right, hm_lU, sub_zero]; exact hlr
          have hmp := metric_pair_signed hs hmem lam
          rw [hmlw, hmw] at hmp
          -- `⟨λ, (r-U)^∨⟩ * (|r|^2 + 2|U|^2) = |r|^2`, impossible since `0 < |r|^2 < |r|^2 + 2|U|^2`.
          have hpos_k : 0 < Lattice.pair lam (signedCoroot d (r - U)) := by nlinarith
          have hge1 : 1 ≤ Lattice.pair lam (signedCoroot d (r - U)) := by omega
          nlinarith
        have hC_sub : C - U ∉ d.signedRoots := hnot_sub C hC hm2lC hmCU
        have hB_sub : B - U ∉ d.signedRoots := hnot_sub B hB hm2lB hmBU
        have hCU_ne : C ≠ U := fun he => by rw [he, hm_lU] at hm2lC; omega
        have hBU_ne : B ≠ U := fun he => by rw [he, hm_lU] at hm2lB; omega
        have hbrC : bracketCoeff p h C U ≠ 0 :=
          bracketCoeff_ne_zero_of_sub_not_mem_and_odd p h hC hUs (hACU ▸ hA) hC_sub hCU_ne
            ⟨-1, by omega⟩
        have hbrB : bracketCoeff p h B U ≠ 0 :=
          bracketCoeff_ne_zero_of_sub_not_mem_and_odd p h hB hUs (hDBU ▸ hD) hB_sub hBU_ne
            ⟨-1, by omega⟩
        exact ⟨hplU, hC_sub, hB_sub, hCU_ne, hBU_ne, hbrC, hbrB⟩
      have hAB0 : Lattice.pair a₀ (signedCoroot d b₀) = 0 :=
        (pair_eq_zero_of_add_eq_two_mul hs hd ha₀ hb₀ hab₀ hsab h2ne).1
      have hCD0 : Lattice.pair c' (signedCoroot d d'') = 0 := by
        have hne' : c' ≠ d'' := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcd₀; exact hcd₀.symm
        exact (pair_eq_zero_of_add_eq_two_mul hs hd hc' hd'' hne' hscd' h2ne).1
      rcases (d.mem_signedRoots u0).mp hu0_mem with hu_pos | hu_neg
      · obtain ⟨hplU, hCs, hBs, hCne, hBne, hbrC, hbrB⟩ :=
          orient a₀ b₀ c' d'' u0 ha₀ hb₀ hc' hd'' hu_pos hsab hscd'
            (by change a₀ = c' + (a₀ - c'); abel)
            (by rw [← hu0_db]; abel) hmc'_eq.symm hpc'1 hAB0 hCD0
        exact ⟨a₀, b₀, c', d'', u0, Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hcd_or⟩,
          hu_pos, by change a₀ = c' + (a₀ - c'); abel, by rw [← hu0_db]; abel,
          hplU, hCs, hBs, hCne, hBne, hbrC, hbrB⟩
      · -- `-u0 = c' - a₀ = b₀ - d'' ∈ d.roots`: swap `(a₀, b₀)` with `(c', d'')`!
        obtain ⟨hplU, hAs, hDs, hAne, hDne, hbrA, hbrD⟩ :=
          orient c' d'' a₀ b₀ (-u0) hc' hd'' ha₀ hb₀ hu_neg hscd' hsab
            (by change c' = a₀ + -(a₀ - c'); abel)
            (by rw [← hu0_db]; abel) hmc'_eq hpa_c' hCD0 hAB0
        exact ⟨c', d'', a₀, b₀, -u0, Or.inr ⟨hcd_or, Or.inl ⟨rfl, rfl⟩⟩,
          hu_neg, by change c' = a₀ + -(a₀ - c'); abel, by rw [← hu0_db]; abel,
          hplU, hAs, hDs, hAne, hDne, hbrA, hbrD⟩
    rcases hlen_eq with hceq | hdeq
    · exact finish c₀ d₀ (Or.inl ⟨rfl, rfl⟩) hc₀ hd₀ hscd hpc1 hceq
    · exact finish d₀ c₀ (Or.inr ⟨rfl, rfl⟩) hd₀ hc₀ (by rw [add_comm]; exact hscd) hpd1 hdeq
  -- Choose the maximal squared-length element among `{a, b, c, d'}` and call `go`.
  by_cases hab_max : d.metric b b ≤ d.metric a a
  · by_cases hcd_max : d.metric d' d' ≤ d.metric c c
    · by_cases hac_max : d.metric c c ≤ d.metric a a
      · exact go a b c d' ha hb hc hd' hab_ne hcd_ne hab_sum hcd_sum hdiff
          hab_max hac_max (hcd_max.trans hac_max)
      · have hca : d.metric a a ≤ d.metric c c := by omega
        obtain ⟨a₁, b₁, c₁, d₁, u, hor, hrest⟩ :=
          go c d' a b hc hd' ha hb hcd_ne hab_ne hcd_sum hab_sum
            (fun h' => hdiff (h'.imp (fun ⟨e1, e2⟩ => ⟨e1.symm, e2.symm⟩) (fun ⟨e1, e2⟩ => ⟨e2.symm, e1.symm⟩)))
            hcd_max hca (hab_max.trans hca)
        exact ⟨a₁, b₁, c₁, d₁, u, hor.symm, hrest⟩
    · have hcd_le : d.metric c c ≤ d.metric d' d' := by omega
      by_cases had_max : d.metric d' d' ≤ d.metric a a
      · obtain ⟨a₁, b₁, c₁, d₁, u, hor, hrest⟩ :=
          go a b d' c ha hb hd' hc hab_ne hcd_ne.symm hab_sum (by rw [add_comm]; exact hcd_sum)
            (fun h' => hdiff h'.symm) hab_max had_max (hcd_le.trans had_max)
        refine ⟨a₁, b₁, c₁, d₁, u, ?_, hrest⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2.symm⟩
        · exact Or.inr ⟨h1.symm, h2⟩
      · have hda : d.metric a a ≤ d.metric d' d' := by omega
        obtain ⟨a₁, b₁, c₁, d₁, u, hor, hrest⟩ :=
          go d' c a b hd' hc ha hb hcd_ne.symm hab_ne (by rw [add_comm]; exact hcd_sum) hab_sum
            (fun h' => hdiff (h'.symm.imp (fun ⟨e1, e2⟩ => ⟨e2.symm, e1.symm⟩) (fun ⟨e1, e2⟩ => ⟨e1.symm, e2.symm⟩)))
            hcd_le hda (hab_max.trans hda)
        refine ⟨a₁, b₁, c₁, d₁, u, ?_, hrest⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1.symm, h2⟩
        · exact Or.inl ⟨h1, h2.symm⟩
  · have hba_le : d.metric a a ≤ d.metric b b := by omega
    by_cases hcd_max : d.metric d' d' ≤ d.metric c c
    · by_cases hbc_max : d.metric c c ≤ d.metric b b
      · obtain ⟨a₁, b₁, c₁, d₁, u, hor, hrest⟩ :=
          go b a c d' hb ha hc hd' hab_ne.symm hcd_ne (by rw [add_comm]; exact hab_sum) hcd_sum
            (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact hdiff (Or.inr ⟨h2, h1⟩); exact hdiff (Or.inl ⟨h2, h1⟩))
            hba_le hbc_max (hcd_max.trans hbc_max)
        refine ⟨a₁, b₁, c₁, d₁, u, ?_, hrest⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2⟩
        · exact Or.inr ⟨h1, h2.symm⟩
      · have hcb : d.metric b b ≤ d.metric c c := by omega
        obtain ⟨a₁, b₁, c₁, d₁, u, hor, hrest⟩ :=
          go c d' b a hc hd' hb ha hcd_ne hab_ne.symm hcd_sum (by rw [add_comm]; exact hab_sum)
            (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact hdiff (Or.inr ⟨h2.symm, h1.symm⟩); exact hdiff (Or.inl ⟨h1.symm, h2.symm⟩))
            hcd_max hcb (hba_le.trans hcb)
        refine ⟨a₁, b₁, c₁, d₁, u, ?_, hrest⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2.symm⟩
        · exact Or.inl ⟨h1.symm, h2⟩
    · have hcd_le : d.metric c c ≤ d.metric d' d' := by omega
      by_cases hbd_max : d.metric d' d' ≤ d.metric b b
      · obtain ⟨a₁, b₁, c₁, d₁, u, hor, hrest⟩ :=
          go b a d' c hb ha hd' hc hab_ne.symm hcd_ne.symm (by rw [add_comm]; exact hab_sum)
            (by rw [add_comm]; exact hcd_sum)
            (fun h' => hdiff (h'.imp (fun ⟨e1, e2⟩ => ⟨e2, e1⟩) (fun ⟨e1, e2⟩ => ⟨e2, e1⟩)))
            hba_le hbd_max (hcd_le.trans hbd_max)
        refine ⟨a₁, b₁, c₁, d₁, u, ?_, hrest⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h1.symm, h2.symm⟩
      · have hdb : d.metric b b ≤ d.metric d' d' := by omega
        obtain ⟨a₁, b₁, c₁, d₁, u, hor, hrest⟩ :=
          go d' c b a hd' hc hb ha hcd_ne.symm hab_ne.symm (by rw [add_comm]; exact hcd_sum)
            (by rw [add_comm]; exact hab_sum)
            (fun h' => hdiff (h'.imp (fun ⟨e1, e2⟩ => ⟨e2.symm, e1.symm⟩) (fun ⟨e1, e2⟩ => ⟨e1.symm, e2.symm⟩)))
            hcd_le hdb (hba_le.trans hdb)
        refine ⟨a₁, b₁, c₁, d₁, u, ?_, hrest⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1.symm, h2.symm⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩

end RootGeometryAndBrackets

/-! ### Section 2: Degree-1 Surjectivity and Degree-2 Zero Coboundaries -/

section DegreeOneAndCoboundaries

variable {K A : Type} [Field K] [Infinite K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- For any nonzero even root `2λ ∈ S` (`2λ ≠ 0`), the coordinate `c_{2λ}` is ALWAYS closed
(`d_Q(c_{2λ}) = 0`) in `Q(S)` (and in particular on `Q(Φ)`). -/
theorem subD_cVar_two_mul_eq_zero (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {lam : F.P}
    (h2ne : 2 • lam ≠ 0) (h2l : 2 • lam ∈ S) :
    (subD p h ht hS).d (cVar F S (2 • lam) h2l) = 0 := by
  rw [subD_cVar p h ht hS h2l]
  have htl : toralLin (K := K) F S (2 • lam) = 0 := by
    unfold toralLin
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (Lattice.pair (2 • lam) (toralBasisZ F i) : K) = 0 := by
      rw [two_smul, add_pair, Int.cast_add, twice K]
    rw [h0, map_zero, zero_mul]
  have hmix : ∑ e ∈ mixedPairs S (2 • lam), C (pairBracket p h e) * pairProd F S e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab_ne, hab_sum⟩ := mem_mixedPairs.mp he
      have hab_ne' : a.val ≠ b.val := fun hv => hab_ne (Subtype.ext hv)
      obtain ⟨hperp, _, _, _, _⟩ := pair_eq_zero_of_add_eq_two_mul h.support.signed hd
        (hS.subset a.property) (hS.subset b.property) hab_ne' hab_sum h2ne
      have hbr0 : pairBracket p h s(a, b) = 0 := by
        rw [pairBracket_mk]
        exact bracketCoeff_eq_zero_of_perp_sum_mem p h hd
          (hS.subset a.property) (hS.subset b.property) (hab_sum ▸ hS.subset h2l) hperp
      rw [hbr0, map_zero, zero_mul]
  rw [htl, zero_mul, hmix, add_zero]

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
/-- Characterization of degree-1, weight-`μ` elements (`μ ≠ 0`) of `Q(S)`. -/
theorem eq_C_mul_cVar_of_deg_one {S : Finset F.P} {μ : F.P} (hμ : μ ≠ 0)
    {f : subQ (K := K) F S}
    (hf1 : f ∈ homogeneousSubmodule (SubIndex F S) K 1) (hfw : f ∈ weightPart F S μ) :
    (∀ hμS : μ ∈ S, f = C (f.coeff (Finsupp.single (Sum.inr ⟨μ, hμS⟩) 1)) * cVar F S μ hμS) ∧
    (μ ∉ S → f = 0) := by
  have hmon : ∀ m : SubIndex F S →₀ ℕ, f.coeff m ≠ 0 →
      ∃ hμS : μ ∈ S, m = Finsupp.single (Sum.inr ⟨μ, hμS⟩) 1 := by
    intro m hm
    have hdeg : m.sum (fun _ n => n) = 1 := by rw [← weight_one_eq_sum]; exact hf1 hm
    have hwt : monomialWeight S m = μ := hfw m hm
    obtain ⟨k, hk⟩ : ∃ k, m = Finsupp.single k 1 := by
      have hne0 : m ≠ 0 := fun h0 => by rw [h0, Finsupp.sum_zero_index] at hdeg; exact zero_ne_one hdeg
      obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hne0
      rw [Finsupp.zero_apply] at hk
      have hle : m k ≤ 1 := hdeg ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hk)
      have hmk1 : m k = 1 := by omega
      refine ⟨k, Finsupp.ext fun l => ?_⟩
      by_cases hlk : l = k
      · subst hlk; rw [Finsupp.single_eq_same, hmk1]
      · rw [Finsupp.single_eq_of_ne hlk]
        by_contra hml
        have hsub : ({k, l} : Finset _) ⊆ m.support := by
          intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finsupp.mem_support_iff.mpr hk
          · exact (Finset.mem_singleton.mp hu') ▸ Finsupp.mem_support_iff.mpr hml
        have hsum2 : m k + m l ≤ 1 := by
          rw [← Finset.sum_pair (Ne.symm hlk), ← hdeg]
          exact Finset.sum_le_sum_of_subset hsub
        omega
    cases k with
    | inl i =>
      rw [hk, monomialWeight_single_inl] at hwt
      exact (hμ hwt.symm).elim
    | inr a =>
      rw [hk, monomialWeight_single_inr, Nat.cast_one, one_smul] at hwt
      have hμS : μ ∈ S := hwt ▸ a.property
      refine ⟨hμS, ?_⟩
      rw [hk]; congr 2; exact Subtype.ext hwt
  constructor
  · intro hμS
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases he : m = Finsupp.single (Sum.inr ⟨μ, hμS⟩) 1
    · rw [he, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right (Ne.symm he), mul_zero]
      by_contra hne
      obtain ⟨_, hm⟩ := hmon m hne
      exact he hm
  · intro hnot
    apply MvPolynomial.ext; intro m
    rw [coeff_zero']
    by_contra hne
    obtain ⟨hμS, _⟩ := hmon m hne
    exact hnot hμS

/-- **100% Unconditional Degree-1 Surjectivity (`prop:parabolic`, `q = 1`)**:
for ANY closed root subset `S ⊆ Φ` (in particular EVERY standard parabolic `P_J^-`),
restriction `H^1(Q(Φ)) → H^1(Q(S))` is surjective! -/
theorem resH_surj_degree_one (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) :
    ∀ y ∈ (subD p h ht hS).piece (homogeneousSubmodule (SubIndex F S) K 1),
      ∃ x ∈ (subD p h ht (signedRoots_isClosedRootSet d)).piece
          (homogeneousSubmodule (SubIndex F d.signedRoots) K 1),
        resH p h ht hS (signedRoots_isClosedRootSet d) hS.subset x = y := by
  apply resH_surj_degree_of_weightwise p h ht hS (signedRoots_isClosedRootSet d) hS.subset 1
  intro μ y hy
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [Hqw_one_zero_eq_bot p h ht hS, Submodule.mem_bot] at hy
    subst hy
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  by_cases heven : ∃ lam : F.P, μ = 2 • lam
  · obtain ⟨lam, rfl⟩ := heven
    obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hy
    obtain ⟨hmem, hnot⟩ := eq_C_mul_cVar_of_deg_one hμ0 hz.1 hz.2
    by_cases h2S : 2 • lam ∈ S
    · let c := z.val.coeff (Finsupp.single (Sum.inr ⟨2 • lam, h2S⟩) 1)
      have h2Φ : 2 • lam ∈ d.signedRoots := hS.subset h2S
      let hΦ := signedRoots_isClosedRootSet d
      let zΦ : (subD p h ht hΦ).cycles :=
        ⟨C c * cVar F d.signedRoots (2 • lam) h2Φ, by
          change (subD p h ht hΦ).d _ = 0
          rw [(subD p h ht hΦ).product, show (subD p h ht hΦ).d (C c) = 0 from (subModel p h ht hΦ).der_C c,
            subD_cVar_two_mul_eq_zero p h ht hd hΦ hμ0 h2Φ,
            mul_zero, mul_zero, add_zero]⟩
      refine ⟨(subD p h ht hΦ).cls zΦ,
        (subD p h ht hΦ).mem_piece.mpr ⟨zΦ, ?_, rfl⟩, ?_⟩
      · refine ⟨?_, ?_⟩
        · change (C c * cVar F d.signedRoots (2 • lam) h2Φ).IsHomogeneous 1
          rw [show (1 : ℕ) = 0 + 1 from rfl]
          exact (isHomogeneous_C _ c).mul (isHomogeneous_X K _)
        · change C c * cVar F d.signedRoots (2 • lam) h2Φ ∈ weightPart F d.signedRoots (2 • lam)
          have hmem := weightPart_mul (C_mem_weightPart_zero (F := F) d.signedRoots c)
            (cVar_mem_weightPart (F := F) d.signedRoots h2Φ)
          rwa [zero_add] at hmem
      · change (subD p h ht hS).cls ⟨resQ F hS.subset zΦ.val, _⟩ = (subD p h ht hS).cls z
        refine congrArg (subD p h ht hS).cls (Subtype.ext ?_)
        change resQ F hS.subset (C c * cVar F d.signedRoots (2 • lam) h2Φ) = z.val
        rw [map_mul, C_eq_algebraMap, AlgHom.commutes, ← C_eq_algebraMap,
          resQ_cVar_mem hS.subset h2Φ h2S, ← hmem h2S]
    · have hz0 : z.val = 0 := hnot h2S
      rw [show z = 0 from Subtype.ext hz0, map_zero]
      exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · rw [Hqw_eq_bot_of_not_two_mul p h ht hS 1 heven, Submodule.mem_bot] at hy
    subst hy
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩

/-- `subD.d` increases polynomial degree by `1`: if `f ∈ Q(S)_q`, then `d_Q f ∈ Q(S)_{q+1}`. -/
theorem subD_homogeneous (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {q : ℕ} {f : subQ (K := K) F S}
    (hf : f ∈ homogeneousSubmodule (SubIndex F S) K q) :
    (subD p h ht hS).d f ∈ homogeneousSubmodule (SubIndex F S) K (q + 1) := by
  have hgen (k : SubIndex F S) : ((subD p h ht hS).d (X k)).IsHomogeneous 2 :=
    (subModel p h ht hS).quadratic k
  have hpow (k : SubIndex F S) (n : ℕ) :
      ((X k : subQ (K := K) F S) ^ n).IsHomogeneous n ∧
      (n > 0 → ((subD p h ht hS).d ((X k : subQ (K := K) F S) ^ n)).IsHomogeneous (n + 1)) := by
    induction n with
    | zero =>
      refine ⟨by simpa only [pow_zero] using isHomogeneous_one (SubIndex F S) K, fun h0 => (Nat.not_lt_zero _ h0).elim⟩
    | succ n ih =>
      refine ⟨by simpa only [one_mul] using (isHomogeneous_X K k).pow (n + 1), fun _ => ?_⟩
      rw [pow_succ, (subD p h ht hS).product]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [pow_zero, Derivation.map_one_eq_zero, mul_zero, add_zero, one_mul]
        exact hgen k
      · have h1 : ((X k : subQ (K := K) F S) ^ n * (subD p h ht hS).d (X k)).IsHomogeneous (n + 2) :=
          ih.1.mul (hgen k)
        have h2 : ((X k : subQ (K := K) F S) * (subD p h ht hS).d ((X k) ^ n)).IsHomogeneous (n + 2) := by
          have := (isHomogeneous_X K k).mul (ih.2 hn)
          rwa [show 1 + (n + 1) = n + 2 by omega] at this
        exact h1.add h2
  change ((subD p h ht hS).d f).IsHomogeneous (q + 1)
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : m.sum (fun _ n => n) = q := by rw [← weight_one_eq_sum]; exact hf (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, (subD p h ht hS).product,
    show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _, mul_zero, add_zero]
  suffices ((subD p h ht hS).d (m.prod fun k n => (X k : subQ (K := K) F S) ^ n)).IsHomogeneous (q + 1) by
    simpa only [zero_add] using (isHomogeneous_C (SubIndex F S) (f.coeff m)).mul this
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hm0 : m = 0 := by
      ext k; by_contra hmk
      have hpos : 0 < m.sum (fun _ n => n) := by
        rw [Finsupp.sum]
        exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hmk)
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hmk))
      omega
    rw [hm0, Finsupp.prod_zero_index, Derivation.map_one_eq_zero]
    exact isHomogeneous_zero _ K 1
  · rw [Finsupp.prod]
    suffices ∀ s : Finset (SubIndex F S),
        (∏ k ∈ s, (X k : subQ (K := K) F S) ^ m k).IsHomogeneous (∑ k ∈ s, m k) ∧
        (0 < ∑ k ∈ s, m k →
          ((subD p h ht hS).d (∏ k ∈ s, (X k : subQ (K := K) F S) ^ m k)).IsHomogeneous ((∑ k ∈ s, m k) + 1)) by
      have hthis := (this m.support).2
      have hsum_eq : ∑ k ∈ m.support, m k = q := hdeg
      rw [hsum_eq] at hthis
      exact hthis hq
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa only [Finset.prod_empty, Finset.sum_empty] using isHomogeneous_one _ K,
        fun h0 => by simp at h0⟩
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      refine ⟨(hpow k (m k)).1.mul ih.1, fun hpos => ?_⟩
      rw [(subD p h ht hS).product]
      rcases Nat.eq_zero_or_pos (m k) with hmk0 | hmkpos
      · rw [hmk0, pow_zero, Derivation.map_one_eq_zero, mul_zero, add_zero, one_mul, zero_add]
        exact ih.2 (by omega)
      · rcases Nat.eq_zero_or_pos (∑ j ∈ s, m j) with hs0 | hspos
        · have hall : ∀ j ∈ s, m j = 0 := (Finset.sum_eq_zero_iff.mp hs0)
          have hprod1 : ∏ j ∈ s, (X j : subQ (K := K) F S) ^ m j = 1 :=
            Finset.prod_eq_one fun j hj => by rw [hall j hj, pow_zero]
          rw [hprod1, Derivation.map_one_eq_zero, mul_zero, zero_add, one_mul, hs0, add_zero]
          exact (hpow k (m k)).2 hmkpos
        · have h1 := (hpow k (m k)).1.mul (ih.2 hspos)
          have h2 := ih.1.mul ((hpow k (m k)).2 hmkpos)
          rw [show m k + ((∑ j ∈ s, m j) + 1) = m k + (∑ j ∈ s, m j) + 1 by omega] at h1
          rw [show (∑ j ∈ s, m j) + (m k + 1) = m k + (∑ j ∈ s, m j) + 1 by omega] at h2
          exact h1.add h2

private theorem subD_sum {ι : Type*} (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) {S : Finset F.P} (hS : IsClosedRootSet d S)
    (s : Finset ι) (g : ι → subQ (K := K) F S) :
    (subD p h ht hS).d (∑ i ∈ s, g i) = ∑ i ∈ s, (subD p h ht hS).d (g i) :=
  map_sum (subD p h ht hS).d.toLinearMap g s

/-- Degree-`q` homogeneous component projection on `MvPolynomial ι K`. -/
def homProj {ι : Type*} (q : ℕ) (f : MvPolynomial ι K) : MvPolynomial ι K :=
  MvPolynomial.homogeneousComponent q f

omit [Infinite K] [CharP K 2] in
theorem homProj_mem {ι : Type*} (q : ℕ) (f : MvPolynomial ι K) :
    homProj (K := K) q f ∈ homogeneousSubmodule ι K q :=
  MvPolynomial.homogeneousComponent_isHomogeneous q f

omit [Infinite K] [CharP K 2] in
theorem homProj_eq_self {ι : Type*} {q : ℕ} {f : MvPolynomial ι K}
    (hf : f ∈ homogeneousSubmodule ι K q) : homProj (K := K) q f = f := by
  apply MvPolynomial.ext; intro m
  rw [homProj, MvPolynomial.coeff_homogeneousComponent]
  have hdeg_eq : Finsupp.degree m = (Finsupp.weight 1) m := by
    rw [Finsupp.degree_apply, weight_one_eq_sum]; rfl
  rw [hdeg_eq]
  by_cases hdeg : (Finsupp.weight 1) m = q
  · exact ite_eq_left hdeg
  · rw [ite_eq_right hdeg]; symm; by_contra hne; exact hdeg (hf hne)

omit [Infinite K] [CharP K 2] in
theorem homProj_eq_zero_of_ne {ι : Type*} {p q : ℕ} (hne : p ≠ q) {f : MvPolynomial ι K}
    (hf : f ∈ homogeneousSubmodule ι K p) : homProj (K := K) q f = 0 := by
  apply MvPolynomial.ext; intro m
  rw [homProj, MvPolynomial.coeff_homogeneousComponent, coeff_zero']
  have hdeg_eq : Finsupp.degree m = (Finsupp.weight 1) m := by
    rw [Finsupp.degree_apply, weight_one_eq_sum]; rfl
  rw [hdeg_eq]
  split_ifs with hdeg
  · by_contra hne0; exact hne ((hf hne0).symm.trans hdeg)
  · rfl

theorem subD_homProj (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (q : ℕ) (f : subQ (K := K) F S) :
    homProj (q + 1) ((subD p h ht hS).d f) = (subD p h ht hS).d (homProj q f) := by
  have hsum : f = ∑ i ∈ Finset.range (f.totalDegree + 1), homProj i f :=
    (MvPolynomial.sum_homogeneousComponent f).symm
  conv_lhs => rw [hsum, subD_sum, homProj, map_sum]
  by_cases hq : q ∈ Finset.range (f.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem q hq]
    · exact homProj_eq_self (subD_homogeneous p h ht hS (homProj_mem q f))
    · intro i _ hiq
      exact homProj_eq_zero_of_ne (by omega) (subD_homogeneous p h ht hS (homProj_mem i f))
  · have hq0 : homProj q f = 0 := by
      rw [homProj, MvPolynomial.homogeneousComponent_eq_zero' q f]
      intro m hm
      have hle : m.sum (fun _ n => n) ≤ f.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun m => m.sum fun _ n => n) hm
      have hgt : f.totalDegree < q := by
        have := Finset.mem_range.not.mp hq; omega
      rw [Finsupp.degree_apply]; change m.sum (fun _ n => n) ≠ q; omega
    rw [hq0, map_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiq : i ≠ q := fun he => hq (he ▸ hi)
    exact homProj_eq_zero_of_ne (by omega) (subD_homogeneous p h ht hS (homProj_mem i f))

/-- **Zero degree-2 coboundaries at every nonzero even weight `2λ ≠ 0`**:
if `d_Q w ∈ Q(S)_{2, 2λ}` (`2λ ≠ 0`), then `d_Q w = 0`! -/
theorem coboundary_two_eq_zero_of_two_mul_ne_zero (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {lam : F.P} (h2ne : 2 • lam ≠ 0)
    {w : subQ (K := K) F S}
    (hw : (subD p h ht hS).d w ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam)) :
    (subD p h ht hS).d w = 0 := by
  let w₁ := weightProjQ F S (2 • lam) (homProj 1 w)
  have hw_eq : (subD p h ht hS).d w = (subD p h ht hS).d w₁ := by
    have h1 : homProj 2 ((subD p h ht hS).d w) = (subD p h ht hS).d w := homProj_eq_self hw.1
    have h2 : weightProjQ F S (2 • lam) ((subD p h ht hS).d w) = (subD p h ht hS).d w := by
      apply MvPolynomial.ext; intro m
      rw [coeff_weightProjQ]
      split_ifs with hm
      · rfl
      · symm; by_contra hne; exact hm (hw.2 m hne)
    rw [← h2, ← h1, subD_homProj p h ht hS 1 w, ← weightProjQ_d p h ht hS]
  rw [hw_eq]
  have hw₁_hom : w₁ ∈ homogeneousSubmodule (SubIndex F S) K 1 :=
    weightProjQ_homogeneous S (2 • lam) (homProj_mem 1 w)
  have hw₁_wt : w₁ ∈ weightPart F S (2 • lam) := weightProjQ_mem S (2 • lam) _
  obtain ⟨hmem, hnot⟩ := eq_C_mul_cVar_of_deg_one h2ne hw₁_hom hw₁_wt
  by_cases h2S : 2 • lam ∈ S
  · rw [hmem h2S, (subD p h ht hS).product,
      show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
      subD_cVar_two_mul_eq_zero p h ht hd hS h2ne h2S, mul_zero, mul_zero, add_zero]
  · rw [hnot h2S, map_zero]

/-- Cycles in `Q(S)_{2, 2λ}` (`2λ ≠ 0`) embed injectively into `H^2(Q(S))_{2λ}`:
two cycles represent the same cohomology class IF AND ONLY IF they are equal polynomials! -/
theorem cls_eq_iff_val_eq_of_deg_two_ne_zero (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {lam : F.P} (h2ne : 2 • lam ≠ 0)
    {z₁ z₂ : (subD p h ht hS).cycles}
    (hz₁ : z₁.val ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam))
    (hz₂ : z₂.val ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam)) :
    (subD p h ht hS).cls z₁ = (subD p h ht hS).cls z₂ ↔ z₁.val = z₂.val := by
  constructor
  · intro heq
    rw [(subD p h ht hS).cls_eq_iff] at heq
    obtain ⟨w, hw⟩ := heq
    have hmem : (subD p h ht hS).d w ∈
        homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam) := by
      rw [hw]; exact Submodule.sub_mem _ hz₁ hz₂
    have h0 := coboundary_two_eq_zero_of_two_mul_ne_zero p h ht hd hS h2ne hmem
    rw [hw] at h0
    exact sub_eq_zero.mp h0
  · intro heq; exact congrArg (subD p h ht hS).cls (Subtype.ext heq)

end DegreeOneAndCoboundaries

/-! ### Section 3: Degree-2 Cycle Analysis at Nonzero Even Weights `2λ ≠ 0` -/

section DegreeTwoAnalysis

variable {K A : Type} [Field K] [Infinite K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The monomial `Finsupp` corresponding to an unordered pair `s(a, b) : Sym2 ↥S`. -/
def pairMonomial (S : Finset F.P) (e : Sym2 ↥S) : SubIndex F S →₀ ℕ :=
  e.lift ⟨fun a b => Finsupp.single (Sum.inr a) 1 + Finsupp.single (Sum.inr b) 1,
    fun _ _ => add_comm _ _⟩

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
@[simp] theorem pairMonomial_mk (S : Finset F.P) (a b : ↥S) :
    pairMonomial (F := F) S s(a, b) =
      Finsupp.single (Sum.inr a) 1 + Finsupp.single (Sum.inr b) 1 := rfl

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem pairProd_eq_monomial (S : Finset F.P) (e : Sym2 ↥S) :
    pairProd (K := K) F S e = MvPolynomial.monomial (pairMonomial S e) 1 := by
  induction e using Sym2.ind with
  | _ a b => rw [pairProd_mk, pairMonomial_mk, X_mul_X_eq_monomial]

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem pairMonomial_injective (S : Finset F.P) :
    Function.Injective (pairMonomial (F := F) S) := by
  intro e₁ e₂ he
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d' =>
      rw [pairMonomial_mk, pairMonomial_mk] at he
      have ha := congrArg (fun m => m (Sum.inr a)) he
      simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq, ite_true] at ha
      by_cases hac : c = a
      · subst hac
        have hb := congrArg (fun m => m (Sum.inr b)) he
        simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq, ite_true] at hb
        have h1 : 1 = if d' = b then 1 else 0 := Nat.add_left_cancel hb
        have hbd : b = d' := by
          by_contra hne; rw [ite_eq_right (Ne.symm hne)] at h1; omega
        subst hbd; rfl
      · rw [ite_eq_right hac] at ha
        have had : d' = a := by
          by_contra hne; rw [ite_eq_right hne] at ha; omega
        subst had
        have hb := congrArg (fun m => m (Sum.inr b)) he
        simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq, ite_true] at hb
        rw [add_comm (if c = b then 1 else 0)] at hb
        have h1 : 1 = if c = b then 1 else 0 := Nat.add_left_cancel hb
        have hbc : b = c := by
          by_contra hne; rw [ite_eq_right (Ne.symm hne)] at h1; omega
        subst hbc; exact Sym2.eq_swap

/-- The unweighted mixed sum `∑_{{a,b} ⊆ S, a ≠ b, a+b = μ} c_a c_b ∈ Q(S)` from Proposition 11.8. -/
def mixedSum (F : G.Flag) (S : Finset F.P) (μ : F.P) : subQ (K := K) F S :=
  ∑ e ∈ mixedPairs S μ, pairProd F S e

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem mixedSum_mem_deg_two_weight (S : Finset F.P) (μ : F.P) :
    mixedSum (K := K) F S μ ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S μ := by
  refine ⟨?_, ?_⟩
  · change (mixedSum F S μ).IsHomogeneous 2
    unfold mixedSum
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b => rw [pairProd_mk]; exact (isHomogeneous_X K _).mul (isHomogeneous_X K _)
  · unfold mixedSum
    refine Submodule.sum_mem _ fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, hsum⟩ := mem_mixedPairs.mp he
      rw [pairProd_mk, ← hsum]
      exact weightPart_mul (cVar_mem_weightPart S a.property) (cVar_mem_weightPart S b.property)

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
/-- Every element `f ∈ Q(S)_{2, 2λ}` (`2λ ≠ 0`) decomposes uniquely into:
1. toral-root terms `h_i c_{2λ}` (present only when `2λ ∈ S`),
2. square term `c_λ^2` (present only when `λ ∈ S`),
3. mixed terms `c_a c_b` for `s(a, b) ∈ mixedPairs S (2λ)`. -/
theorem deg_two_weight_decomp {S : Finset F.P} {lam : F.P} (h2ne : 2 • lam ≠ 0)
    {f : subQ (K := K) F S}
    (hf : f ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam)) :
    f =
      (if h2l : 2 • lam ∈ S then
        ∑ i : Fin F.rank,
          C (f.coeff (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1)) *
            (hVar F S i * cVar F S (2 • lam) h2l)
       else 0) +
      (if hl : lam ∈ S then
        C (f.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) * (cVar F S lam hl) ^ 2
       else 0) +
      ∑ e ∈ mixedPairs S (2 • lam), C (f.coeff (pairMonomial S e)) * pairProd F S e := by
  classical
  -- Helper: classify every monomial `m` of degree 2 and weight `2 • lam ≠ 0`.
  have hclass (m : SubIndex F S →₀ ℕ) (hdeg : m.sum (fun _ n => n) = 2)
      (hwt : monomialWeight S m = 2 • lam) :
      (∃ (i : Fin F.rank) (h2l : 2 • lam ∈ S),
        m = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1) ∨
      (∃ hl : lam ∈ S, m = Finsupp.single (Sum.inr ⟨lam, hl⟩) 2) ∨
      (∃ e ∈ mixedPairs S (2 • lam), m = pairMonomial S e) := by
    -- Extract a single index `k₁` with `m k₁ ≥ 1`, then `m' := m - single k₁ 1` has degree 1.
    have hne0 : m ≠ 0 := fun h0 => by rw [h0, Finsupp.sum_zero_index] at hdeg; omega
    obtain ⟨k₁, hk₁⟩ := Finsupp.ne_iff.mp hne0
    rw [Finsupp.zero_apply] at hk₁
    let m' : SubIndex F S →₀ ℕ := m - Finsupp.single k₁ 1
    have hm_eq : m = Finsupp.single k₁ 1 + m' := by
      ext k; rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; have : 1 ≤ m k₁ := Nat.one_le_iff_ne_zero.mpr hk₁; omega
      · omega
    have hdeg' : m'.sum (fun _ n => n) = 1 := by
      have hsum_add : m.sum (fun _ n => n) =
          (Finsupp.single k₁ 1).sum (fun _ n => n) + m'.sum (fun _ n => n) := by
        rw [hm_eq]; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hdeg, Finsupp.sum_single_index rfl] at hsum_add; omega
    obtain ⟨k₂, hk₂⟩ : ∃ k₂, m' = Finsupp.single k₂ 1 := by
      have hne' : m' ≠ 0 := fun h0 => by rw [h0, Finsupp.sum_zero_index] at hdeg'; omega
      obtain ⟨k₂, hk₂⟩ := Finsupp.ne_iff.mp hne'
      rw [Finsupp.zero_apply] at hk₂
      have hle : m' k₂ ≤ 1 := hdeg' ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hk₂)
      have hm2 : m' k₂ = 1 := by omega
      refine ⟨k₂, Finsupp.ext fun l => ?_⟩
      by_cases hl : l = k₂
      · subst hl; rw [Finsupp.single_eq_same, hm2]
      · rw [Finsupp.single_eq_of_ne hl]
        by_contra hml
        have hsub : ({k₂, l} : Finset _) ⊆ m'.support := by
          intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finsupp.mem_support_iff.mpr hk₂
          · exact (Finset.mem_singleton.mp hu') ▸ Finsupp.mem_support_iff.mpr hml
        have hsum2 : m' k₂ + m' l ≤ 1 := by
          rw [← Finset.sum_pair (Ne.symm hl), ← hdeg']
          exact Finset.sum_le_sum_of_subset hsub
        omega
    rw [hk₂] at hm_eq
    match k₁, k₂ with
    | Sum.inl i, Sum.inl j =>
      rw [hm_eq, monomialWeight_add, monomialWeight_single_inl, monomialWeight_single_inl,
        add_zero] at hwt
      exact (h2ne hwt.symm).elim
    | Sum.inl i, Sum.inr a =>
      rw [hm_eq, monomialWeight_add, monomialWeight_single_inl, monomialWeight_single_inr,
        zero_add, Nat.cast_one, one_smul] at hwt
      have h2l : 2 • lam ∈ S := hwt ▸ a.property
      have ha_eq : a = ⟨2 • lam, h2l⟩ := Subtype.ext hwt
      exact Or.inl ⟨i, h2l, by rw [hm_eq, ha_eq]⟩
    | Sum.inr a, Sum.inl i =>
      rw [hm_eq, monomialWeight_add, monomialWeight_single_inr, monomialWeight_single_inl,
        add_zero, Nat.cast_one, one_smul] at hwt
      have h2l : 2 • lam ∈ S := hwt ▸ a.property
      have ha_eq : a = ⟨2 • lam, h2l⟩ := Subtype.ext hwt
      exact Or.inl ⟨i, h2l, by rw [hm_eq, ha_eq, add_comm]⟩
    | Sum.inr a, Sum.inr b =>
      rw [hm_eq, monomialWeight_add, monomialWeight_single_inr, monomialWeight_single_inr,
        Nat.cast_one, one_smul, one_smul] at hwt
      by_cases hab : a = b
      · subst hab
        have hlam : a.val = lam := by
          have h2 : (2 : ℤ) • a.val = (2 : ℤ) • lam := by
            rw [two_zsmul, two_zsmul, ← two_smul ℕ lam]; exact hwt
          exact smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0) h2
        have hl : lam ∈ S := hlam ▸ a.property
        have ha_eq : a = ⟨lam, hl⟩ := Subtype.ext hlam
        exact Or.inr (Or.inl ⟨hl, by rw [hm_eq, ← Finsupp.single_add, ha_eq]⟩)
      · exact Or.inr (Or.inr ⟨s(a, b), mem_mixedPairs.mpr ⟨hab, hwt⟩, hm_eq⟩)
  -- Check coefficient-by-coefficient equality.
  apply MvPolynomial.ext; intro m
  rw [coeff_add', coeff_add']
  -- Helper coefficients of the three pieces at any monomial `m`.
  have hc1 : (if h2l : 2 • lam ∈ S then
      ∑ i : Fin F.rank,
        C (f.coeff (Finsupp.single (Sum.inl i : SubIndex F S) 1 +
            Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩ : SubIndex F S) 1)) *
          (hVar F S i * cVar F S (2 • lam) h2l)
     else 0).coeff m =
      if ∃ (i : Fin F.rank) (h2l : 2 • lam ∈ S),
        m = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1
      then f.coeff m else 0 := by
    by_cases h2l : 2 • lam ∈ S
    · rw [dite_eq_left h2l, MvPolynomial.coeff_sum]
      by_cases hex : ∃ i : Fin F.rank,
          m = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1
      · obtain ⟨i, rfl⟩ := hex
        rw [ite_eq_left ⟨i, h2l, rfl⟩, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · rw [MvPolynomial.coeff_C_mul, X_mul_X_eq_monomial, MvPolynomial.coeff_monomial,
            ite_eq_left rfl, mul_one]
        · intro j _ hji
          rw [MvPolynomial.coeff_C_mul, X_mul_X_eq_monomial, MvPolynomial.coeff_monomial,
            ite_eq_right, mul_zero]
          intro he
          have := congrArg (fun g => g (Sum.inl j)) he
          simp [hji] at this
      · rw [ite_eq_right (by rintro ⟨i, _, hm⟩; exact hex ⟨i, hm⟩)]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [MvPolynomial.coeff_C_mul, X_mul_X_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right (fun he => hex ⟨j, he.symm⟩), mul_zero]
    · rw [dite_eq_right h2l, coeff_zero', ite_eq_right (by rintro ⟨_, h', _⟩; exact h2l h')]
  have hc2 : (if hl : lam ∈ S then
      C (f.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) * (cVar F S lam hl) ^ 2
     else 0).coeff m =
      if ∃ hl : lam ∈ S, m = Finsupp.single (Sum.inr ⟨lam, hl⟩) 2
      then f.coeff m else 0 := by
    by_cases hl : lam ∈ S
    · rw [dite_eq_left hl, MvPolynomial.coeff_C_mul, X_sq_eq_monomial, MvPolynomial.coeff_monomial]
      by_cases he : m = Finsupp.single (Sum.inr ⟨lam, hl⟩) 2
      · rw [he, ite_eq_left rfl, ite_eq_left ⟨hl, rfl⟩, mul_one]
      · rw [ite_eq_right (Ne.symm he), ite_eq_right (by rintro ⟨_, hm⟩; exact he hm), mul_zero]
    · rw [dite_eq_right hl, coeff_zero', ite_eq_right (by rintro ⟨h', _⟩; exact hl h')]
  have hc3 : (∑ e ∈ mixedPairs S (2 • lam), C (f.coeff (pairMonomial S e)) * pairProd F S e).coeff m =
      if ∃ e ∈ mixedPairs S (2 • lam), m = pairMonomial S e then f.coeff m else 0 := by
    rw [MvPolynomial.coeff_sum]
    by_cases hex : ∃ e ∈ mixedPairs S (2 • lam), m = pairMonomial S e
    · obtain ⟨e₀, he₀, rfl⟩ := hex
      rw [ite_eq_left ⟨e₀, he₀, rfl⟩, Finset.sum_eq_single_of_mem e₀ he₀]
      · rw [MvPolynomial.coeff_C_mul, pairProd_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_left rfl, mul_one]
      · intro e _ hee₀
        rw [MvPolynomial.coeff_C_mul, pairProd_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right (fun he => hee₀ (pairMonomial_injective S he)), mul_zero]
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun e he => ?_
      rw [MvPolynomial.coeff_C_mul, pairProd_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right (fun h' => hex ⟨e, he, h'.symm⟩), mul_zero]
  rw [hc1, hc2, hc3]
  -- The three cases are mutually disjoint.
  have hdisj12 : ∀ (i : Fin F.rank) (h2l : 2 • lam ∈ S) (hl : lam ∈ S),
      Finsupp.single (Sum.inl i : SubIndex F S) 1 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1 ≠
        Finsupp.single (Sum.inr ⟨lam, hl⟩) 2 := fun i h2l hl he => by
    have := congrArg (fun g => g (Sum.inl i)) he; simp at this
  have hdisj13 : ∀ (i : Fin F.rank) (h2l : 2 • lam ∈ S) (e : Sym2 ↥S),
      Finsupp.single (Sum.inl i : SubIndex F S) 1 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1 ≠
        pairMonomial S e := fun i h2l e he => by
    induction e using Sym2.ind with
    | _ a b =>
      have := congrArg (fun g => g (Sum.inl i)) he; simp at this
  have hdisj23 : ∀ (hl : lam ∈ S) (e : Sym2 ↥S), e ∈ mixedPairs S (2 • lam) →
      Finsupp.single (Sum.inr ⟨lam, hl⟩ : SubIndex F S) 2 ≠ pairMonomial S e := fun hl e he h' => by
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, _⟩ := mem_mixedPairs.mp he
      have ha := congrArg (fun g => g (Sum.inr a)) h'
      have hb := congrArg (fun g => g (Sum.inr b)) h'
      simp only [pairMonomial_mk, Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq, ite_true] at ha hb
      rw [ite_eq_right hab.symm] at ha
      rw [ite_eq_right hab] at hb
      split_ifs at ha hb; omega
  by_cases hfm : f.coeff m = 0
  · rw [hfm]; split_ifs <;> simp
  · have hdeg : m.sum (fun _ n => n) = 2 := by rw [← weight_one_eq_sum]; exact hf.1 hfm
    have hwt : monomialWeight S m = 2 • lam := hf.2 m hfm
    rcases hclass m hdeg hwt with ⟨i, h2l, rfl⟩ | ⟨hl, rfl⟩ | ⟨e, he, rfl⟩
    · rw [ite_eq_left ⟨i, h2l, rfl⟩,
        ite_eq_right (by rintro ⟨hl, h'⟩; exact hdisj12 i h2l hl h'),
        ite_eq_right (by rintro ⟨e, _, h'⟩; exact hdisj13 i h2l e h'), add_zero, add_zero]
    · rw [ite_eq_right (by rintro ⟨i, h2l, h'⟩; exact hdisj12 i h2l hl h'.symm),
        ite_eq_left ⟨hl, rfl⟩,
        ite_eq_right (by rintro ⟨e, he, h'⟩; exact hdisj23 hl e he h'), zero_add, add_zero]
    · rw [ite_eq_right (by rintro ⟨i, h2l, h'⟩; exact hdisj13 i h2l e h'.symm),
        ite_eq_right (by rintro ⟨hl, h'⟩; exact hdisj23 hl e he h'.symm),
        ite_eq_left ⟨e, he, rfl⟩, zero_add, zero_add]

/-- Every square `c_λ^2` (`λ ∈ S`) is a degree-2 cycle in `Q(S)_{2, 2λ}` and lifts directly
from `Q(Φ)`. -/
theorem cVar_sq_cycle (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {lam : F.P} (hl : lam ∈ S) :
    (subD p h ht hS).d ((cVar F S lam hl) ^ 2) = 0 := by
  rw [pow_two, (subD p h ht hS).product, twice K]

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem cVar_sq_mem_deg_two_weight {S : Finset F.P} {lam : F.P} (hl : lam ∈ S) :
    (cVar (K := K) F S lam hl) ^ 2 ∈
      homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam) := by
  refine ⟨?_, ?_⟩
  · change ((cVar F S lam hl) ^ 2).IsHomogeneous 2
    rw [pow_two]
    exact (isHomogeneous_X K _).mul (isHomogeneous_X K _)
  · rw [pow_two, two_smul]
    exact weightPart_mul (cVar_mem_weightPart S hl) (cVar_mem_weightPart S hl)

/-- **Elimination of `h_i c_{2λ}` terms in degree-2 cycles (`prop:parabolic`, Paragraph 2)**:
for any cycle `z ∈ Q(S)_{2, 2λ}` (`2λ ≠ 0`, `2λ ∈ S`), every `h_i c_{2λ}` coefficient is `0`. -/
theorem cycle_two_coeff_h_c_eq_zero (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {lam : F.P} (h2ne : 2 • lam ≠ 0)
    (h2l : 2 • lam ∈ S) {z : subQ (K := K) F S}
    (hz : z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam))
    (hdz : (subD p h ht hS).d z = 0) (i : Fin F.rank) :
    z.coeff (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1) = 0 := by
  classical
  let m0 : SubIndex F S →₀ ℕ :=
    Finsupp.single (Sum.inl i) 2 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1
  have hc := congrArg (fun f : subQ (K := K) F S => f.coeff m0) hdz
  rw [coeff_zero'] at hc
  conv_lhs at hc => rw [deg_two_weight_decomp h2ne hz]
  rw [dite_eq_left h2l, Derivation.map_add, Derivation.map_add, coeff_add', coeff_add'] at hc
  -- Term 2 (`c_λ^2`) has `d_Q = 0`.
  have ht2 : ((subD p h ht hS).d (if hl : lam ∈ S then
      C (z.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) * (cVar F S lam hl) ^ 2 else 0)).coeff m0 = 0 := by
    by_cases hl : lam ∈ S
    · rw [dite_eq_left hl, (subD p h ht hS).product,
        show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
        cVar_sq_cycle p h ht hS hl, mul_zero, mul_zero, add_zero, coeff_zero']
    · rw [dite_eq_right hl, map_zero, coeff_zero']
  -- Term 3 (`∑ c_a c_b`) has toral degree ≤ 1 in `d_Q`, so coefficient at `m0` (toral degree 2) is `0`.
  have hroot_d_m0 : ∀ (a b : ↥S),
      ((subD p h ht hS).d (X (Sum.inr a) * X (Sum.inr b))).coeff m0 = 0 := by
    intro a b
    have hle1 : ∀ (r : ↥S) (m : SubIndex F S →₀ ℕ),
        ((subD p h ht hS).d (X (Sum.inr r))).coeff m ≠ 0 → m (Sum.inl i) ≤ 1 := by
      intro r m hm
      rw [show (X (Sum.inr r) : subQ (K := K) F S) = cVar F S r.val r.property from rfl,
        subD_cVar p h ht hS r.property, coeff_add'] at hm
      by_cases h1 : (toralLin (K := K) F S r.val * cVar F S r.val r.property).coeff m ≠ 0
      · unfold toralLin at h1
        rw [Finset.sum_mul, MvPolynomial.coeff_sum] at h1
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        rw [mul_assoc, MvPolynomial.coeff_C_mul, X_mul_X_eq_monomial, MvPolynomial.coeff_monomial] at hj
        split_ifs at hj with he
        · rw [← he, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
          simp only [Sum.inl.injEq, reduceCtorEq, ite_false, add_zero]
          split_ifs <;> omega
        · exact (hj (mul_zero _)).elim
      · push Not at h1
        rw [h1, zero_add, MvPolynomial.coeff_sum] at hm
        obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        rw [MvPolynomial.coeff_C_mul, pairProd_eq_monomial, MvPolynomial.coeff_monomial] at he
        split_ifs at he with hme
        · induction e using Sym2.ind with
          | _ u v =>
            rw [← hme, pairMonomial_mk, Finsupp.add_apply, Finsupp.single_apply,
              Finsupp.single_apply]
            simp
        · exact (he (mul_zero _)).elim
    have hmul0 : ∀ (u v : ↥S), (X (Sum.inr u) * (subD p h ht hS).d (X (Sum.inr v))).coeff m0 = 0 := by
      intro u v
      by_contra hne
      rw [MvPolynomial.coeff_mul] at hne
      obtain ⟨⟨m₁, m₂⟩, hmem, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 : m₁ = Finsupp.single (Sum.inr u) 1 := by
        have h' := left_ne_zero_of_mul hp
        rw [MvPolynomial.coeff_X] at h'
        split_ifs at h' with he
        · exact he.symm
        · exact (h' rfl).elim
      have h2 : m₂ (Sum.inl i) ≤ 1 := hle1 v m₂ (right_ne_zero_of_mul hp)
      have hsum : m₁ + m₂ = m0 := Finset.mem_antidiagonal.mp hmem
      have hi := congrArg (fun g => g (Sum.inl i)) hsum
      rw [h1, Finsupp.add_apply, Finsupp.single_apply] at hi
      simp [m0] at hi
      omega
    rw [(subD p h ht hS).product, coeff_add', hmul0 a b, hmul0 b a, add_zero]
  have ht3 : ((subD p h ht hS).d (∑ e ∈ mixedPairs S (2 • lam),
      C (z.coeff (pairMonomial S e)) * pairProd F S e)).coeff m0 = 0 := by
    rw [subD_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [(subD p h ht hS).product, show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
      mul_zero, add_zero, MvPolynomial.coeff_C_mul]
    induction e using Sym2.ind with
    | _ a b => rw [pairProd_mk, hroot_d_m0 a b, mul_zero]
  rw [ht2, ht3, add_zero, add_zero, subD_sum, MvPolynomial.coeff_sum] at hc
  -- Term 1: `d_Q(h_j c_{2λ}) = d_Q(h_j) c_{2λ} = h_j^2 c_{2λ} + (root cubics)`.
  have ht1 : ∀ j : Fin F.rank,
      ((subD p h ht hS).d (C (z.coeff (Finsupp.single (Sum.inl j) 1 +
          Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1)) * (hVar F S j * cVar F S (2 • lam) h2l))).coeff m0 =
      if j = i then z.coeff (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1)
      else 0 := by
    intro j
    rw [(subD p h ht hS).product, show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
      mul_zero, add_zero, (subD p h ht hS).product, subD_cVar_two_mul_eq_zero p h ht hd hS h2ne h2l,
      mul_zero, zero_add, subD_hVar p h ht hS j, mul_add, mul_add, coeff_add',
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    have hcubic0 : (cVar F S (2 • lam) h2l *
        ∑ e ∈ mixedPairs S 0, C (pairToralCoeff p hS.subset j e) * pairProd F S e).coeff m0 = 0 := by
      rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [mul_left_comm, MvPolynomial.coeff_C_mul]
      induction e using Sym2.ind with
      | _ a b =>
        rw [pairProd_mk, X_mul_X_eq_monomial,
          show cVar (K := K) F S (2 • lam) h2l = MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1) 1 from rfl,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_right, mul_zero]
        intro he
        have hi := congrArg (fun g => g (Sum.inl i)) he
        simp [m0] at hi
    rw [hcubic0, mul_zero, add_zero, X_sq_eq_monomial,
      show cVar (K := K) F S (2 • lam) h2l = MvPolynomial.monomial (Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩ : SubIndex F S) 1 + Finsupp.single (Sum.inl j) 2 = m0 ↔
        j = i := by
      constructor
      · intro he
        have hi := congrArg (fun g => g (Sum.inl i)) he
        simp [m0, Finsupp.single_apply] at hi
        exact hi
      · rintro rfl; exact add_comm _ _
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl, mul_one]
    · rw [ite_eq_right (fun h' => hji (hiff.mp h')), ite_eq_right hji, mul_zero]
  simp_rw [ht1] at hc
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hc
  · rw [ite_eq_left rfl] at hc; exact hc
  · intro j _ hji; exact ite_eq_right hji

/-- Clean simplified decomposition of a degree-2 cycle `z ∈ Q(S)_{2, 2λ}` (`2λ ≠ 0`):
only `c_λ^2` (if `λ ∈ S`) and mixed terms `c_a c_b` (`s(a, b) ∈ mixedPairs S (2λ)`) occur! -/
theorem cycle_two_decomp (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) {lam : F.P} (h2ne : 2 • lam ≠ 0)
    {z : subQ (K := K) F S}
    (hz : z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam))
    (hdz : (subD p h ht hS).d z = 0) :
    z =
      (if hl : lam ∈ S then
        C (z.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) * (cVar F S lam hl) ^ 2
       else 0) +
      ∑ e ∈ mixedPairs S (2 • lam), C (z.coeff (pairMonomial S e)) * pairProd F S e := by
  have h1 := deg_two_weight_decomp h2ne hz
  have ht1 : (if h2l : 2 • lam ∈ S then
      ∑ i : Fin F.rank,
        C (z.coeff (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ⟨2 • lam, h2l⟩) 1)) *
          (hVar F S i * cVar F S (2 • lam) h2l)
     else 0) = 0 := by
    by_cases h2l : 2 • lam ∈ S
    · rw [dite_eq_left h2l]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [cycle_two_coeff_h_c_eq_zero p h ht hd hS h2ne h2l hz hdz i, map_zero, zero_mul]
    · exact dite_eq_right h2l
  rw [ht1, zero_add] at h1
  exact h1

/-- Helper: extract the coefficient of a purely-root cubic monomial `c_u c_v c_w` (`u, v, w ∈ S`)
in `d_Q(c_x c_y)` for `x, y ∈ S`. -/
private theorem coeff_d_pairProd_cubic (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) {S : Finset F.P} (hS : IsClosedRootSet d S)
    (x y : ↥S) (m : SubIndex F S →₀ ℕ) (hntoral : ∀ i : Fin F.rank, m (Sum.inl i) = 0) :
    ((subD p h ht hS).d (pairProd F S s(x, y))).coeff m =
      (∑ e ∈ mixedPairs S y.val,
        if Finsupp.single (Sum.inr x) 1 + pairMonomial S e = m then pairBracket p h e else 0) +
      (∑ e ∈ mixedPairs S x.val,
        if Finsupp.single (Sum.inr y) 1 + pairMonomial S e = m then pairBracket p h e else 0) := by
  classical
  rw [pairProd_mk, (subD p h ht hS).product, coeff_add']
  have hside : ∀ (u v : ↥S),
      ((X (Sum.inr u) : subQ (K := K) F S) * (subD p h ht hS).d (X (Sum.inr v))).coeff m =
      ∑ e ∈ mixedPairs S v.val,
        if Finsupp.single (Sum.inr u) 1 + pairMonomial S e = m then pairBracket p h e else 0 := by
    intro u v
    rw [show (X (Sum.inr v) : subQ (K := K) F S) = cVar F S v.val v.property from rfl,
      subD_cVar p h ht hS v.property, mul_add, coeff_add']
    have htl0 : ((X (Sum.inr u) : subQ (K := K) F S) *
        (toralLin F S v.val * cVar F S v.val v.property)).coeff m = 0 := by
      unfold toralLin
      rw [Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hre : (X (Sum.inr u) : subQ (K := K) F S) *
          (C (Lattice.pair v.val (toralBasisZ F i) : K) * hVar F S i * cVar F S v.val v.property) =
          C (Lattice.pair v.val (toralBasisZ F i) : K) *
            MvPolynomial.monomial (Finsupp.single (Sum.inr u) 1 + Finsupp.single (Sum.inl i) 1 +
              Finsupp.single (Sum.inr v) 1) 1 := by
        rw [← mul_assoc, mul_left_comm (X (Sum.inr u)) (C _), mul_assoc (C _),
          X_mul_X_eq_monomial,
          show cVar (K := K) F S v.val v.property = MvPolynomial.monomial (Finsupp.single (Sum.inr v) 1) 1 from rfl,
          MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hre, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right, mul_zero]
      intro he
      have hi := congrArg (fun g => g (Sum.inl i)) he
      rw [hntoral i] at hi
      simp at hi
    rw [htl0, zero_add, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_left_comm, MvPolynomial.coeff_C_mul, pairProd_eq_monomial,
      show (X (Sum.inr u) : subQ (K := K) F S) = MvPolynomial.monomial (Finsupp.single (Sum.inr u) 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  rw [hside x y, hside y x]

/-- **Paragraph 3 (`prop:parabolic`, L3503–3507)**:
when `d.roots ⊆ S` and `2λ ∈ Φ`, EVERY mixed coefficient of a degree-2 cycle in `Q(S)_{2, 2λ}`
vanishes (`= 0`)! -/
theorem cycle_two_mixed_eq_zero_of_two_mul_mem_signedRoots (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {lam : F.P} (h2mem : 2 • lam ∈ d.signedRoots)
    {z : subQ (K := K) F S}
    (hz : z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam))
    (hdz : (subD p h ht hS).d z = 0)
    {e₀ : Sym2 ↥S} (he₀ : e₀ ∈ mixedPairs S (2 • lam)) :
    z.coeff (pairMonomial S e₀) = 0 := by
  classical
  have h2ne : 2 • lam ≠ 0 := d.signedRoot_ne ⟨2 • lam, h2mem⟩
  -- Helper proving the claim for an ordered pair `(a, b)` with `b - a ∈ S`.
  have go : ∀ (a b : ↥S), a ≠ b → a.val + b.val = 2 • lam → b.val - a.val ∈ S →
      z.coeff (pairMonomial S s(a, b)) = 0 := by
    intro a b hab_ne hab_sum hbaS
    have hab_ne' : a.val ≠ b.val := fun hv => hab_ne (Subtype.ext hv)
    obtain ⟨hperp, _, _, _, _⟩ := pair_eq_zero_of_add_eq_two_mul h.support.signed hd
      (hS.subset a.property) (hS.subset b.property) hab_ne' hab_sum h2ne
    obtain ⟨hba_mem, _, hbr_ne⟩ := bracketCoeff_ne_zero_of_perp_sum_mem p h hd
      (hS.subset a.property) (hS.subset b.property) (hab_sum ▸ h2mem) hperp
    let ba : ↥S := ⟨b.val - a.val, hbaS⟩
    have ha_ne_ba : a ≠ ba := by
      intro he
      have hv : a.val = b.val - a.val := congrArg Subtype.val he
      have h2a : 2 • a.val = b.val := by
        rw [two_smul]
        have h1 := congrArg (· + a.val) hv
        simpa only [sub_add_cancel] using h1
      exact noDouble_signed h.support.signed hd (hS.subset a.property) (h2a.symm ▸ hS.subset b.property)
    have hb_ne_ba : b ≠ ba := by
      intro he
      have hv : b.val = b.val - a.val := congrArg Subtype.val he
      have ha0 : a.val = 0 := by
        have := congrArg (fun x => b.val - x) hv; abel_nf at this; exact this.symm
      exact d.signedRoot_ne ⟨a.val, hS.subset a.property⟩ ha0
    -- Extract coefficient of `m0 = c_a^2 c_{b-a}` in `d_Q z = 0`.
    let m0 : SubIndex F S →₀ ℕ := Finsupp.single (Sum.inr a) 2 + Finsupp.single (Sum.inr ba) 1
    have hntoral : ∀ i : Fin F.rank, m0 (Sum.inl i) = 0 := fun i => by simp [m0]
    have hc := congrArg (fun f : subQ (K := K) F S => f.coeff m0) hdz
    rw [coeff_zero'] at hc
    conv_lhs at hc => rw [cycle_two_decomp p h ht hd hS h2ne hz hdz]
    rw [Derivation.map_add, coeff_add'] at hc
    have hsq0 : ((subD p h ht hS).d (if hl : lam ∈ S then
        C (z.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) * (cVar F S lam hl) ^ 2 else 0)).coeff m0 = 0 := by
      by_cases hl : lam ∈ S
      · rw [dite_eq_left hl, (subD p h ht hS).product,
          show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
          cVar_sq_cycle p h ht hS hl, mul_zero, mul_zero, add_zero, coeff_zero']
      · rw [dite_eq_right hl, map_zero, coeff_zero']
    rw [hsq0, zero_add, subD_sum, MvPolynomial.coeff_sum] at hc
    -- Evaluate each term `e ∈ mixedPairs S (2 • lam)` at `m0`.
    have hterm : ∀ e ∈ mixedPairs S (2 • lam),
        ((subD p h ht hS).d (C (z.coeff (pairMonomial S e)) * pairProd F S e)).coeff m0 =
        if e = s(a, b) then z.coeff (pairMonomial S s(a, b)) * bracketCoeff p h a.val (b.val - a.val) else 0 := by
      intro e he
      rw [(subD p h ht hS).product, show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
        mul_zero, add_zero, MvPolynomial.coeff_C_mul]
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hxy_ne, hxy_sum⟩ := mem_mixedPairs.mp he
        rw [coeff_d_pairProd_cubic p h ht hS x y m0 hntoral]
        -- Helper: `single (inr u) 1 + pairMonomial e' = m0` implies `u ∈ {a, ba}`.
        -- Wait: if `u = ba` and `e' ∈ mixedPairs S v` has `pairMonomial e' = single (inr a) 2`,
        -- impossible because `e'` is NON-DIAGONAL!
        have hsum_side : ∀ (u v : ↥S), u ≠ v → u.val + v.val = 2 • lam →
            (∑ e' ∈ mixedPairs S v.val,
              if Finsupp.single (Sum.inr u) 1 + pairMonomial S e' = m0 then pairBracket p h e' else 0) =
            if u = a ∧ v = b then bracketCoeff p h a.val (b.val - a.val) else 0 := by
          intro u v huv_ne huv_sum
          by_cases hu : u = a
          · subst hu
            have hv : v = b := Subtype.ext (add_left_cancel (huv_sum.trans hab_sum.symm))
            subst hv
            rw [ite_eq_left ⟨rfl, rfl⟩]
            have hmem_aba : s(u, ba) ∈ mixedPairs S v.val :=
              mem_mixedPairs.mpr ⟨ha_ne_ba, add_sub_cancel u.val v.val⟩
            rw [Finset.sum_eq_single_of_mem s(u, ba) hmem_aba]
            · have hm_eq : Finsupp.single (Sum.inr u : SubIndex F S) 1 + pairMonomial S s(u, ba) = m0 := by
                rw [pairMonomial_mk, ← add_assoc, ← Finsupp.single_add]
              rw [ite_eq_left hm_eq, pairBracket_mk]
            · intro e' he' hne'
              rw [ite_eq_right]
              intro heq
              apply hne'
              apply pairMonomial_injective S
              have h1 : Finsupp.single (Sum.inr u : SubIndex F S) 1 + pairMonomial S e' =
                  Finsupp.single (Sum.inr u) 1 + pairMonomial S s(u, ba) := by
                rw [heq, pairMonomial_mk, ← add_assoc, ← Finsupp.single_add]
              exact add_left_cancel h1
          · rw [ite_eq_right (fun h' => hu h'.1)]
            refine Finset.sum_eq_zero fun e' he' => ?_
            rw [ite_eq_right]
            intro heq
            -- Since `u ≠ a`, `u` must equal `ba` (only other support element of `m0`), forcing `pairMonomial e' = single a 2`!
            have hu_supp : m0 (Sum.inr u) ≥ 1 := by
              rw [← heq, Finsupp.add_apply, Finsupp.single_eq_same]; omega
            have hu_ba : u = ba := by
              by_contra hne_ba
              have h0 : m0 (Sum.inr u) = 0 := by
                simp [m0, Ne.symm hu, Ne.symm hne_ba]
              omega
            subst hu_ba
            have hpe' : pairMonomial S e' = Finsupp.single (Sum.inr a) 2 := by
              have h1 : Finsupp.single (Sum.inr ba : SubIndex F S) 1 + pairMonomial S e' =
                  Finsupp.single (Sum.inr ba) 1 + Finsupp.single (Sum.inr a) 2 := by
                rw [heq, add_comm]
              exact add_left_cancel h1
            induction e' using Sym2.ind with
            | _ p₁ p₂ =>
              obtain ⟨hp12, _⟩ := mem_mixedPairs.mp he'
              have hp1 := congrArg (fun g => g (Sum.inr p₁)) hpe'
              have hp2 := congrArg (fun g => g (Sum.inr p₂)) hpe'
              simp only [pairMonomial_mk, Finsupp.add_apply, Finsupp.single_apply,
                Sum.inr.injEq, ite_true] at hp1 hp2
              rw [ite_eq_right hp12.symm] at hp1
              rw [ite_eq_right hp12] at hp2
              split_ifs at hp1 hp2; omega
        rw [hsum_side x y hxy_ne hxy_sum, hsum_side y x hxy_ne.symm (by rw [add_comm]; exact hxy_sum)]
        by_cases h1 : x = a ∧ y = b
        · have hne2 : ¬ (y = a ∧ x = b) := fun h2 => hab_ne (h1.1.symm.trans h2.2)
          rw [ite_eq_left h1, ite_eq_right hne2, add_zero,
            ite_eq_left (by rcases h1 with ⟨rfl, rfl⟩; rfl)]
          rcases h1 with ⟨rfl, rfl⟩; rfl
        · by_cases h2 : y = a ∧ x = b
          · rw [ite_eq_right h1, ite_eq_left h2, zero_add,
              ite_eq_left (by rcases h2 with ⟨rfl, rfl⟩; exact Sym2.eq_swap)]
            rcases h2 with ⟨rfl, rfl⟩; rw [Sym2.eq_swap]
          · have hne_pair : s(x, y) ≠ s(a, b) := by
              intro h'; rw [Sym2.eq_iff] at h'
              exact h'.elim h1 (fun ⟨hxa, hyb⟩ => h2 ⟨hyb, hxa⟩)
            rw [ite_eq_right h1, ite_eq_right h2, add_zero, mul_zero, ite_eq_right hne_pair]
    rw [Finset.sum_congr rfl hterm] at hc
    have hmem_ab : s(a, b) ∈ mixedPairs S (2 • lam) := mem_mixedPairs.mpr ⟨hab_ne, hab_sum⟩
    rw [Finset.sum_eq_single_of_mem s(a, b) hmem_ab] at hc
    · rw [ite_eq_left rfl] at hc
      exact (mul_eq_zero.mp hc).resolve_right hbr_ne
    · intro e _ hne; exact ite_eq_right hne
  induction e₀ using Sym2.ind with
  | _ a b =>
    obtain ⟨hab_ne, hab_sum⟩ := mem_mixedPairs.mp he₀
    have hab_ne' : a.val ≠ b.val := fun hv => hab_ne (Subtype.ext hv)
    obtain ⟨hperp, _, _, _, _⟩ := pair_eq_zero_of_add_eq_two_mul h.support.signed hd
      (hS.subset a.property) (hS.subset b.property) hab_ne' hab_sum h2ne
    obtain ⟨hba_mem, _, _⟩ := bracketCoeff_ne_zero_of_perp_sum_mem p h hd
      (hS.subset a.property) (hS.subset b.property) (hab_sum ▸ h2mem) hperp
    rcases (d.mem_signedRoots (b.val - a.val)).mp hba_mem with hba_pos | hba_neg
    · exact go a b hab_ne hab_sum (hpos hba_pos)
    · have hab_pos : a.val - b.val ∈ d.roots := by
        have heq : -(b.val - a.val) = a.val - b.val := by abel
        rwa [heq] at hba_neg
      rw [Sym2.eq_swap]
      exact go b a hab_ne.symm (by rw [add_comm]; exact hab_sum) (hpos hab_pos)

/-- **Corollary of Paragraph 3**: when `d.roots ⊆ S` and `2λ ∈ Φ`, `H^2(Q(S))_{2λ} = ⊥`
(since `λ ∉ Φ` by `noDouble_signed` and all mixed terms vanish). -/
theorem Hqw_two_eq_bot_of_two_mul_mem_signedRoots (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {lam : F.P} (h2mem : 2 • lam ∈ d.signedRoots) :
    Hqw p h ht hS 2 (2 • lam) = ⊥ := by
  have h2ne : 2 • lam ≠ 0 := d.signedRoot_ne ⟨2 • lam, h2mem⟩
  have hlam_not : lam ∉ S := fun hl =>
    noDouble_signed h.support.signed hd (hS.subset hl) h2mem
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hx
  have hz0 : z.val = 0 := by
    rw [cycle_two_decomp p h ht hd hS h2ne hz ((subD p h ht hS).d_cycle z),
      dite_eq_right hlam_not, zero_add]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [cycle_two_mixed_eq_zero_of_two_mul_mem_signedRoots p h ht hd hS hpos h2mem hz
      ((subD p h ht hS).d_cycle z) he, map_zero, zero_mul]
  rw [show z = 0 from Subtype.ext hz0, map_zero]

/-- **Paragraph 5 coupling equation (100% unconditional)**:
for ANY degree-2 cycle `z ∈ Q(S)_{2, 2λ}` (`d.roots ⊆ S`, `2λ ≠ 0`, `2λ ∉ Φ`) and ANY two
distinct pairs `e₁, e₂ ∈ mixedPairs S (2λ)`, there exist nonzero structure constants
`ν₁, ν₂ ∈ K` (specifically `bracketCoeff p h c₁ u` and `bracketCoeff p h b₁ u` from
`distinct_pairs_bridge`) such that `z[e₁] * ν₁ + z[e₂] * ν₂ = 0`! -/
theorem cycle_two_mixed_coupled (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {lam : F.P} (h2ne : 2 • lam ≠ 0)
    {z : subQ (K := K) F S}
    (hz : z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam))
    (hdz : (subD p h ht hS).d z = 0)
    {e₁ e₂ : Sym2 ↥S} (he₁ : e₁ ∈ mixedPairs S (2 • lam)) (he₂ : e₂ ∈ mixedPairs S (2 • lam))
    (hne : e₁ ≠ e₂) :
    ∃ (c₁ b₁ u : F.P),
      c₁ ∈ d.signedRoots ∧ b₁ ∈ d.signedRoots ∧ u ∈ d.roots ∧
      c₁ + u ∈ d.signedRoots ∧ b₁ + u ∈ d.signedRoots ∧
      c₁ - u ∉ d.signedRoots ∧ b₁ - u ∉ d.signedRoots ∧
      c₁ ≠ u ∧ b₁ ≠ u ∧
      bracketCoeff p h c₁ u ≠ 0 ∧ bracketCoeff p h b₁ u ≠ 0 ∧
      (z.coeff (pairMonomial S e₁) * bracketCoeff p h c₁ u +
        z.coeff (pairMonomial S e₂) * bracketCoeff p h b₁ u = 0 ∨
       z.coeff (pairMonomial S e₂) * bracketCoeff p h c₁ u +
        z.coeff (pairMonomial S e₁) * bracketCoeff p h b₁ u = 0) := by
  classical
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d' =>
      obtain ⟨hab_ne, hab_sum⟩ := mem_mixedPairs.mp he₁
      obtain ⟨hcd_ne, hcd_sum⟩ := mem_mixedPairs.mp he₂
      have hab_ne' : a.val ≠ b.val := fun hv => hab_ne (Subtype.ext hv)
      have hcd_ne' : c.val ≠ d'.val := fun hv => hcd_ne (Subtype.ext hv)
      have hdiff : ¬((a.val = c.val ∧ b.val = d'.val) ∨ (a.val = d'.val ∧ b.val = c.val)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hne (by rw [Subtype.ext h1, Subtype.ext h2])
        · exact hne (by rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap])
      obtain ⟨a₁, b₁, c₁, d₁, u, hor, hu_pos, ha₁_eq, hd₁_eq, hplu0,
          hc₁_sub, hb₁_sub, hc₁u_ne, hb₁u_ne, hbrC, hbrB⟩ :=
        distinct_pairs_bridge p h hd (hS.subset a.property) (hS.subset b.property)
          (hS.subset c.property) (hS.subset d'.property) hab_ne' hcd_ne' hab_sum hcd_sum h2ne hdiff
      -- Helper: given two pairs `(rA, rB)` and `(rC, rD)` in `S` with `u ∈ d.roots ⊆ S`, `rA = rC + u`,
      -- `rD = rB + u`, `⟨λ, u^∨⟩ = 0`, extract `coeff (c_{rB} c_{rC} c_u) (d_Q z) = 0`.
      have extract : ∀ (rA rB rC rD : ↥S),
          s(rA, rB) ∈ mixedPairs S (2 • lam) → s(rC, rD) ∈ mixedPairs S (2 • lam) →
          s(rA, rB) ≠ s(rC, rD) →
          rA.val = rC.val + u → rD.val = rB.val + u →
          z.coeff (pairMonomial S s(rA, rB)) * bracketCoeff p h rC.val u +
            z.coeff (pairMonomial S s(rC, rD)) * bracketCoeff p h rB.val u = 0 := by
        intro rA rB rC rD hAB_mem hCD_mem hABCD hACu hDBu
        let rU : ↥S := ⟨u, hpos hu_pos⟩
        have hu_s : u ∈ d.signedRoots := (d.mem_signedRoots u).mpr (Or.inl hu_pos)
        -- Key disjointness facts using `⟨λ, u^∨⟩ = 0` vs `⟨λ, r^∨⟩ = 1` for every root in a `2λ`-pair!
        have hnot_u : ∀ r : ↥S, ∀ e ∈ mixedPairs S (2 • lam), r ∈ e → r ≠ rU := by
          intro r e he hre hru
          subst hru
          induction e using Sym2.ind with
          | _ x y =>
            obtain ⟨hxy, hxy_sum⟩ := mem_mixedPairs.mp he
            have hxy' : x.val ≠ y.val := fun hv => hxy (Subtype.ext hv)
            obtain ⟨_, _, hlx, hly, _⟩ := pair_eq_zero_of_add_eq_two_mul h.support.signed hd
              (hS.subset x.property) (hS.subset y.property) hxy' hxy_sum h2ne
            rcases Sym2.mem_iff.mp hre with rfl | rfl
            · exact one_ne_zero (hlx.symm.trans hplu0)
            · exact one_ne_zero (hly.symm.trans hplu0)
        have hBU_ne : rB ≠ rU := hnot_u rB s(rA, rB) hAB_mem (Sym2.mem_mk_right rA rB)
        have hCU_ne : rC ≠ rU := hnot_u rC s(rC, rD) hCD_mem (Sym2.mem_mk_left rC rD)
        have hAB_sum' : rA.val + rB.val = 2 • lam := (mem_mixedPairs.mp hAB_mem).2
        have hCD_sum' : rC.val + rD.val = 2 • lam := (mem_mixedPairs.mp hCD_mem).2
        have hBC_ne : rB ≠ rC := by
          intro hbc
          have hAD : rA.val = rD.val := add_right_cancel (by rw [hAB_sum', ← hCD_sum', hbc, add_comm])
          exact hABCD (by rw [Subtype.ext hAD, hbc, Sym2.eq_swap])
        have hAC_ne : rA ≠ rC := by
          intro hac
          have hu0 : u = 0 := by
            have := hACu; rw [hac] at this; exact (add_eq_left.mp this.symm)
          exact d.signedRoot_ne ⟨u, hu_s⟩ hu0
        have hDB_ne : rD ≠ rB := by
          intro hdb
          have hu0 : u = 0 := by
            have := hDBu; rw [hdb] at this; exact (add_eq_left.mp this.symm)
          exact d.signedRoot_ne ⟨u, hu_s⟩ hu0
        have hDC_ne : rD ≠ rC := (mem_mixedPairs.mp hCD_mem).1.symm
        have hBA_ne : rB ≠ rA := (mem_mixedPairs.mp hAB_mem).1.symm
        -- Extract coefficient of `m0 = c_{rB} c_{rC} c_{rU}` in `d_Q z = 0`.
        let m0 : SubIndex F S →₀ ℕ :=
          Finsupp.single (Sum.inr rB) 1 + Finsupp.single (Sum.inr rC) 1 + Finsupp.single (Sum.inr rU) 1
        have hntoral : ∀ i : Fin F.rank, m0 (Sum.inl i) = 0 := fun i => by simp [m0]
        have hc0 := congrArg (fun f : subQ (K := K) F S => f.coeff m0) hdz
        rw [coeff_zero'] at hc0
        conv_lhs at hc0 => rw [cycle_two_decomp p h ht hd hS h2ne hz hdz]
        rw [Derivation.map_add, coeff_add'] at hc0
        have hsq0 : ((subD p h ht hS).d (if hl : lam ∈ S then
            C (z.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) * (cVar F S lam hl) ^ 2 else 0)).coeff m0 = 0 := by
          by_cases hl : lam ∈ S
          · rw [dite_eq_left hl, (subD p h ht hS).product,
              show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
              cVar_sq_cycle p h ht hS hl, mul_zero, mul_zero, add_zero, coeff_zero']
          · rw [dite_eq_right hl, map_zero, coeff_zero']
        rw [hsq0, zero_add, subD_sum, MvPolynomial.coeff_sum] at hc0
        -- Compute contribution of each `e ∈ mixedPairs S (2 • lam)` at `m0`.
        have hterm : ∀ e ∈ mixedPairs S (2 • lam),
            ((subD p h ht hS).d (C (z.coeff (pairMonomial S e)) * pairProd F S e)).coeff m0 =
            if e = s(rA, rB) then z.coeff (pairMonomial S s(rA, rB)) * bracketCoeff p h rC.val u
            else if e = s(rC, rD) then z.coeff (pairMonomial S s(rC, rD)) * bracketCoeff p h rB.val u
            else 0 := by
          intro e he
          rw [(subD p h ht hS).product, show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
            mul_zero, add_zero, MvPolynomial.coeff_C_mul]
          induction e using Sym2.ind with
          | _ x y =>
            obtain ⟨hxy_ne, hxy_sum⟩ := mem_mixedPairs.mp he
            rw [coeff_d_pairProd_cubic p h ht hS x y m0 hntoral]
            have hside : ∀ (p₁ p₂ : ↥S), p₁ ≠ p₂ → p₁.val + p₂.val = 2 • lam →
                (∑ e' ∈ mixedPairs S p₂.val,
                  if Finsupp.single (Sum.inr p₁) 1 + pairMonomial S e' = m0 then pairBracket p h e' else 0) =
                if p₁ = rB then bracketCoeff p h rC.val u
                else if p₁ = rC then bracketCoeff p h rB.val u
                else 0 := by
              intro p₁ p₂ hp12 hp12_sum
              by_cases hB : p₁ = rB
              · subst hB
                rw [ite_eq_left rfl]
                have hp2 : p₂ = rA := Subtype.ext (add_right_cancel (by rw [add_comm, hp12_sum, ← hAB_sum']))
                subst hp2
                have hCU_mem : s(rC, rU) ∈ mixedPairs S p₂.val :=
                  mem_mixedPairs.mpr ⟨hCU_ne, hACu.symm⟩
                rw [Finset.sum_eq_single_of_mem s(rC, rU) hCU_mem]
                · have hm_eq : Finsupp.single (Sum.inr p₁ : SubIndex F S) 1 + pairMonomial S s(rC, rU) = m0 := by
                    rw [pairMonomial_mk, ← add_assoc]
                  rw [ite_eq_left hm_eq, pairBracket_mk]
                · intro e' _ hne'
                  rw [ite_eq_right]
                  intro heq
                  apply hne'; apply pairMonomial_injective S
                  have h1 : Finsupp.single (Sum.inr p₁ : SubIndex F S) 1 + pairMonomial S e' =
                      Finsupp.single (Sum.inr p₁) 1 + pairMonomial S s(rC, rU) := by
                    rw [heq, pairMonomial_mk, ← add_assoc]
                  exact add_left_cancel h1
              · by_cases hC : p₁ = rC
                · subst hC
                  rw [ite_eq_right hB, ite_eq_left rfl]
                  have hp2 : p₂ = rD := Subtype.ext (add_left_cancel (by rw [hp12_sum, ← hCD_sum']))
                  subst hp2
                  have hBU_mem : s(rB, rU) ∈ mixedPairs S p₂.val :=
                    mem_mixedPairs.mpr ⟨hBU_ne, hDBu.symm⟩
                  rw [Finset.sum_eq_single_of_mem s(rB, rU) hBU_mem]
                  · have hm_eq : Finsupp.single (Sum.inr p₁ : SubIndex F S) 1 + pairMonomial S s(rB, rU) = m0 := by
                      rw [pairMonomial_mk, ← add_assoc, add_comm (Finsupp.single (Sum.inr p₁) 1)]
                    rw [ite_eq_left hm_eq, pairBracket_mk]
                  · intro e' _ hne'
                    rw [ite_eq_right]
                    intro heq
                    apply hne'; apply pairMonomial_injective S
                    have h1 : Finsupp.single (Sum.inr p₁ : SubIndex F S) 1 + pairMonomial S e' =
                        Finsupp.single (Sum.inr p₁) 1 + pairMonomial S s(rB, rU) := by
                      rw [heq, pairMonomial_mk, ← add_assoc, add_comm (Finsupp.single (Sum.inr p₁) 1)]
                    exact add_left_cancel h1
                · rw [ite_eq_right hB, ite_eq_right hC]
                  have hU : p₁ ≠ rU := hnot_u p₁ s(p₁, p₂) (mem_mixedPairs.mpr ⟨hp12, hp12_sum⟩) (Sym2.mem_mk_left p₁ p₂)
                  refine Finset.sum_eq_zero fun e' _ => ?_
                  rw [ite_eq_right]
                  intro heq
                  have hm1 := congrArg (fun g => g (Sum.inr p₁)) heq
                  simp [m0, Ne.symm hB, Ne.symm hC, Ne.symm hU] at hm1
            rw [hside x y hxy_ne hxy_sum, hside y x hxy_ne.symm (by rw [add_comm]; exact hxy_sum)]
            by_cases hxB : x = rB
            · subst hxB
              have hyA : y = rA := Subtype.ext (add_right_cancel (by rw [add_comm, hxy_sum, ← hAB_sum']))
              subst hyA
              rw [ite_eq_left rfl, ite_eq_right hBA_ne.symm, ite_eq_right hAC_ne, add_zero,
                ite_eq_left Sym2.eq_swap, Sym2.eq_swap]
            · by_cases hxC : x = rC
              · subst hxC
                have hyD : y = rD := Subtype.ext (add_left_cancel (by rw [hxy_sum, ← hCD_sum']))
                subst hyD
                rw [ite_eq_right hxB, ite_eq_left rfl, ite_eq_right hDB_ne, ite_eq_right hDC_ne,
                  add_zero, ite_eq_right hABCD.symm, ite_eq_left rfl]
              · by_cases hyB : y = rB
                · subst hyB
                  have hxA : x = rA := Subtype.ext (add_right_cancel (by rw [hxy_sum, ← hAB_sum']))
                  subst hxA
                  rw [ite_eq_right hxB, ite_eq_right hxC, ite_eq_left rfl, zero_add,
                    ite_eq_left rfl]
                · by_cases hyC : y = rC
                  · subst hyC
                    have hxD : x = rD := Subtype.ext (add_right_cancel (by rw [hxy_sum, add_comm, ← hCD_sum']))
                    subst hxD
                    rw [ite_eq_right hxB, ite_eq_right hxC, ite_eq_right hyB, ite_eq_left rfl,
                      zero_add, ite_eq_right (by rw [Sym2.eq_swap]; exact hABCD.symm),
                      ite_eq_left Sym2.eq_swap, Sym2.eq_swap]
                  · have hneAB : s(x, y) ≠ s(rA, rB) := by
                      intro h'; rw [Sym2.eq_iff] at h'
                      rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact hyB h2
                      · exact hxB h1
                    have hneCD : s(x, y) ≠ s(rC, rD) := by
                      intro h'; rw [Sym2.eq_iff] at h'
                      rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact hxC h1
                      · exact hyC h2
                    rw [ite_eq_right hxB, ite_eq_right hxC, ite_eq_right hyB, ite_eq_right hyC,
                      add_zero, mul_zero, ite_eq_right hneAB, ite_eq_right hneCD]
        rw [Finset.sum_congr rfl hterm] at hc0
        -- Collapse the sum over `mixedPairs S (2 • lam)` to the two distinct elements `s(rA, rB)` and `s(rC, rD)`.
        rw [← Finset.add_sum_erase _ _ hAB_mem,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hABCD.symm, hCD_mem⟩)] at hc0
        have hrest : ∑ e ∈ (mixedPairs S (2 • lam)).erase s(rA, rB) |>.erase s(rC, rD),
            (if e = s(rA, rB) then z.coeff (pairMonomial S s(rA, rB)) * bracketCoeff p h rC.val u
             else if e = s(rC, rD) then z.coeff (pairMonomial S s(rC, rD)) * bracketCoeff p h rB.val u
             else 0) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          obtain ⟨h1, he'⟩ := Finset.mem_erase.mp he
          obtain ⟨h2, _⟩ := Finset.mem_erase.mp he'
          rw [ite_eq_right h2, ite_eq_right h1]
        rw [hrest, add_zero, ite_eq_left rfl, ite_eq_right hABCD.symm, ite_eq_left rfl] at hc0
        exact hc0
      -- Wire up the chosen orientation `(a₁, b₁, c₁, d₁)` from `hor`.
      have hsym_eq : ∀ (x y : ↥S) (p₁ p₂ : F.P), ((p₁ = x.val ∧ p₂ = y.val) ∨ (p₁ = y.val ∧ p₂ = x.val)) →
          ∃ (X Y : ↥S), X.val = p₁ ∧ Y.val = p₂ ∧ s(X, Y) = s(x, y) := by
        intro x y p₁ p₂ h'
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x, y, rfl, rfl, rfl⟩
        · exact ⟨y, x, rfl, rfl, Sym2.eq_swap⟩
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨A, B, hAv, hBv, hAB_eq⟩ := hsym_eq a b a₁ b₁ h1
        obtain ⟨C, D, hCv, hDv, hCD_eq⟩ := hsym_eq c d' c₁ d₁ h2
        have heq := extract A B C D (hAB_eq.symm ▸ he₁) (hCD_eq.symm ▸ he₂)
          (by rw [hAB_eq, hCD_eq]; exact hne) (by rw [hAv, hCv]; exact ha₁_eq)
          (by rw [hDv, hBv]; exact hd₁_eq)
        rw [hAB_eq, hCD_eq, hCv, hBv] at heq
        refine ⟨c₁, b₁, u, hCv ▸ hS.subset C.property, hBv ▸ hS.subset B.property, hu_pos,
          ha₁_eq ▸ hAv ▸ hS.subset A.property, hd₁_eq ▸ hDv ▸ hS.subset D.property,
          hc₁_sub, hb₁_sub, hc₁u_ne, hb₁u_ne, hbrC, hbrB, Or.inl heq⟩
      · obtain ⟨A, B, hAv, hBv, hAB_eq⟩ := hsym_eq c d' a₁ b₁ h1
        obtain ⟨C, D, hCv, hDv, hCD_eq⟩ := hsym_eq a b c₁ d₁ h2
        have heq := extract A B C D (hAB_eq.symm ▸ he₂) (hCD_eq.symm ▸ he₁)
          (by rw [hAB_eq, hCD_eq]; exact hne.symm) (by rw [hAv, hCv]; exact ha₁_eq)
          (by rw [hDv, hBv]; exact hd₁_eq)
        rw [hAB_eq, hCD_eq, hCv, hBv] at heq
        refine ⟨c₁, b₁, u, hCv ▸ hS.subset C.property, hBv ▸ hS.subset B.property, hu_pos,
          ha₁_eq ▸ hAv ▸ hS.subset A.property, hd₁_eq ▸ hDv ▸ hS.subset D.property,
          hc₁_sub, hb₁_sub, hc₁u_ne, hb₁u_ne, hbrC, hbrB, Or.inr heq⟩

/-- **Unconditional vanishing propagation**: if a degree-2 cycle `z ∈ Q(S)_{2, 2λ}` (`d.roots ⊆ S`,
`2λ ≠ 0`) vanishes on ONE mixed pair `e₀ ∈ mixedPairs S (2λ)`, it vanishes on ALL mixed pairs! -/
theorem cycle_two_mixed_zero_of_one_zero (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {lam : F.P} (h2ne : 2 • lam ≠ 0)
    {z : subQ (K := K) F S}
    (hz : z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam))
    (hdz : (subD p h ht hS).d z = 0)
    {e₀ : Sym2 ↥S} (he₀ : e₀ ∈ mixedPairs S (2 • lam))
    (hz0 : z.coeff (pairMonomial S e₀) = 0)
    {e : Sym2 ↥S} (he : e ∈ mixedPairs S (2 • lam)) :
    z.coeff (pairMonomial S e) = 0 := by
  by_cases hee₀ : e = e₀
  · rw [hee₀]; exact hz0
  · obtain ⟨c₁, b₁, u, _, _, _, _, _, _, _, _, _, hbrC, hbrB, hrel⟩ :=
      cycle_two_mixed_coupled p h ht hd hS hpos h2ne hz hdz he₀ he (Ne.symm hee₀)
    rcases hrel with h1 | h2
    · rw [hz0, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right hbrB
    · rw [hz0, zero_mul, add_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_right hbrC

/-- **Unconditional mixed-cycle uniqueness (`dim ≤ 1`)**: given ANY degree-2 cycle
`z₀ ∈ Q(S)_{2, 2λ}` having nonzero coefficient at ONE mixed pair `e₀ ∈ mixedPairs S (2λ)`,
1. `z₀` has NONZERO coefficient at EVERY pair `e ∈ mixedPairs S (2λ)`, and
2. EVERY degree-2 cycle `z ∈ Q(S)_{2, 2λ}` equals `α • c_λ^2 + β • z₀` (omitting `c_λ^2` if `λ ∉ S`)! -/
theorem cycle_two_decomp_of_mixed_witness (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {lam : F.P} (h2ne : 2 • lam ≠ 0)
    {z₀ : subQ (K := K) F S}
    (hz₀ : z₀ ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam))
    (hdz₀ : (subD p h ht hS).d z₀ = 0)
    {e₀ : Sym2 ↥S} (he₀ : e₀ ∈ mixedPairs S (2 • lam))
    (hcoeff₀ : z₀.coeff (pairMonomial S e₀) ≠ 0) :
    (∀ e ∈ mixedPairs S (2 • lam), z₀.coeff (pairMonomial S e) ≠ 0) ∧
    (∀ z : subQ (K := K) F S,
      z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam) →
      (subD p h ht hS).d z = 0 →
      ∃ (β : K),
        z = (if hl : lam ∈ S then
              C ((z - β • z₀).coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) * (cVar F S lam hl) ^ 2
             else 0) + β • z₀) := by
  constructor
  · intro e he hz0
    exact hcoeff₀ (cycle_two_mixed_zero_of_one_zero p h ht hd hS hpos h2ne hz₀ hdz₀ he hz0 he₀)
  · intro z hz hdz
    let β : K := z.coeff (pairMonomial S e₀) * (z₀.coeff (pairMonomial S e₀))⁻¹
    refine ⟨β, ?_⟩
    let w : subQ (K := K) F S := z - β • z₀
    have hw_mem : w ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam) :=
      Submodule.sub_mem _ hz (Submodule.smul_mem _ β hz₀)
    have hdw : (subD p h ht hS).d w = 0 := by
      change (subD p h ht hS).d.toLinearMap (z - β • z₀) = 0
      rw [map_sub, map_smul]; change (subD p h ht hS).d z - β • (subD p h ht hS).d z₀ = 0
      rw [hdz, hdz₀, smul_zero, sub_self]
    have hw_e0 : w.coeff (pairMonomial S e₀) = 0 := by
      change (z - β • z₀).coeff (pairMonomial S e₀) = 0
      rw [sub_eq_add_neg, coeff_add', MvPolynomial.coeff_neg, MvPolynomial.coeff_smul,
        smul_eq_mul, CharTwo.neg_eq]
      dsimp only [β]
      rw [mul_assoc, inv_mul_cancel₀ hcoeff₀, mul_one, twice K]
    have hw_decomp := cycle_two_decomp p h ht hd hS h2ne hw_mem hdw
    have hmix0 : ∑ e ∈ mixedPairs S (2 • lam), C (w.coeff (pairMonomial S e)) * pairProd F S e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      rw [cycle_two_mixed_zero_of_one_zero p h ht hd hS hpos h2ne hw_mem hdw he₀ hw_e0 he,
        map_zero, zero_mul]
    rw [hmix0, add_zero] at hw_decomp
    have heq : z = w + β • z₀ := (sub_add_cancel z (β • z₀)).symm
    conv_lhs => rw [heq, hw_decomp]

/-- **Chevalley basis normalization (`eq:string` at string bottom `a = 0`, `cohomology.tex` L573–575)**:
`[E_{-r}, E_{-u}] = E_{-(r+u)}` whenever `r, u, r + u ∈ Φ`, `r - u ∉ Φ`, `r ≠ u`. -/
def ChevalleyNormalized (p : d.RootGroups) (h : p.RootSpaces) : Prop :=
  ∀ r u : F.P, r ∈ d.signedRoots → u ∈ d.signedRoots →
    r + u ∈ d.signedRoots → r - u ∉ d.signedRoots → r ≠ u →
    bracketCoeff p h r u = 1

/-- **Exact manuscript formula under Chevalley normalization (`prop:parabolic`, Paragraph 5)**:
under `ChevalleyNormalized p h`, all mixed coefficients of any degree-2 cycle `z ∈ Q(S)_{2, 2λ}`
are EQUAL, so `z = α c_λ^2 + β * mixedSum F S (2 • lam)` (the exact unweighted sum
`∑_{{a,b} ⊆ S, a ≠ b, a+b=2λ} c_a c_b`)! -/
theorem cycle_two_mixed_eq_const_mul_mixedSum (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    (hchev : ChevalleyNormalized p h)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {lam : F.P} (h2ne : 2 • lam ≠ 0)
    {z : subQ (K := K) F S}
    (hz : z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam))
    (hdz : (subD p h ht hS).d z = 0) :
    ∀ e₁ ∈ mixedPairs S (2 • lam), ∀ e₂ ∈ mixedPairs S (2 • lam),
      z.coeff (pairMonomial S e₁) = z.coeff (pairMonomial S e₂) := by
  intro e₁ he₁ e₂ he₂
  by_cases h12 : e₁ = e₂
  · rw [h12]
  · obtain ⟨c₁, b₁, u, hc₁, hb₁, hu_pos, hcu, hbu, hc₁_sub, hb₁_sub, hc₁u_ne, hb₁u_ne, _, _, hrel⟩ :=
      cycle_two_mixed_coupled p h ht hd hS hpos h2ne hz hdz he₁ he₂ h12
    have hu_s : u ∈ d.signedRoots := (d.mem_signedRoots u).mpr (Or.inl hu_pos)
    have h1 : bracketCoeff p h c₁ u = 1 := hchev c₁ u hc₁ hu_s hcu hc₁_sub hc₁u_ne
    have h2 : bracketCoeff p h b₁ u = 1 := hchev b₁ u hb₁ hu_s hbu hb₁_sub hb₁u_ne
    rw [h1, h2, mul_one, mul_one] at hrel
    rcases hrel with hsum | hsum
    · exact CharTwo.add_eq_zero.mp hsum
    · exact (CharTwo.add_eq_zero.mp hsum).symm

/-- Corollary: under `ChevalleyNormalized p h`, if there exists ANY degree-2 cycle `z₀ ∈ Q(S)_{2, 2λ}`
with a nonzero mixed coefficient (supplied unconditionally by the Weyl lift in `ParabolicWeylLift`),
then `mixedSum F S (2 • lam)` ITSELF is a cycle (`d_Q(mixedSum) = 0`)! -/
theorem mixedSum_cycle_of_chevalley_and_witness (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    (hchev : ChevalleyNormalized p h)
    {S : Finset F.P} (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    {lam : F.P} (h2ne : 2 • lam ≠ 0)
    {z₀ : subQ (K := K) F S}
    (hz₀ : z₀ ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S (2 • lam))
    (hdz₀ : (subD p h ht hS).d z₀ = 0)
    {e₀ : Sym2 ↥S} (he₀ : e₀ ∈ mixedPairs S (2 • lam))
    (hcoeff₀ : z₀.coeff (pairMonomial S e₀) ≠ 0) :
    (subD p h ht hS).d (mixedSum F S (2 • lam)) = 0 := by
  have hdec := cycle_two_decomp p h ht hd hS h2ne hz₀ hdz₀
  let c : K := z₀.coeff (pairMonomial S e₀)
  have hmix_eq : ∑ e ∈ mixedPairs S (2 • lam), C (z₀.coeff (pairMonomial S e)) * pairProd F S e =
      C c * mixedSum F S (2 • lam) := by
    unfold mixedSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [cycle_two_mixed_eq_const_mul_mixedSum p h ht hd hchev hS hpos h2ne hz₀ hdz₀ e he e₀ he₀]
  rw [hmix_eq] at hdec
  have hd_sq : (subD p h ht hS).d (if hl : lam ∈ S then
      C (z₀.coeff (Finsupp.single (Sum.inr ⟨lam, hl⟩) 2)) * (cVar F S lam hl) ^ 2 else 0) = 0 := by
    by_cases hl : lam ∈ S
    · rw [dite_eq_left hl, (subD p h ht hS).product,
        show (subD p h ht hS).d (C _) = 0 from (subModel p h ht hS).der_C _,
        cVar_sq_cycle p h ht hS hl, mul_zero, mul_zero, add_zero]
    · rw [dite_eq_right hl, map_zero]
  have hd_all := congrArg (subD p h ht hS).d hdec
  rw [hdz₀, map_add, hd_sq, zero_add, (subD p h ht hS).product,
    show (subD p h ht hS).d (C c) = 0 from (subModel p h ht hS).der_C c, mul_zero, add_zero,
    C_mul'] at hd_all
  exact (smul_eq_zero.mp hd_all.symm).resolve_left hcoeff₀

end DegreeTwoAnalysis

end
end CharTwo.Extension2C.ParabolicNonzeroWeights
