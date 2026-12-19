import CharTwo.SymbolIndexSimple
import CharTwo.SymbolOrbitRanksDefect
import CharTwo.SymbolCascadeCommute
import CharTwo.SymbolCascadeInvolution
import CharTwo.LocalRootSpaceRank

/-!
# Weyl involutions, orbit differential ranks, obstruction sets, and lattice criteria

This module establishes the Tier-1 zero-axiom root, lattice, and characteristic-two Lie algebra
theorems for arbitrary Weyl involutions directly on `CharTwo`'s `Flag.Data`:

1. **Weyl involution data** (`WeylInvolution`, `antiFixed`, `fixedLattice`, `r_w`, `a_w`,
   `fixedRoots`, `negatedRoots`, `p_w`): for any involution `w : F.P ≃ₗ[ℤ] F.P` preserving
   `d.signedRoots` and `d.metric`, with `2 * p_w d w + (fixedRoots d w).card = d.signedRoots.card`
   and `p_w d w = d.N - (d.roots.filter (fun α => w α = α)).card`.
2. **Defect index (`eq:defect`)** for every involutive `w : F.P ≃ₗ[ℤ] F.P`:
   2-saturation of `antiFixed w`, inclusions `2 · antiFixed w ≤ (1 - w) P ≤ antiFixed w`,
   finiteness of `antiFixed w ⧸ imageInAntiFixed w`, `a_w w ≤ r_w w`, and
   `Nat.card (antiFixed w ⧸ imageInAntiFixed w) = 2 ^ (r_w w - a_w w)`.
3. **Obstruction set `Ω(w)` (`prop:pairs`, `cor:pairs`)**:
   - The `m ∈ {1, 2, 3}` pairing/metric dichotomy for `ξ = γ + w γ`.
   - Symmetry `ξ ∈ Omega d w ↔ -ξ ∈ Omega d w` and `2 * (Omega d w ∩ d.roots).card = (Omega d w).card`.
   - Closed `A₂` theorem (`{γ, w γ, ξ, -γ, -w γ, -ξ}` closed under root addition).
   - Isolated node theorem (every `ξ ∈ Omega d w` is orthogonal to all `α ∈ fixedRoots d w \ {±ξ}`,
     hence any `ξ ∈ J ∩ Omega d w` for `w = w₀ w_J` fixing `J` is an isolated opposition-fixed node).
   - Characteristic-two Lie-bracket match (`ξ ∈ Omega d w ↔ ∃ γ, ξ = γ + w γ ∧ [E_γ, E_{wγ}] ≠ 0`).
4. **Orbit differential ranks (`lem:ranks`)** for arbitrary `w² = 1`:
   - Group side: `Module.finrank K (LinearMap.range (LinearMap.id - localAd n_w)) = p_w d w + a_w w`
     for every lift `n_w : G.Point K` implementing `w` with `n_w ^ 2 = 1`, including the explicit
     cascade lift `cascadeLift`.
   - Lie side: `Module.finrank K (LinearMap.range (G.model.ad (cascadeSumVec p C))) = p_w d w + a_w w`
     for every strongly orthogonal cascade `C` of `R(w)` expanding `w`.
5. **Lattice obstruction theorems**:
   - `coroot_indep_forces_long_in_cascade` (`thm:exponential`, L2053–2056)
   - `defect_zero_no_adjacent_fixed` (`cor:square-index`, L2383–2386)
   - `smooth_lattice_dichotomy` (`cor:smooth`, L2434–2440)
-/

namespace CharTwo.Extension.WeylInvolutions
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.OrbitLattice
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000

section SignedRootsAndMetrics

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

/-- Signed coroot `α^∨` extended to all signed roots: equals `d.coroot α` on positive roots
and `-d.coroot (-α)` on negative roots. -/
def signedCoroot (α : F.P) : F.Y := by
  classical
  exact if α ∈ d.roots then d.coroot α else -d.coroot (-α)

/-- Root reflection extended to all signed roots. -/
def signedReflection (α : F.P) : Module.End ℤ F.P where
  toFun x := x - Lattice.pair x (signedCoroot d α) • α
  map_add' x y := by rw [add_pair, add_smul, add_sub_add_comm]
  map_smul' z x := by rw [smul_pair, mul_smul, smul_sub]; rfl

theorem pair_neg (a b : F.P) : Lattice.pair a (-b) = -Lattice.pair a b := by
  simp only [Lattice.pair, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem pair_sub (a b c : F.P) : Lattice.pair a (b - c) = Lattice.pair a b - Lattice.pair a c := by
  simp only [Lattice.pair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pair_smul (a : F.P) (z : ℤ) (b : F.P) :
    Lattice.pair a (z • b) = z * Lattice.pair a b := by
  simp only [Lattice.pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem signedCoroot_of_mem_roots {α : F.P} (hα : α ∈ d.roots) :
    signedCoroot d α = d.coroot α := by
  classical
  simp [signedCoroot, hα]

theorem signedCoroot_of_neg_mem_roots {d : F.Data} (hs : d.Signed) {α : F.P}
    (hα : -α ∈ d.roots) : signedCoroot d α = -d.coroot (-α) := by
  classical
  have hn : α ∉ d.roots := fun h => hs.asymmetric hα (by rwa [neg_neg])
  simp [signedCoroot, hn]

theorem signedCoroot_neg {d : F.Data} (hs : d.Signed) {α : F.P} (hα : α ∈ d.signedRoots) :
    signedCoroot d (-α) = -signedCoroot d α := by
  rcases (d.mem_signedRoots α).mp hα with h | h
  · rw [signedCoroot_of_mem_roots d h, signedCoroot_of_neg_mem_roots hs (by rwa [neg_neg]),
      neg_neg]
  · rw [signedCoroot_of_neg_mem_roots hs h, signedCoroot_of_mem_roots d h, neg_neg]

theorem pair_signedCoroot_self {d : F.Data} (hs : d.Signed) {α : F.P} (hα : α ∈ d.signedRoots) :
    Lattice.pair α (signedCoroot d α) = 2 := by
  rcases (d.mem_signedRoots α).mp hα with h | h
  · rw [signedCoroot_of_mem_roots d h, (d.reflection α h).1]
  · rw [signedCoroot_of_neg_mem_roots hs h, pair_neg, ← neg_pair, (d.reflection (-α) h).1]

theorem signedReflection_apply (α x : F.P) :
    signedReflection d α x = x - Lattice.pair x (signedCoroot d α) • α := rfl

theorem signedReflection_eq_rootReflection {α : F.P} (hα : α ∈ d.roots) :
    signedReflection d α = d.rootReflection α := by
  apply LinearMap.ext
  intro x
  rw [signedReflection_apply, signedCoroot_of_mem_roots d hα, d.reflection_apply]

theorem signedReflection_eq_rootReflection_neg {d : F.Data} (hs : d.Signed) {α : F.P}
    (hα : -α ∈ d.roots) : signedReflection d α = d.rootReflection (-α) := by
  apply LinearMap.ext
  intro x
  rw [signedReflection_apply, signedCoroot_of_neg_mem_roots hs hα, d.reflection_apply,
    pair_neg, neg_smul, smul_neg]

theorem signedReflection_mem_signedRoots {d : F.Data} (hs : d.Signed) {α β : F.P}
    (hα : α ∈ d.signedRoots) (hβ : β ∈ d.signedRoots) :
    signedReflection d α β ∈ d.signedRoots := by
  rcases (d.mem_signedRoots α).mp hα with h | h
  · rw [signedReflection_eq_rootReflection d h]
    exact hs.reflect h hβ
  · rw [signedReflection_eq_rootReflection_neg hs h]
    exact hs.reflect h hβ

theorem signedReflection_self {d : F.Data} (hs : d.Signed) {α : F.P} (hα : α ∈ d.signedRoots) :
    signedReflection d α α = -α := by
  rw [signedReflection_apply, pair_signedCoroot_self hs hα,
    show (2 : ℤ) = 1 + 1 from rfl, add_smul, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

theorem signedReflection_involutive {d : F.Data} (hs : d.Signed) {α : F.P}
    (hα : α ∈ d.signedRoots) (x : F.P) :
    signedReflection d α (signedReflection d α x) = x := by
  rcases (d.mem_signedRoots α).mp hα with h | h
  · rw [signedReflection_eq_rootReflection d h]
    exact DFunLike.congr_fun (d.reflection_involution α h) x
  · rw [signedReflection_eq_rootReflection_neg hs h]
    exact DFunLike.congr_fun (d.reflection_involution (-α) h) x

variable [Infinite K]

theorem metric_add_right (x y z : F.P) :
    d.metric x (y + z) = d.metric x y + d.metric x z := by
  rw [d.metric_symm, d.index_metric_add, d.metric_symm, d.metric_symm z]

theorem metric_sub_right (x y z : F.P) :
    d.metric x (y - z) = d.metric x y - d.metric x z := by
  rw [d.metric_symm, d.metric_sub, d.metric_symm, d.metric_symm z]

theorem metric_neg_right (x y : F.P) : d.metric x (-y) = -d.metric x y := by
  rw [d.metric_symm, d.metric_neg, d.metric_symm]

theorem metric_smul_right (n : ℤ) (x y : F.P) :
    d.metric x (n • y) = n * d.metric x y := by
  rw [d.metric_symm, d.metric_smul, d.metric_symm]

theorem metric_eq_zero_iff (x : F.P) : d.metric x x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [Data.metric]⟩
  by_contra hne
  exact (d.metric_pos hne).ne' h

theorem metric_pair_signed {d : F.Data} (hs : d.Signed) {α : F.P} (hα : α ∈ d.signedRoots)
    (x : F.P) : Lattice.pair x (signedCoroot d α) * d.metric α α = 2 * d.metric x α := by
  rcases (d.mem_signedRoots α).mp hα with h | h
  · rw [signedCoroot_of_mem_roots d h]
    exact d.metric_pair h x
  · rw [signedCoroot_of_neg_mem_roots hs h, pair_neg, neg_mul]
    have hm := d.metric_pair h x
    rw [d.metric_neg, metric_neg_right, neg_neg, metric_neg_right] at hm
    omega

theorem signedReflection_metric {d : F.Data} (hs : d.Signed) {α : F.P}
    (hα : α ∈ d.signedRoots) (x y : F.P) :
    d.metric (signedReflection d α x) (signedReflection d α y) = d.metric x y := by
  rcases (d.mem_signedRoots α).mp hα with h | h
  · rw [signedReflection_eq_rootReflection d h]
    exact d.metric_invariant h x y
  · rw [signedReflection_eq_rootReflection_neg hs h]
    exact d.metric_invariant h x y

theorem signedRoot_metric_pos {d : F.Data} {α : F.P} (hα : α ∈ d.signedRoots) :
    0 < d.metric α α :=
  d.metric_pos (d.signedRoot_ne ⟨α, hα⟩)

theorem pair_zero_iff_signed {d : F.Data} (hs : d.Signed) {α β : F.P}
    (hα : α ∈ d.signedRoots) (hβ : β ∈ d.signedRoots) :
    Lattice.pair α (signedCoroot d β) = 0 ↔ Lattice.pair β (signedCoroot d α) = 0 := by
  have h1 := (signedRoot_metric_pos hα).ne'
  have h2 := (signedRoot_metric_pos hβ).ne'
  rw [← mul_eq_zero_iff_right h2, metric_pair_signed hs hβ, d.metric_symm,
    ← metric_pair_signed hs hα, mul_eq_zero_iff_right h1]

theorem pair_mul_pair_eq_four_metric_sq {d : F.Data} (hs : d.Signed) {α β : F.P}
    (hα : α ∈ d.signedRoots) (hβ : β ∈ d.signedRoots) :
    Lattice.pair α (signedCoroot d β) * Lattice.pair β (signedCoroot d α) *
      (d.metric α α * d.metric β β) = 4 * (d.metric α β) ^ 2 := by
  have h1 := metric_pair_signed hs hβ α
  have h2 := metric_pair_signed hs hα β
  rw [d.metric_symm β α] at h2
  calc
    Lattice.pair α (signedCoroot d β) * Lattice.pair β (signedCoroot d α) *
        (d.metric α α * d.metric β β)
      = (Lattice.pair α (signedCoroot d β) * d.metric β β) *
        (Lattice.pair β (signedCoroot d α) * d.metric α α) := by ring
    _ = (2 * d.metric α β) * (2 * d.metric α β) := by rw [h1, h2]
    _ = 4 * (d.metric α β) ^ 2 := by ring

/-- Cauchy-Schwarz metric identity for any two lattice vectors. -/
theorem metric_cauchy_schwarz (x y : F.P) :
    d.metric (d.metric y y • x - d.metric x y • y) (d.metric y y • x - d.metric x y • y) =
      d.metric y y * (d.metric x x * d.metric y y - (d.metric x y) ^ 2) := by
  rw [d.metric_sub, metric_sub_right, metric_sub_right,
    d.metric_smul, d.metric_smul, d.metric_smul, d.metric_smul,
    metric_smul_right, metric_smul_right, metric_smul_right, metric_smul_right,
    d.metric_symm y x]
  ring

omit [Infinite K] in
/-- In a reduced signed root system, no double of a signed root is a signed root. -/
theorem noDouble_signed {d : F.Data} (hs : d.Signed) (hd : d.NoDouble) {x : F.P}
    (hx : x ∈ d.signedRoots) : (2 : ℤ) • x ∉ d.signedRoots := by
  intro h2x
  have h2eq : (2 : ℤ) • x = x + x := two_zsmul x
  rw [h2eq] at h2x
  rcases (d.mem_signedRoots x).mp hx with hx' | hx'
  · rcases (d.mem_signedRoots _).mp h2x with h2' | h2'
    · exact hd x hx' h2'
    · have hmem : -x ∈ AddSubmonoid.closure (d.roots : Set F.P) := by
        have h1 := AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hx')
          (AddSubmonoid.subset_closure h2')
        have heq : x + -(x + x) = -x := by abel
        rwa [heq] at h1
      exact hs.no_negative hx' hmem
  · rcases (d.mem_signedRoots _).mp h2x with h2' | h2'
    · have hmem : -(-x) ∈ AddSubmonoid.closure (d.roots : Set F.P) := by
        have h1 := AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hx')
          (AddSubmonoid.subset_closure h2')
        have heq : -x + (x + x) = -(-x) := by abel
        rwa [heq] at h1
      exact hs.no_negative hx' hmem
    · have heq : -(x + x) = -x + -x := by abel
      rw [heq] at h2'
      exact hd (-x) hx' h2'

/-- For any two non-proportional signed roots in a reduced root system, the product of their
Cartan integers lies in `{0, 1, 2, 3}`. -/
theorem pair_mul_pair_bounds {d : F.Data} (hs : d.Signed) (hd : d.NoDouble) {α β : F.P}
    (hα : α ∈ d.signedRoots) (hβ : β ∈ d.signedRoots) (hne : α ≠ β) (hneg : α ≠ -β) :
    0 ≤ Lattice.pair α (signedCoroot d β) * Lattice.pair β (signedCoroot d α) ∧
    Lattice.pair α (signedCoroot d β) * Lattice.pair β (signedCoroot d α) ≤ 3 := by
  set p := Lattice.pair α (signedCoroot d β)
  set q := Lattice.pair β (signedCoroot d α)
  have hma := signedRoot_metric_pos hα
  have hmb := signedRoot_metric_pos hβ
  have hprod := pair_mul_pair_eq_four_metric_sq hs hα hβ
  have hnonneg : 0 ≤ p * q := by
    have h4 : 0 ≤ p * q * (d.metric α α * d.metric β β) := by
      rw [hprod]; positivity
    exact nonneg_of_mul_nonneg_left h4 (mul_pos hma hmb)
  refine ⟨hnonneg, ?_⟩
  have hlin : d.metric β β • α - d.metric α β • β ≠ 0 := by
    intro h0
    have hsub := sub_eq_zero.mp h0
    have hp := metric_pair_signed hs hβ α
    have h2 : (2 : ℤ) • α = p • β := by
      have hsc : d.metric β β • ((2 : ℤ) • α) = d.metric β β • (p • β) := by
        rw [smul_comm, hsub, smul_smul, smul_smul]
        congr 1
        linarith
      exact smul_right_injective F.P hmb.ne' hsc
    have hpq : p * q = 4 := by
      have hcs := metric_cauchy_schwarz d α β
      rw [h0, show d.metric 0 0 = 0 from by simp [Data.metric]] at hcs
      have heq : (d.metric α β) ^ 2 = d.metric α α * d.metric β β := by
        have := (mul_eq_zero.mp hcs.symm).resolve_left hmb.ne'
        linarith
      rw [heq] at hprod
      exact mul_right_cancel₀ (mul_pos hma hmb).ne' (by linarith)
    have hp_cases : p = 1 ∨ p = -1 ∨ p = 2 ∨ p = -2 ∨ p = 4 ∨ p = -4 := by
      have habs : p.natAbs ∣ 4 := by
        refine ⟨q.natAbs, ?_⟩
        have := congrArg Int.natAbs hpq
        simpa [Int.natAbs_mul] using this.symm
      have hle : p.natAbs ≤ 4 := Nat.le_of_dvd (by decide) habs
      have hne0 : p ≠ 0 := fun h => by rw [h, zero_mul] at hpq; omega
      have hne3 : p.natAbs ≠ 3 := fun h => by rw [h] at habs; norm_num at habs
      omega
    rcases hp_cases with hpv | hpv | hpv | hpv | hpv | hpv
    · rw [hpv, one_smul] at h2; exact noDouble_signed hs hd hα (h2 ▸ hβ)
    · rw [hpv, neg_one_smul] at h2; exact noDouble_signed hs hd hα (h2 ▸ signed_neg hβ)
    · rw [hpv] at h2; exact hne (smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0) h2)
    · rw [hpv] at h2
      have h2' : (2 : ℤ) • α = (2 : ℤ) • (-β) := by simpa [smul_neg, neg_smul] using h2
      exact hneg (smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0) h2')
    · rw [hpv] at h2
      have : α = (2 : ℤ) • β := smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0) (by
        change (2 : ℤ) • α = (2 : ℤ) • ((2 : ℤ) • β)
        rw [h2, smul_smul]; norm_num)
      exact noDouble_signed hs hd hβ (this ▸ hα)
    · rw [hpv] at h2
      have : -α = (2 : ℤ) • β := smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0) (by
        change (2 : ℤ) • (-α) = (2 : ℤ) • ((2 : ℤ) • β)
        rw [smul_neg, h2, smul_smul]; norm_num)
      exact noDouble_signed hs hd hβ (this ▸ signed_neg hα)
  have hpos := d.metric_pos hlin
  rw [metric_cauchy_schwarz] at hpos
  have hlt : (d.metric α β) ^ 2 < d.metric α α * d.metric β β := by
    have := pos_of_mul_pos_right hpos hmb.le
    linarith
  have hlt4 : p * q < 4 := by
    by_contra! hge
    have h1 : 4 * (d.metric α α * d.metric β β) ≤ p * q * (d.metric α α * d.metric β β) :=
      mul_le_mul_of_nonneg_right hge (mul_pos hma hmb).le
    rw [hprod] at h1
    linarith
  omega

/-- For any two non-proportional signed roots, `|⟨α, β^∨⟩| ≤ 3`. -/
theorem abs_pair_le_three {d : F.Data} (hs : d.Signed) (hd : d.NoDouble) {α β : F.P}
    (hα : α ∈ d.signedRoots) (hβ : β ∈ d.signedRoots) :
    -3 ≤ Lattice.pair α (signedCoroot d β) ∧ Lattice.pair α (signedCoroot d β) ≤ 3 := by
  by_cases h1 : α = β
  · subst h1; rw [pair_signedCoroot_self hs hα]; omega
  by_cases h2 : α = -β
  · subst h2; rw [neg_pair, pair_signedCoroot_self hs hβ]; omega
  have hb := pair_mul_pair_bounds hs hd hα hβ h1 h2
  by_cases hz : Lattice.pair α (signedCoroot d β) = 0
  · omega
  have hqz : Lattice.pair β (signedCoroot d α) ≠ 0 :=
    mt (pair_zero_iff_signed hs hα hβ).mpr hz
  have hq_ge : 1 ≤ |Lattice.pair β (signedCoroot d α)| := by
    have := abs_pos.mpr hqz; omega
  have hmul : |Lattice.pair α (signedCoroot d β)| * |Lattice.pair β (signedCoroot d α)| ≤ 3 := by
    rw [← abs_mul, abs_of_nonneg hb.1]; exact hb.2
  have hp_le : |Lattice.pair α (signedCoroot d β)| ≤ 3 := by
    nlinarith [abs_nonneg (Lattice.pair α (signedCoroot d β))]
  exact abs_le.mp hp_le

/-- If two non-proportional signed roots have both Cartan pairings even, both vanish.
(Works without `NoDouble` whenever the Cauchy-Schwarz vector is nonzero; here stated in full
generality under `NoDouble`, plus a `NoDouble`-free version for distinct simple roots below.) -/
theorem pair_eq_zero_of_even_pairings {d : F.Data} (hs : d.Signed) (hd : d.NoDouble) {α β : F.P}
    (hα : α ∈ d.signedRoots) (hβ : β ∈ d.signedRoots) (hne : α ≠ β) (hneg : α ≠ -β)
    (he1 : Even (Lattice.pair α (signedCoroot d β)))
    (he2 : Even (Lattice.pair β (signedCoroot d α))) :
    Lattice.pair α (signedCoroot d β) = 0 ∧ Lattice.pair β (signedCoroot d α) = 0 := by
  obtain ⟨k, hk⟩ := he1
  obtain ⟨l, hl⟩ := he2
  have hb := pair_mul_pair_bounds hs hd hα hβ hne hneg
  have h4 : 4 * (k * l) = Lattice.pair α (signedCoroot d β) * Lattice.pair β (signedCoroot d α) := by
    rw [hk, hl]; ring
  have hkl : k * l = 0 := by omega
  rcases mul_eq_zero.mp hkl with rfl | rfl
  · have h0 : Lattice.pair α (signedCoroot d β) = 0 := by omega
    exact ⟨h0, (pair_zero_iff_signed hs hα hβ).mp h0⟩
  · have h0 : Lattice.pair β (signedCoroot d α) = 0 := by omega
    exact ⟨(pair_zero_iff_signed hs hα hβ).mpr h0, h0⟩

/-- Distinct simple roots have nonpositive Cartan pairing (needing only `d.Signed`). -/
theorem simple_obtuse_of_signed {d : F.Data} (hs : d.Signed) {α β : F.P}
    (hα : α ∈ simpleRoots d.roots) (hβ : β ∈ simpleRoots d.roots) (hne : α ≠ β) :
    Lattice.pair α (d.coroot β) ≤ 0 := by
  by_contra! hp
  have hαr := (mem_simpleRoots.mp hα).1
  have hβr := (mem_simpleRoots.mp hβ).1
  have hq := (d.pair_positive_iff hαr hβr).mp hp
  have hdiff : α - β ∈ d.roots ∨ β - α ∈ d.roots := by
    by_cases e : Lattice.pair α (d.coroot β) = 1
    · have h := hs β hβr α hαr
      rwa [d.reflection_apply, e, one_smul, neg_sub] at h
    by_cases f : Lattice.pair β (d.coroot α) = 1
    · have h := hs α hαr β hβr
      rw [d.reflection_apply, f, one_smul, neg_sub] at h
      exact h.symm
    have h1 := d.metric_pair hβr α
    have h2 := d.metric_pair hαr β
    have hka := mul_le_mul_of_nonneg_right (show 2 ≤ Lattice.pair α (d.coroot β) by omega)
      (d.metric_nonneg β)
    have hkb := mul_le_mul_of_nonneg_right (show 2 ≤ Lattice.pair β (d.coroot α) by omega)
      (d.metric_nonneg α)
    have hd := d.metric_pos (sub_ne_zero.mpr hne)
    rw [d.metric_sub, d.metric_symm α (α - β), d.metric_sub, d.metric_symm β (α - β),
      d.metric_sub] at hd
    omega
  rcases hdiff with h | h
  · exact (mem_simpleRoots.mp hα).2 _ h _ hβr (sub_add_cancel _ _)
  · exact (mem_simpleRoots.mp hβ).2 _ h _ hαr (sub_add_cancel _ _)

/-- `NoDouble`-free version of `pair_mul_pair_bounds` for distinct simple roots. -/
theorem simple_pair_mul_pair_bounds {d : F.Data} (hs : d.Signed) {α β : F.P}
    (hα : α ∈ simpleRoots d.roots) (hβ : β ∈ simpleRoots d.roots) (hne : α ≠ β) :
    0 ≤ Lattice.pair α (d.coroot β) * Lattice.pair β (d.coroot α) ∧
    Lattice.pair α (d.coroot β) * Lattice.pair β (d.coroot α) ≤ 3 := by
  have hαr := (mem_simpleRoots.mp hα).1
  have hβr := (mem_simpleRoots.mp hβ).1
  have hαs : α ∈ d.signedRoots := (d.mem_signedRoots _).mpr (Or.inl hαr)
  have hβs : β ∈ d.signedRoots := (d.mem_signedRoots _).mpr (Or.inl hβr)
  have hma := signedRoot_metric_pos hαs
  have hmb := signedRoot_metric_pos hβs
  have hprod := pair_mul_pair_eq_four_metric_sq hs hαs hβs
  rw [signedCoroot_of_mem_roots d hαr, signedCoroot_of_mem_roots d hβr] at hprod
  have hnonneg : 0 ≤ Lattice.pair α (d.coroot β) * Lattice.pair β (d.coroot α) :=
    nonneg_of_mul_nonneg_left (by rw [hprod]; positivity) (mul_pos hma hmb)
  refine ⟨hnonneg, ?_⟩
  have hobt : Lattice.pair α (d.coroot β) ≤ 0 := simple_obtuse_of_signed hs hα hβ hne
  have hmle : d.metric α β ≤ 0 := by
    have := d.metric_pair hβr α
    nlinarith
  have hlin : d.metric β β • α - d.metric α β • β ≠ 0 := by
    intro h0
    have hht := congrArg d.height h0
    rw [d.height_zero, height, sub_pair, smul_pair, smul_pair] at hht
    have ha_pos : 0 < d.height α := hs.positive α hαr
    have hb_pos : 0 < d.height β := hs.positive β hβr
    change d.metric β β * d.height α - d.metric α β * d.height β = 0 at hht
    nlinarith
  have hpos := d.metric_pos hlin
  rw [metric_cauchy_schwarz] at hpos
  have hlt : (d.metric α β) ^ 2 < d.metric α α * d.metric β β := by
    have := pos_of_mul_pos_right hpos hmb.le
    linarith
  have hlt4 : Lattice.pair α (d.coroot β) * Lattice.pair β (d.coroot α) < 4 := by
    by_contra! hge
    have h1 := mul_le_mul_of_nonneg_right hge (mul_pos hma hmb).le
    rw [hprod] at h1
    linarith
  omega

end SignedRootsAndMetrics

/-! ## Section 1 & 2: Arbitrary Weyl involutions and `eq:defect` -/

section ArbitraryWeylInvolution

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- Anti-invariant sublattice `P_w = ker(1 + w)` of `F.P`. -/
def antiFixed (w : F.P ≃ₗ[ℤ] F.P) : Submodule ℤ F.P :=
  LinearMap.ker (LinearMap.id + w.toLinearMap)

/-- Fixed sublattice `P^w = ker(1 - w)` of `F.P`. -/
def fixedLattice (w : F.P ≃ₗ[ℤ] F.P) : Submodule ℤ F.P :=
  LinearMap.ker (LinearMap.id - w.toLinearMap)

/-- Integral matrix of `1 - w` in the standard coordinates on `F.P`. -/
def diffMatrix (w : F.P ≃ₗ[ℤ] F.P) : Matrix (Fin F.rank) (Fin F.rank) ℤ :=
  LinearMap.toMatrix' (LinearMap.id - w.toLinearMap)

/-- Reduction of `1 - w` to any field `L`. -/
def diffOnField (w : F.P ≃ₗ[ℤ] F.P) (L : Type) [Field L] :
    (Fin F.rank → L) →ₗ[L] (Fin F.rank → L) :=
  ((diffMatrix w).map (Int.castRingHom L)).mulVecLin

/-- Reduction of `1 - w` modulo 2 on `P / 2P ≃ (Fin F.rank → ZMod 2)`. -/
def diffMod2 (w : F.P ≃ₗ[ℤ] F.P) :
    (Fin F.rank → ZMod 2) →ₗ[ZMod 2] (Fin F.rank → ZMod 2) :=
  diffOnField w (ZMod 2)

/-- Anti-invariant rank `r(w) = rk_ℤ P_w`. -/
def r_w (w : F.P ≃ₗ[ℤ] F.P) : ℕ :=
  Module.finrank ℤ (antiFixed w)

/-- Mod-2 differential rank `a(w) = rk_{𝔽₂}(1 - w | P / 2P)`. -/
def a_w (w : F.P ≃ₗ[ℤ] F.P) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (diffMod2 w))

/-- The image `(1 - w) P` viewed as a submodule of `P_w = antiFixed w`. -/
def imageInAntiFixed (w : F.P ≃ₗ[ℤ] F.P) : Submodule ℤ (antiFixed w) :=
  (LinearMap.range (LinearMap.id - w.toLinearMap)).comap (antiFixed w).subtype

theorem mem_antiFixed (w : F.P ≃ₗ[ℤ] F.P) (x : F.P) : x ∈ antiFixed w ↔ w x = -x := by
  change x + w x = 0 ↔ w x = -x
  exact ⟨fun h => eq_neg_of_add_eq_zero_right h, fun h => by rw [h, add_neg_cancel]⟩

theorem mem_fixedLattice (w : F.P ≃ₗ[ℤ] F.P) (x : F.P) : x ∈ fixedLattice w ↔ w x = x := by
  change x - w x = 0 ↔ w x = x
  rw [sub_eq_zero, eq_comm]

theorem diffMatrix_mulVec (w : F.P ≃ₗ[ℤ] F.P) (x : F.P) :
    (diffMatrix w).mulVec x = x - w x :=
  LinearMap.toMatrix'_mulVec (LinearMap.id - w.toLinearMap) x

theorem diffMod2_reduce (w : F.P ≃ₗ[ℤ] F.P) (x : F.P) :
    diffMod2 w (OrbitLattice.reduce x) = OrbitLattice.reduce (x - w x) := by
  have h : diffMod2 w (OrbitLattice.reduce x) =
      OrbitLattice.reduce ((diffMatrix w).mulVecLin x) :=
    OrbitLattice.reduce_mulVec (diffMatrix w) x
  rw [h, Matrix.mulVecLin_apply, diffMatrix_mulVec]

theorem diffOnField_rank (w : F.P ≃ₗ[ℤ] F.P) (L : Type) [Field L] [CharP L 2] :
    Module.finrank L (LinearMap.range (diffOnField w L)) = a_w w :=
  OrbitLattice.rank_mod_two (diffMatrix w) L

/-! ### `eq:defect` for EVERY involutive `w : F.P ≃ₗ[ℤ] F.P` -/

/-- `antiFixed w` is 2-saturated in `F.P`. -/
theorem antiFixed_two_saturated (w : F.P ≃ₗ[ℤ] F.P) (x : F.P)
    (hx : x + x ∈ antiFixed w) : x ∈ antiFixed w := by
  rw [mem_antiFixed] at hx ⊢
  rw [map_add, neg_add] at hx
  funext i
  have hi := congrFun hx i
  simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
  omega

/-- `(1 - w) P ≤ antiFixed w`. -/
theorem sub_apply_mem_antiFixed (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) (x : F.P) :
    x - w x ∈ antiFixed w := by
  rw [mem_antiFixed, map_sub, hw x, neg_sub]

/-- `(1 - w) P ≤ antiFixed w` as submodules. -/
theorem range_sub_le_antiFixed (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    LinearMap.range (LinearMap.id - w.toLinearMap) ≤ antiFixed w := by
  rintro _ ⟨x, rfl⟩
  exact sub_apply_mem_antiFixed w hw x

/-- `2 · antiFixed w ≤ (1 - w) P`. -/
theorem two_smul_mem_imageInAntiFixed (w : F.P ≃ₗ[ℤ] F.P) (x : antiFixed w) :
    x + x ∈ imageInAntiFixed w := by
  refine ⟨x.val, ?_⟩
  change x.val - w x.val = x.val + x.val
  rw [(mem_antiFixed w x.val).mp x.property, sub_neg_eq_add]

theorem doubles_le_imageInAntiFixed (w : F.P ≃ₗ[ℤ] F.P) :
    doubles (antiFixed w) ≤ imageInAntiFixed w := by
  intro x hx
  obtain ⟨y, rfl⟩ := (mem_doubles _ x).mp hx
  exact two_smul_mem_imageInAntiFixed w y

/-- `antiFixed w ⧸ (1 - w) P` is 2-torsion. -/
theorem defect_two_torsion (w : F.P ≃ₗ[ℤ] F.P)
    (z : ↥(antiFixed w) ⧸ imageInAntiFixed w) : z + z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact two_smul_mem_imageInAntiFixed w x

theorem doubles_comap_antiFixed (w : F.P ≃ₗ[ℤ] F.P) :
    (doubles F.P).comap (antiFixed w).subtype = doubles (antiFixed w) := by
  ext x
  change x.val ∈ doubles F.P ↔ x ∈ doubles (antiFixed w)
  rw [mem_doubles, mem_doubles]
  constructor
  · rintro ⟨y, hy⟩
    have h : y + y ∈ antiFixed w := hy ▸ x.property
    exact ⟨⟨y, antiFixed_two_saturated w y h⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩

theorem antiFixed_reduction_zero (w : F.P ≃ₗ[ℤ] F.P) (x : antiFixed w) :
    OrbitLattice.reduce x.val = 0 ↔ x ∈ doubles (antiFixed w) := by
  rw [← doubles_comap_antiFixed w, reduce_zero]
  exact (mem_doubles F.P x.val).symm

/-- Reduction modulo 2 from `(1 - w) P ⊆ P_w` onto `range (diffMod2 w)`. -/
def diffReduction (w : F.P ≃ₗ[ℤ] F.P) :
    imageInAntiFixed w →ₗ[ℤ] LinearMap.range (diffMod2 w) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x => ⟨OrbitLattice.reduce x.val.val, by
      obtain ⟨a, ha⟩ := x.property
      exact ⟨OrbitLattice.reduce a, (diffMod2_reduce w a).trans (congrArg OrbitLattice.reduce ha)⟩⟩
    map_zero' := Subtype.ext (map_zero (reduceLinear (Fin F.rank)))
    map_add' := fun x y => Subtype.ext (map_add (reduceLinear _) x.val.val y.val.val)
  }

theorem diffReduction_surjective (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    Function.Surjective (diffReduction w) := by
  rintro ⟨_, y, rfl⟩
  obtain ⟨a, rfl⟩ := reduce_surjective y
  exact ⟨⟨⟨a - w a, sub_apply_mem_antiFixed w hw a⟩, ⟨a, rfl⟩⟩,
    Subtype.ext (diffMod2_reduce w a).symm⟩

theorem diffReduction_ker (w : F.P ≃ₗ[ℤ] F.P) :
    LinearMap.ker (diffReduction w) =
      (doubles (antiFixed w)).comap (imageInAntiFixed w).subtype := by
  ext x
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  exact antiFixed_reduction_zero w x.val

def diffReductionEquiv (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    (imageInAntiFixed w ⧸ (doubles (antiFixed w)).comap (imageInAntiFixed w).subtype) ≃ₗ[ℤ]
      LinearMap.range (diffMod2 w) :=
  (Submodule.quotEquivOfEq _ _ (diffReduction_ker w).symm).trans
    ((diffReduction w).quotKerEquivOfSurjective (diffReduction_surjective w hw))

theorem diff_reduced_index (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    Nat.card (imageInAntiFixed w ⧸ (doubles (antiFixed w)).comap (imageInAntiFixed w).subtype) =
      2 ^ a_w w := by
  let := Fintype.ofFinite (LinearMap.range (diffMod2 w))
  rw [Nat.card_congr (diffReductionEquiv w hw).toEquiv, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rfl

theorem defect_index_mul (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    2 ^ a_w w * Nat.card (↥(antiFixed w) ⧸ imageInAntiFixed w) = 2 ^ r_w w := by
  rw [← diff_reduced_index w hw, index_mul _ _ _ (doubles_le_imageInAntiFixed w), doubles_index]
  rfl

/-- `a(w) ≤ r(w)` for every involution `w`. -/
theorem a_w_le_r_w (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) : a_w w ≤ r_w w := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact Nat.le_of_dvd (by positivity) ⟨_, (defect_index_mul w hw).symm⟩

/-- **`eq:defect` for EVERY Weyl involution `w² = 1`**:
`[P_w : (1 - w) P] = 2 ^ (r(w) - a(w))`. -/
theorem defect_card (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    Nat.card (↥(antiFixed w) ⧸ imageInAntiFixed w) = 2 ^ (r_w w - a_w w) := by
  apply Nat.mul_left_cancel (by positivity : 0 < 2 ^ a_w w)
  rw [defect_index_mul w hw, ← pow_add, Nat.add_sub_of_le (a_w_le_r_w w hw)]

/-- `antiFixed w ⧸ (1 - w) P` is finite. -/
theorem defect_finite (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    Finite (↥(antiFixed w) ⧸ imageInAntiFixed w) := by
  apply Nat.finite_of_card_ne_zero
  rw [defect_card w hw]
  positivity

/-- Defect vanishes iff `(1 - w) P = P_w`. -/
theorem defect_eq_zero_iff (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    r_w w - a_w w = 0 ↔ LinearMap.range (LinearMap.id - w.toLinearMap) = antiFixed w := by
  have hmap : (imageInAntiFixed w).map (antiFixed w).subtype =
      LinearMap.range (LinearMap.id - w.toLinearMap) := by
    rw [imageInAntiFixed, Submodule.map_comap_subtype,
      inf_eq_right.mpr (range_sub_le_antiFixed w hw)]
  have h1 : r_w w - a_w w = 0 ↔ imageInAntiFixed w = ⊤ := by
    have hidx : (imageInAntiFixed w).toAddSubgroup.index = 2 ^ (r_w w - a_w w) :=
      defect_card w hw
    rw [← Submodule.toAddSubgroup_eq_top, ← AddSubgroup.index_eq_one, hidx, Nat.pow_eq_one]
    simp
  rw [h1, ← hmap]
  exact (Submodule.map_injective_of_injective (antiFixed w).subtype_injective).eq_iff.symm.trans
    (by rw [Submodule.map_top, Submodule.range_subtype])

/-! ### Fixed, negated, and moved roots for an arbitrary Weyl involution -/

variable (d : F.Data)

/-- Fixed roots `Ψ = {α ∈ Φ | w α = α}`. -/
def fixedRoots (w : F.P ≃ₗ[ℤ] F.P) : Finset F.P :=
  d.signedRoots.filter (fun α => w α = α)

/-- Negated roots `R(w) = {α ∈ Φ | w α = -α}`. -/
def negatedRoots (w : F.P ≃ₗ[ℤ] F.P) : Finset F.P :=
  d.signedRoots.filter (fun α => w α = -α)

/-- Moved roots `{α ∈ Φ | w α ≠ α}`. -/
def movedRoots (w : F.P ≃ₗ[ℤ] F.P) : Finset F.P :=
  d.signedRoots.filter (fun α => w α ≠ α)

/-- Number of 2-element `w`-orbits on `Φ = d.signedRoots`. -/
def p_w (w : F.P ≃ₗ[ℤ] F.P) : ℕ :=
  (d.signedRoots.card - (fixedRoots d w).card) / 2

/-- Canonical choice of one representative per 2-element `w`-orbit on `Φ`. -/
def movedOrbits (w : F.P ≃ₗ[ℤ] F.P) : Finset F.P :=
  (movedRoots d w).filter (fun α => Encodable.encode α < Encodable.encode (w α))

/-- A Weyl involution on `F.Data`: an involutive lattice automorphism preserving `d.signedRoots`
and the Weyl-invariant metric `d.metric`. -/
structure WeylInvolution [Infinite K] (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Prop where
  involutive : Function.Involutive w
  signed_mem : ∀ {α : F.P}, α ∈ d.signedRoots → w α ∈ d.signedRoots
  metric_eq : ∀ x y : F.P, d.metric (w x) (w y) = d.metric x y

theorem movedOrbits_disjoint_image {w : F.P ≃ₗ[ℤ] F.P} (hw : Function.Involutive w) :
    Disjoint (movedOrbits d w) ((movedOrbits d w).image w) := by
  rw [Finset.disjoint_left]
  intro α hα himg
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp himg
  have h1 := (Finset.mem_filter.mp hα).2
  have h2 := (Finset.mem_filter.mp hβ).2
  rw [hw β] at h1
  omega

theorem movedRoots_eq_union_movedOrbits {w : F.P ≃ₗ[ℤ] F.P} (hw : Function.Involutive w)
    (hsig : ∀ {α : F.P}, α ∈ d.signedRoots → w α ∈ d.signedRoots) :
    movedRoots d w = movedOrbits d w ∪ (movedOrbits d w).image w := by
  ext α
  simp only [movedRoots, movedOrbits, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hα, hne⟩
    rcases lt_trichotomy (Encodable.encode α) (Encodable.encode (w α)) with hlt | heq | hgt
    · exact Or.inl ⟨⟨hα, hne⟩, hlt⟩
    · exact (hne (Encodable.encode_injective heq).symm).elim
    · refine Or.inr ⟨w α, ⟨⟨hsig hα, fun h => hne (by rw [hw α] at h; exact h.symm)⟩, ?_⟩, hw α⟩
      rwa [hw α]
  · rintro (⟨⟨hα, hne⟩, _⟩ | ⟨β, ⟨⟨hβ, hne⟩, _⟩, rfl⟩)
    · exact ⟨hα, hne⟩
    · exact ⟨hsig hβ, fun h => hne (by rw [hw β] at h; exact h.symm)⟩

theorem movedRoots_card_eq_two_mul_movedOrbits {w : F.P ≃ₗ[ℤ] F.P} (hw : Function.Involutive w)
    (hsig : ∀ {α : F.P}, α ∈ d.signedRoots → w α ∈ d.signedRoots) :
    (movedRoots d w).card = 2 * (movedOrbits d w).card := by
  rw [movedRoots_eq_union_movedOrbits d hw hsig,
    Finset.card_union_of_disjoint (movedOrbits_disjoint_image d hw),
    Finset.card_image_of_injective _ w.injective, two_mul]

theorem movedRoots_card_add_fixedRoots_card (w : F.P ≃ₗ[ℤ] F.P) :
    (movedRoots d w).card + (fixedRoots d w).card = d.signedRoots.card := by
  have hdisj : Disjoint (movedRoots d w) (fixedRoots d w) := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : movedRoots d w ∪ fixedRoots d w = d.signedRoots := by
    ext α
    simp only [movedRoots, fixedRoots, Finset.mem_union, Finset.mem_filter]
    by_cases h : w α = α <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

theorem movedOrbits_card_eq_p_w {w : F.P ≃ₗ[ℤ] F.P} (hw : Function.Involutive w)
    (hsig : ∀ {α : F.P}, α ∈ d.signedRoots → w α ∈ d.signedRoots) :
    (movedOrbits d w).card = p_w d w := by
  have h1 := movedRoots_card_add_fixedRoots_card d w
  have h2 := movedRoots_card_eq_two_mul_movedOrbits d hw hsig
  unfold p_w
  omega

/-- `2 * p(w) + |Ψ| = |Φ|` for every involution `w` preserving `Φ = d.signedRoots`. -/
theorem two_mul_p_w_add_fixedRoots_card {w : F.P ≃ₗ[ℤ] F.P} (hw : Function.Involutive w)
    (hsig : ∀ {α : F.P}, α ∈ d.signedRoots → w α ∈ d.signedRoots) :
    2 * p_w d w + (fixedRoots d w).card = d.signedRoots.card := by
  rw [← movedOrbits_card_eq_p_w d hw hsig, ← movedRoots_card_eq_two_mul_movedOrbits d hw hsig,
    movedRoots_card_add_fixedRoots_card]

theorem signedRoots_card_eq_two_mul_N {d : F.Data} (hs : d.Signed) :
    d.signedRoots.card = 2 * d.N := by
  have hdisj : Disjoint d.roots (d.roots.image (fun a => -a)) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp himg
    exact hs.asymmetric ha hx
  rw [Data.signedRoots, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => neg_injective h), two_mul]
  rfl

theorem fixedRoots_card_eq_two_mul_pos {d : F.Data} (hs : d.Signed) (w : F.P ≃ₗ[ℤ] F.P) :
    (fixedRoots d w).card = 2 * (d.roots.filter (fun α => w α = α)).card := by
  let S := d.roots.filter (fun α => w α = α)
  have heq : fixedRoots d w = S ∪ S.image (fun α => -α) := by
    ext α
    simp only [fixedRoots, S, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      d.mem_signedRoots]
    constructor
    · rintro ⟨hα | hα, hfix⟩
      · exact Or.inl ⟨hα, hfix⟩
      · exact Or.inr ⟨-α, ⟨hα, by rw [map_neg, hfix]⟩, neg_neg α⟩
    · rintro (⟨hα, hfix⟩ | ⟨β, ⟨hβ, hfix⟩, rfl⟩)
      · exact ⟨Or.inl hα, hfix⟩
      · exact ⟨Or.inr (by rwa [neg_neg]), by rw [map_neg, hfix]⟩
  have hdisj : Disjoint S (S.image (fun α => -α)) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp himg
    exact hs.asymmetric (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hx).1
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => neg_injective h), two_mul]

/-- `p(w) = N - |Ψ⁺|` (`eq:longcount` root count). -/
theorem p_w_eq_N_sub_fixed_pos {d : F.Data} (hs : d.Signed) (w : F.P ≃ₗ[ℤ] F.P) :
    p_w d w = d.N - (d.roots.filter (fun α => w α = α)).card := by
  unfold p_w
  rw [signedRoots_card_eq_two_mul_N hs, fixedRoots_card_eq_two_mul_pos hs w]
  omega

/-! ### Constructors and coroot invariance for `WeylInvolution` -/

variable [Infinite K]

theorem reflections_metric_eq {d : F.Data} {u : Module.End ℤ F.P} (hu : u ∈ d.reflections) :
    ∀ x y : F.P, d.metric (u x) (u y) = d.metric x y := by
  induction hu using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨a, ha, rfl⟩ := hs
    exact d.metric_invariant ha
  | one => intro x y; rfl
  | mul r s _ _ ihr ihs =>
    intro x y
    exact (ihr (s x) (s y)).trans (ihs x y)

omit [Infinite K] in
theorem reflections_signed_mem {d : F.Data} (hs : d.Signed) {u : Module.End ℤ F.P}
    (hu : u ∈ d.reflections) : ∀ {α : F.P}, α ∈ d.signedRoots → u α ∈ d.signedRoots := by
  induction hu using Submonoid.closure_induction with
  | mem s hs' =>
    obtain ⟨a, ha, rfl⟩ := hs'
    exact fun hα => hs.reflect ha hα
  | one => exact fun hα => hα
  | mul r s _ _ ihr ihs => exact fun hα => ihr (ihs hα)

omit [Infinite K] in
theorem reflections_inv_exists {d : F.Data} {u : Module.End ℤ F.P} (hu : u ∈ d.reflections) :
    ∃ v ∈ d.reflections, u * v = 1 ∧ v * u = 1 := by
  induction hu using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨a, ha, rfl⟩ := hs
    exact ⟨d.rootReflection a, d.reflection_mem a ha,
      d.reflection_involution a ha, d.reflection_involution a ha⟩
  | one => exact ⟨1, d.reflections.one_mem, mul_one 1, one_mul 1⟩
  | mul r s _ _ ihr ihs =>
    obtain ⟨r', hr', hrr', hr'r⟩ := ihr
    obtain ⟨s', hs', hss', hs's⟩ := ihs
    refine ⟨s' * r', d.reflections.mul_mem hs' hr', ?_, ?_⟩
    · calc
        (r * s) * (s' * r') = r * (s * s') * r' := by simp [mul_assoc]
        _ = r * r' := by rw [hss', mul_one]
        _ = 1 := hrr'
    · calc
        (s' * r') * (r * s) = s' * (r' * r) * s := by simp [mul_assoc]
        _ = s' * s := by rw [hr'r, mul_one]
        _ = 1 := hs's

/-- Any involutive element of the Weyl reflection group `d.reflections` is a `WeylInvolution`. -/
theorem WeylInvolution.of_reflections {d : F.Data} (hs : d.Signed) {w : F.P ≃ₗ[ℤ] F.P}
    (hw : Function.Involutive w) (hmem : w.toLinearMap ∈ d.reflections) :
    WeylInvolution d w where
  involutive := hw
  signed_mem := reflections_signed_mem hs hmem
  metric_eq := reflections_metric_eq hmem

/-- Every root reflection `s_α` (`α ∈ d.roots`) defines a `WeylInvolution`. -/
def rootReflectionEquiv (d : F.Data) {α : F.P} (hα : α ∈ d.roots) : F.P ≃ₗ[ℤ] F.P :=
  LinearEquiv.ofLinearMap (d.rootReflection α) (d.rootReflection α)
    (d.reflection_involution α hα) (d.reflection_involution α hα)

theorem WeylInvolution.of_rootReflection {d : F.Data} (hs : d.Signed) {α : F.P}
    (hα : α ∈ d.roots) : WeylInvolution d (rootReflectionEquiv d hα) :=
  WeylInvolution.of_reflections hs
    (fun x => DFunLike.congr_fun (d.reflection_involution α hα) x)
    (d.reflection_mem α hα)

/-- The longest element `d.w₀` is a `WeylInvolution` (using `d.Expansion` and `d.Signed`). -/
theorem WeylInvolution.of_w₀ {d : F.Data} (hs : d.Signed) (he : d.Expansion)
    (hw : d.InvolutiveLongest) : WeylInvolution d d.w₀ := by
  have hEq : d.w₀.toLinearMap = d.cascadeAction := by
    apply LinearMap.ext
    intro x
    have h1 := he x
    have h2 := d.cascadeAction_apply x
    change d.w₀ x = d.cascadeAction x
    have : x - d.w₀ x = x - d.cascadeAction x := by rw [h1, h2, sub_sub_cancel]
    exact sub_right_inj.mp this
  have hmem : d.w₀.toLinearMap ∈ d.reflections := by
    rw [hEq]
    unfold Data.cascadeAction Data.actionList
    apply Submonoid.list_prod_mem
    intro f hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact d.reflection_mem _ (d.recursion.subset a.property)
  exact WeylInvolution.of_reflections hs hw hmem

/-- Any `WeylInvolution` preserves signed coroot pairings. -/
theorem WeylInvolution.pair_coroot {d : F.Data} (hs : d.Signed) {w : F.P ≃ₗ[ℤ] F.P}
    (hw : WeylInvolution d w) {α : F.P} (hα : α ∈ d.signedRoots) (x : F.P) :
    Lattice.pair (w x) (signedCoroot d (w α)) = Lattice.pair x (signedCoroot d α) := by
  have h1 := metric_pair_signed hs (hw.signed_mem hα) (w x)
  have h2 := metric_pair_signed hs hα x
  rw [hw.metric_eq, hw.metric_eq] at h1
  exact mul_right_cancel₀ (signedRoot_metric_pos hα).ne' (h1.trans h2.symm)

theorem WeylInvolution.pair_coroot_fixed {d : F.Data} (hs : d.Signed) {w : F.P ≃ₗ[ℤ] F.P}
    (hw : WeylInvolution d w) {α : F.P} (hα : α ∈ fixedRoots d w) (x : F.P) :
    Lattice.pair (w x) (signedCoroot d α) = Lattice.pair x (signedCoroot d α) := by
  obtain ⟨hαs, hfix⟩ := Finset.mem_filter.mp hα
  have h := hw.pair_coroot hs hαs x
  rwa [hfix] at h

end ArbitraryWeylInvolution

/-! ## Section 3: Obstruction set `Ω(w)` and `cor:pairs` root & Lie-bracket theorems -/

section ObstructionSet

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

/-- The obstruction set `Ω(w) ⊆ Ψ`: fixed roots `ξ` expressible as `ξ = γ + w γ` with
`|γ| = |ξ|` and `γ - w γ ∉ Φ`. (Shown below to match `{ξ ∈ Φ | ξ = γ + w γ, [E_γ, E_{wγ}] ≠ 0}`
over any characteristic-two field.) -/
def Omega (w : F.P ≃ₗ[ℤ] F.P) : Finset F.P := by
  classical
  exact (fixedRoots d w).filter (fun ξ =>
    ∃ γ ∈ d.signedRoots, ξ = γ + w γ ∧ d.metric γ γ = d.metric ξ ξ ∧ γ - w γ ∉ d.signedRoots)

theorem mem_Omega {w : F.P ≃ₗ[ℤ] F.P} {ξ : F.P} :
    ξ ∈ Omega d w ↔ ξ ∈ fixedRoots d w ∧
      ∃ γ ∈ d.signedRoots, ξ = γ + w γ ∧ d.metric γ γ = d.metric ξ ξ ∧ γ - w γ ∉ d.signedRoots := by
  classical
  exact Finset.mem_filter

/-- Symmetry of `Ω(w)`: `ξ ∈ Ω(w) ↔ -ξ ∈ Ω(w)`. -/
theorem mem_Omega_neg_iff {w : F.P ≃ₗ[ℤ] F.P} {ξ : F.P} :
    ξ ∈ Omega d w ↔ -ξ ∈ Omega d w := by
  have fwd : ∀ x, x ∈ Omega d w → -x ∈ Omega d w := by
    intro x hx
    obtain ⟨hfix, γ, hγ, hsum, hmet, hdiff⟩ := (mem_Omega d).mp hx
    obtain ⟨hxs, hwfix⟩ := Finset.mem_filter.mp hfix
    refine (mem_Omega d).mpr ⟨Finset.mem_filter.mpr ⟨signed_neg hxs, by rw [map_neg, hwfix]⟩,
      -γ, signed_neg hγ, ?_, ?_, ?_⟩
    · rw [map_neg, hsum, neg_add]
    · rw [d.metric_neg, metric_neg_right, neg_neg, d.metric_neg, metric_neg_right, neg_neg, hmet]
    · intro hmem
      have h1 : γ - w γ = -(-γ - w (-γ)) := by rw [map_neg]; abel
      exact hdiff (h1 ▸ signed_neg hmem)
  exact ⟨fwd ξ, fun h => by simpa [neg_neg] using fwd (-ξ) h⟩

/-- Half of `Ω(w)` consists of positive roots: `2 * |Ω(w) ∩ Φ⁺| = |Ω(w)|`. -/
theorem two_mul_Omega_pos_card {d : F.Data} (hs : d.Signed) (w : F.P ≃ₗ[ℤ] F.P) :
    2 * (Omega d w ∩ d.roots).card = (Omega d w).card := by
  let S := Omega d w ∩ d.roots
  have heq : Omega d w = S ∪ S.image (fun α => -α) := by
    ext α
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_inter]
    constructor
    · intro hα
      have hαs : α ∈ d.signedRoots := (Finset.mem_filter.mp ((mem_Omega d).mp hα).1).1
      rcases (d.mem_signedRoots α).mp hαs with hpos | hneg
      · exact Or.inl ⟨hα, hpos⟩
      · exact Or.inr ⟨-α, ⟨(mem_Omega_neg_iff d).mp hα, hneg⟩, neg_neg α⟩
    · rintro (⟨hα, _⟩ | ⟨β, ⟨hβ, _⟩, rfl⟩)
      · exact hα
      · exact (mem_Omega_neg_iff d).mp hβ
  have hdisj : Disjoint S (S.image (fun α => -α)) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp himg
    exact hs.asymmetric (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hx).2
  change 2 * S.card = (Omega d w).card
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => neg_injective h), two_mul]

/-- The `m ∈ {1, 2, 3}` dichotomy for any `γ ∈ Φ` with `ξ = γ + w γ ∈ Φ`:
`⟨ξ, γ^∨⟩ = |ξ|² / |γ|² ∈ {1, 2, 3}`, with `= 2` giving orthogonal summands `γ ⊥ w γ`,
and `= 3` giving the long replacement `γ' = 2 γ - w γ` witnessing `ξ ∈ Ω(w)`. -/
theorem omega_pair_dichotomy {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w) {γ ξ : F.P}
    (hγ : γ ∈ d.signedRoots) (hξ : ξ ∈ d.signedRoots) (hsum : ξ = γ + w γ) :
    ξ ∈ fixedRoots d w ∧
    d.metric ξ ξ = Lattice.pair ξ (signedCoroot d γ) * d.metric γ γ ∧
    (Lattice.pair ξ (signedCoroot d γ) = 1 ∨
     Lattice.pair ξ (signedCoroot d γ) = 2 ∨
     Lattice.pair ξ (signedCoroot d γ) = 3) ∧
    (Lattice.pair ξ (signedCoroot d γ) = 2 →
      Lattice.pair (w γ) (signedCoroot d γ) = 0 ∧
      Lattice.pair γ (signedCoroot d (w γ)) = 0 ∧
      d.metric ξ ξ = 2 * d.metric γ γ) ∧
    (Lattice.pair ξ (signedCoroot d γ) = 3 →
      let γ' := (2 : ℤ) • γ - w γ
      γ' ∈ d.signedRoots ∧ ξ = γ' + w γ' ∧ d.metric γ' γ' = d.metric ξ ξ ∧
        γ' - w γ' ∉ d.signedRoots ∧ ξ ∈ Omega d w) := by
  have hwξ : w ξ = ξ := by rw [hsum, map_add, hw.involutive γ, add_comm]
  have hfix : ξ ∈ fixedRoots d w := Finset.mem_filter.mpr ⟨hξ, hwξ⟩
  have hwγ : w γ ∈ d.signedRoots := hw.signed_mem hγ
  have hne : γ ≠ w γ := by
    intro h
    have h2 : ξ = (2 : ℤ) • γ := by rw [hsum, ← h, two_zsmul]
    exact noDouble_signed hs hd hγ (h2 ▸ hξ)
  have hneg : γ ≠ -w γ := by
    intro h
    have h0 : ξ = 0 := by rw [hsum]; nth_rw 1 [h]; rw [neg_add_cancel]
    exact d.signedRoot_ne ⟨ξ, hξ⟩ h0
  set k := Lattice.pair (w γ) (signedCoroot d γ)
  have hk_symm : Lattice.pair γ (signedCoroot d (w γ)) = k := by
    have h := hw.pair_coroot hs hγ (w γ)
    rwa [hw.involutive γ] at h
  have hk_sq : 0 ≤ k * k ∧ k * k ≤ 3 := by
    have hb := pair_mul_pair_bounds hs hd hwγ hγ hne.symm (fun h => hneg (by rw [h, neg_neg]))
    simpa only [k, hk_symm] using hb
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    have hlt : -2 < k ∧ k < 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hpair_ξ : Lattice.pair ξ (signedCoroot d γ) = 2 + k := by
    rw [hsum, add_pair, pair_signedCoroot_self hs hγ]
  have hmet_wγ : d.metric (w γ) (w γ) = d.metric γ γ := hw.metric_eq γ γ
  have h2m : 2 * d.metric (w γ) γ = k * d.metric γ γ :=
    (metric_pair_signed hs hγ (w γ)).symm
  have hmet_ξ : d.metric ξ ξ = Lattice.pair ξ (signedCoroot d γ) * d.metric γ γ := by
    rw [hpair_ξ, hsum, d.index_metric_add, metric_add_right, metric_add_right, hmet_wγ,
      d.metric_symm γ (w γ)]
    linarith
  refine ⟨hfix, hmet_ξ, ?_, ?_, ?_⟩
  · omega
  · intro h2
    have hk0 : k = 0 := by omega
    refine ⟨hk0, hk_symm.trans hk0, ?_⟩
    rw [hmet_ξ, h2]
  · intro h3
    have hk1 : k = 1 := by omega
    intro γ'
    have hrefl : signedReflection d γ ξ = -γ' := by
      rw [signedReflection_apply, h3, hsum]
      change γ + w γ - (3 : ℤ) • γ = -((2 : ℤ) • γ - w γ)
      module
    have hγ'_mem : γ' ∈ d.signedRoots := by
      have hr := signedReflection_mem_signedRoots hs hγ hξ
      rw [hrefl] at hr
      simpa [neg_neg] using signed_neg hr
    have hγ'_sum : ξ = γ' + w γ' := by
      change ξ = ((2 : ℤ) • γ - w γ) + w ((2 : ℤ) • γ - w γ)
      rw [map_sub, map_zsmul, hw.involutive γ, hsum]
      module
    have hγ'_met : d.metric γ' γ' = d.metric ξ ξ := by
      have hm := signedReflection_metric hs hγ ξ ξ
      rw [hrefl, d.metric_neg, metric_neg_right, neg_neg] at hm
      exact hm
    have hγ'_diff : γ' - w γ' ∉ d.signedRoots := by
      intro hmem
      have hδ_eq : signedReflection d (w γ) γ = γ - w γ := by
        rw [signedReflection_apply, hk_symm, hk1, one_smul]
      have hδ_mem : γ - w γ ∈ d.signedRoots :=
        hδ_eq ▸ signedReflection_mem_signedRoots hs hwγ hγ
      have h3δ : γ' - w γ' = (3 : ℤ) • (γ - w γ) := by
        change ((2 : ℤ) • γ - w γ) - w ((2 : ℤ) • γ - w γ) = (3 : ℤ) • (γ - w γ)
        rw [map_sub, map_zsmul, hw.involutive γ]
        module
      have hb := abs_pair_le_three hs hd hmem hδ_mem
      rw [h3δ, smul_pair, pair_signedCoroot_self hs hδ_mem] at hb
      omega
    exact ⟨hγ'_mem, hγ'_sum, hγ'_met, hγ'_diff,
      (mem_Omega d).mpr ⟨hfix, γ', hγ'_mem, hγ'_sum, hγ'_met, hγ'_diff⟩⟩

/-- **Closed `A₂` theorem** (`cor:pairs`, L2335–2338): every `ξ ∈ Ω(w)` is witnessed by an
equal-length pair `γ, w γ` with `ξ = γ + w γ`, `γ - w γ ∉ Φ`, `γ + 2 w γ ∉ Φ`, `2 γ + w γ ∉ Φ`,
and `{γ, w γ, ξ, -γ, -w γ, -ξ}` closed under root addition in `Φ`. -/
theorem Omega_closed_A2 {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w) {ξ : F.P} (hξ : ξ ∈ Omega d w) :
    ∃ γ ∈ d.signedRoots,
      ξ = γ + w γ ∧
      d.metric γ γ = d.metric (w γ) (w γ) ∧
      d.metric γ γ = d.metric ξ ξ ∧
      γ - w γ ∉ d.signedRoots ∧
      γ + (2 : ℤ) • w γ ∉ d.signedRoots ∧
      (2 : ℤ) • γ + w γ ∉ d.signedRoots ∧
      let A2 : Finset F.P := {γ, w γ, ξ, -γ, -w γ, -ξ}
      (∀ x ∈ A2, x ∈ d.signedRoots) ∧
      (∀ x ∈ A2, ∀ y ∈ A2, x + y ∈ d.signedRoots → x + y ∈ A2) := by
  obtain ⟨hfix, γ, hγ, hsum, hmet, hdiff⟩ := (mem_Omega d).mp hξ
  have hξs : ξ ∈ d.signedRoots := (Finset.mem_filter.mp hfix).1
  have hwγ : w γ ∈ d.signedRoots := hw.signed_mem hγ
  have hmet_wγ : d.metric γ γ = d.metric (w γ) (w γ) := (hw.metric_eq γ γ).symm
  have hdich := omega_pair_dichotomy hs hd hw hγ hξs hsum
  have hpair_ξ : Lattice.pair ξ (signedCoroot d γ) = 1 := by
    have h := hdich.2.1
    rw [← hmet] at h
    exact mul_right_cancel₀ (signedRoot_metric_pos hγ).ne' (by linarith)
  have hk : Lattice.pair (w γ) (signedCoroot d γ) = -1 := by
    rw [hsum, add_pair, pair_signedCoroot_self hs hγ] at hpair_ξ
    omega
  have hk' : Lattice.pair γ (signedCoroot d (w γ)) = -1 := by
    have h := hw.pair_coroot hs hγ (w γ)
    rw [hw.involutive γ] at h
    exact h.trans hk
  have h12 : γ + (2 : ℤ) • w γ ∉ d.signedRoots := by
    intro hmem
    have hr := signedReflection_mem_signedRoots hs hwγ hmem
    have heq : signedReflection d (w γ) (γ + (2 : ℤ) • w γ) = γ - w γ := by
      rw [signedReflection_apply, add_pair, smul_pair, hk', pair_signedCoroot_self hs hwγ]
      module
    exact hdiff (heq ▸ hr)
  have h21 : (2 : ℤ) • γ + w γ ∉ d.signedRoots := by
    intro hmem
    have hr := signedReflection_mem_signedRoots hs hγ hmem
    have heq : signedReflection d γ ((2 : ℤ) • γ + w γ) = -(γ - w γ) := by
      rw [signedReflection_apply, add_pair, smul_pair, pair_signedCoroot_self hs hγ, hk]
      module
    rw [heq] at hr
    exact hdiff (by simpa [neg_neg] using signed_neg hr)
  have hdiff_neg : -(γ - w γ) ∉ d.signedRoots := fun h =>
    hdiff (by simpa [neg_neg] using signed_neg h)
  have h12_neg : -(γ + (2 : ℤ) • w γ) ∉ d.signedRoots := fun h =>
    h12 (by simpa [neg_neg] using signed_neg h)
  have h21_neg : -((2 : ℤ) • γ + w γ) ∉ d.signedRoots := fun h =>
    h21 (by simpa [neg_neg] using signed_neg h)
  refine ⟨γ, hγ, hsum, hmet_wγ, hmet, hdiff, h12, h21, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hγ
    · exact hwγ
    · exact hξs
    · exact signed_neg hγ
    · exact signed_neg hwγ
    · exact signed_neg hξs
  · intro x hx y hy hxy
    have hdbl : ∀ z ∈ d.signedRoots, z + z ∉ d.signedRoots := fun z hz hzz =>
      noDouble_signed hs hd hz (by rwa [two_zsmul])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with hx | hx | hx | hx | hx | hx <;>
    rcases hy with hy | hy | hy | hy | hy | hy <;>
    rw [hx, hy] at hxy ⊢
    -- (1) γ + _
    · exact (hdbl γ hγ hxy).elim
    · exact Or.inr (Or.inr (Or.inl hsum.symm))
    · exact (h21 (by rw [hsum, show γ + (γ + w γ) = (2 : ℤ) • γ + w γ by module] at hxy; exact hxy)).elim
    · exact (d.signedRoot_ne ⟨_, hxy⟩ (add_neg_cancel γ)).elim
    · exact (hdiff (by rwa [← sub_eq_add_neg] at hxy)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hsum]; abel)))))
    -- (2) w γ + _
    · exact Or.inr (Or.inr (Or.inl (by rw [hsum, add_comm])))
    · exact (hdbl (w γ) hwγ hxy).elim
    · exact (h12 (by rw [hsum, show w γ + (γ + w γ) = γ + (2 : ℤ) • w γ by module] at hxy; exact hxy)).elim
    · exact (hdiff_neg (by rw [show w γ + -γ = -(γ - w γ) by abel] at hxy; exact hxy)).elim
    · exact (d.signedRoot_ne ⟨_, hxy⟩ (add_neg_cancel (w γ))).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hsum]; abel))))
    -- (3) ξ + _
    · exact (h21 (by rw [hsum, show (γ + w γ) + γ = (2 : ℤ) • γ + w γ by module] at hxy; exact hxy)).elim
    · exact (h12 (by rw [hsum, show (γ + w γ) + w γ = γ + (2 : ℤ) • w γ by module] at hxy; exact hxy)).elim
    · exact (hdbl ξ hξs hxy).elim
    · exact Or.inr (Or.inl (by rw [hsum]; abel))
    · exact Or.inl (by rw [hsum]; abel)
    · exact (d.signedRoot_ne ⟨_, hxy⟩ (add_neg_cancel ξ)).elim
    -- (4) -γ + _
    · exact (d.signedRoot_ne ⟨_, hxy⟩ (neg_add_cancel γ)).elim
    · exact (hdiff_neg (by rw [show -γ + w γ = -(γ - w γ) by abel] at hxy; exact hxy)).elim
    · exact Or.inr (Or.inl (by rw [hsum]; abel))
    · exact (hdbl (-γ) (signed_neg hγ) hxy).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hsum]; abel)))))
    · exact (h21_neg (by rw [hsum, show -γ + -(γ + w γ) = -((2 : ℤ) • γ + w γ) by module] at hxy; exact hxy)).elim
    -- (5) -w γ + _
    · exact (hdiff (by rw [show -w γ + γ = γ - w γ by abel] at hxy; exact hxy)).elim
    · exact (d.signedRoot_ne ⟨_, hxy⟩ (neg_add_cancel (w γ))).elim
    · exact Or.inl (by rw [hsum]; abel)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hsum]; abel)))))
    · exact (hdbl (-w γ) (signed_neg hwγ) hxy).elim
    · exact (h12_neg (by rw [hsum, show -w γ + -(γ + w γ) = -(γ + (2 : ℤ) • w γ) by module] at hxy; exact hxy)).elim
    -- (6) -ξ + _
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hsum]; abel)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hsum]; abel))))
    · exact (d.signedRoot_ne ⟨_, hxy⟩ (neg_add_cancel ξ)).elim
    · exact (h21_neg (by rw [hsum, show -(γ + w γ) + -γ = -((2 : ℤ) • γ + w γ) by module] at hxy; exact hxy)).elim
    · exact (h12_neg (by rw [hsum, show -(γ + w γ) + -w γ = -(γ + (2 : ℤ) • w γ) by module] at hxy; exact hxy)).elim
    · exact (hdbl (-ξ) (signed_neg hξs) hxy).elim

/-- For an equal-length witness `ξ = γ + w γ` of `ξ ∈ Ω(w)`, the signed coroot is
`ξ^∨ = γ^∨ + (w γ)^∨`. -/
theorem signedCoroot_eq_add_of_equal_metric {d : F.Data} (hs : d.Signed)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w) {γ ξ : F.P}
    (hγ : γ ∈ d.signedRoots) (hξ : ξ ∈ d.signedRoots)
    (hsum : ξ = γ + w γ) (hmet : d.metric γ γ = d.metric ξ ξ) :
    signedCoroot d ξ = signedCoroot d γ + signedCoroot d (w γ) := by
  have hwγ : w γ ∈ d.signedRoots := hw.signed_mem hγ
  have hmet_wγ : d.metric (w γ) (w γ) = d.metric ξ ξ := (hw.metric_eq γ γ).trans hmet
  funext i
  have hpair : Lattice.pair (unitVector i) (signedCoroot d ξ) =
      Lattice.pair (unitVector i) (signedCoroot d γ + signedCoroot d (w γ)) := by
    apply mul_right_cancel₀ (signedRoot_metric_pos hξ).ne'
    rw [metric_pair_signed hs hξ, pair_add, add_mul, ← hmet, metric_pair_signed hs hγ,
      hmet, ← hmet_wγ, metric_pair_signed hs hwγ]
    conv_lhs => rw [hsum, metric_add_right, mul_add]
  have hcoord : ∀ y : F.Y, Lattice.pair (unitVector i) y = y i := fun y => by
    unfold Lattice.pair unitVector
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rwa [hcoord, hcoord] at hpair

/-- **Isolated node theorem** (`cor:pairs`, L2340–2343): every `ξ ∈ Ω(w)` is orthogonal to every
fixed root `α ∈ Ψ` with `α ≠ ±ξ`. -/
theorem Omega_isolated_fixed {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w) {ξ α : F.P}
    (hξ : ξ ∈ Omega d w) (hα : α ∈ fixedRoots d w) (hne : α ≠ ξ) (hneg : α ≠ -ξ) :
    Lattice.pair α (signedCoroot d ξ) = 0 ∧ Lattice.pair ξ (signedCoroot d α) = 0 := by
  obtain ⟨hξfix, γ, hγ, hsum, hmet, _⟩ := (mem_Omega d).mp hξ
  have hξs : ξ ∈ d.signedRoots := (Finset.mem_filter.mp hξfix).1
  obtain ⟨hαs, hαw⟩ := Finset.mem_filter.mp hα
  have hcor := signedCoroot_eq_add_of_equal_metric hs hw hγ hξs hsum hmet
  have he1 : Even (Lattice.pair α (signedCoroot d ξ)) := by
    refine ⟨Lattice.pair α (signedCoroot d γ), ?_⟩
    rw [hcor, pair_add]
    have h1 := hw.pair_coroot hs hγ α
    rw [hαw] at h1
    rw [h1]
  have he2 : Even (Lattice.pair ξ (signedCoroot d α)) := by
    refine ⟨Lattice.pair γ (signedCoroot d α), ?_⟩
    rw [hsum, add_pair, hw.pair_coroot_fixed hs hα γ]
  exact pair_eq_zero_of_even_pairings hs hd hαs hξs hne hneg he1 he2

/-- Positive-root corollary of `Omega_isolated_fixed`. -/
theorem Omega_isolated_fixed_pos {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w) {ξ α : F.P}
    (hξ : ξ ∈ Omega d w) (hξp : ξ ∈ d.roots)
    (hαp : α ∈ d.roots) (hαw : w α = α) (hne : α ≠ ξ) :
    Lattice.pair α (d.coroot ξ) = 0 ∧ Lattice.pair ξ (d.coroot α) = 0 := by
  have hαfix : α ∈ fixedRoots d w := Finset.mem_filter.mpr ⟨(d.mem_signedRoots _).mpr (.inl hαp), hαw⟩
  have hneg : α ≠ -ξ := fun h => hs.asymmetric hξp (h ▸ hαp)
  have h := Omega_isolated_fixed hs hd hw hξ hαfix hne hneg
  rwa [signedCoroot_of_mem_roots d hξp, signedCoroot_of_mem_roots d hαp] at h

/-- **Isolated opposition-fixed face node theorem** (`cor:pairs`, L2340–2343):
If `J ⊆ d.roots`, `w_J` lies in the reflection group generated by `J` and sends `J` into `-d.roots`,
and `w = d.w₀ ∘ w_J` fixes `J` pointwise, then any `ξ ∈ J ∩ Ω(w)` is orthogonal to `J \ {ξ}`
and fixed by opposition (`-d.w₀ ξ = ξ`). -/
theorem Omega_isolated_face_node {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ d.roots)
    {w w_J : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    (hwJ_mem : w_J.toLinearMap ∈ Submonoid.closure {s : Module.End ℤ F.P | ∃ α ∈ J, s = d.rootReflection α})
    (hwJ_neg : ∀ α ∈ J, -w_J α ∈ d.roots)
    (hw_eq : ∀ x : F.P, w x = d.w₀ (w_J x))
    (hw_fixJ : ∀ α ∈ J, w α = α)
    {ξ : F.P} (hξJ : ξ ∈ J) (hξΩ : ξ ∈ Omega d w) :
    (∀ α ∈ J, α ≠ ξ → Lattice.pair α (d.coroot ξ) = 0 ∧ Lattice.pair ξ (d.coroot α) = 0) ∧
    w_J ξ = -ξ ∧ -d.w₀ ξ = ξ := by
  have horth : ∀ α ∈ J, α ≠ ξ →
      Lattice.pair α (d.coroot ξ) = 0 ∧ Lattice.pair ξ (d.coroot α) = 0 := by
    intro α hαJ hne
    exact Omega_isolated_fixed_pos hs hd hw hξΩ (hJ hξJ) (hJ hαJ) (hw_fixJ α hαJ) hne
  have hsign : ∀ u ∈ Submonoid.closure {s : Module.End ℤ F.P | ∃ α ∈ J, s = d.rootReflection α},
      u ξ = ξ ∨ u ξ = -ξ := by
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem s hs' =>
      obtain ⟨α, hαJ, rfl⟩ := hs'
      by_cases h : α = ξ
      · subst h; exact Or.inr (d.reflection_neg α (hJ hαJ))
      · left
        rw [d.reflection_apply, (horth α hαJ h).2, zero_smul, sub_zero]
    | one => exact Or.inl rfl
    | mul r s _ _ ihr ihs =>
      change r (s ξ) = ξ ∨ r (s ξ) = -ξ
      rcases ihs with h | h
      · rw [h]; exact ihr
      · rw [h, map_neg]
        rcases ihr with h' | h'
        · exact Or.inr (congrArg Neg.neg h')
        · exact Or.inl (by rw [h', neg_neg])
  have hwJξ : w_J ξ = -ξ := by
    rcases hsign w_J.toLinearMap hwJ_mem with h | h
    · exfalso
      have hn := hwJ_neg ξ hξJ
      change -w_J.toLinearMap ξ ∈ d.roots at hn
      rw [h] at hn
      exact hs.asymmetric (hJ hξJ) hn
    · exact h
  have hopp : -d.w₀ ξ = ξ := by
    have h1 := hw_fixJ ξ hξJ
    rw [hw_eq ξ, hwJξ, map_neg] at h1
    exact h1
  exact ⟨horth, hwJξ, hopp⟩

/-! ### Weyl transport to dominant position and Char-2 Lie-bracket characterization of `Ω(w)` -/

/-- Any signed root can be moved by the Weyl reflection group to `-a` with `a ∈ d.roots` dominant. -/
theorem exists_weyl_dominant {d : F.Data} (h : d.RootSupport) {γ : F.P} (hγ : γ ∈ d.signedRoots) :
    ∃ (a : F.P), a ∈ d.roots ∧ ∃ (u : F.P ≃ₗ[ℤ] F.P) (g : G.Point K),
      d.Dominant a ∧ F.Implements g u.toLinearMap ∧ u γ = -a ∧
      (∀ x y : F.P, d.metric (u x) (u y) = d.metric x y) ∧
      (∀ β ∈ d.signedRoots, u β ∈ d.signedRoots) := by
  classical
  let S := d.roots.filter (fun a => ∃ u ∈ d.reflections, u γ = -a)
  have hS : S.Nonempty := by
    rcases (d.mem_signedRoots γ).mp hγ with hpos | hneg
    · exact ⟨γ, Finset.mem_filter.mpr ⟨hpos, d.rootReflection γ, d.reflection_mem γ hpos,
        d.reflection_neg γ hpos⟩⟩
    · exact ⟨-γ, Finset.mem_filter.mpr ⟨hneg, 1, d.reflections.one_mem, by simp⟩⟩
  obtain ⟨a, haS, hmax⟩ := Finset.exists_max_image S d.height hS
  obtain ⟨ha, u0, hu0, hu0γ⟩ := Finset.mem_filter.mp haS
  have hdom : d.Dominant a := by
    intro c hc
    by_contra! hneg
    have hht : d.height a < d.height (d.rootReflection c a) := by
      have hpc := h.positive c hc
      rw [d.reflection_apply]
      simp only [Data.height, sub_pair, smul_pair]
      change d.height a < d.height a - Lattice.pair a (d.coroot c) * d.height c
      nlinarith
    have hht_pos : 0 < d.height (d.rootReflection c a) := lt_trans (h.positive a ha) hht
    have hr_sig : d.rootReflection c a ∈ d.signedRoots :=
      h.signed.reflect hc ((d.mem_signedRoots _).mpr (.inl ha))
    have hr_pos : d.rootReflection c a ∈ d.roots := by
      rcases (d.mem_signedRoots _).mp hr_sig with hp | hm
      · exact hp
      · exfalso
        have hm' := h.positive _ hm
        rw [height, neg_pair] at hm'
        change 0 < -d.height (d.rootReflection c a) at hm'
        omega
    have hmemS : d.rootReflection c a ∈ S := by
      refine Finset.mem_filter.mpr ⟨hr_pos, d.rootReflection c * u0,
        d.reflections.mul_mem (d.reflection_mem c hc) hu0, ?_⟩
      change d.rootReflection c (u0 γ) = -d.rootReflection c a
      rw [hu0γ, map_neg]
    have hle := hmax _ hmemS
    omega
  obtain ⟨v0, _, huv, hvu⟩ := reflections_inv_exists hu0
  let u : F.P ≃ₗ[ℤ] F.P := LinearEquiv.ofLinearMap u0 v0 huv hvu
  obtain ⟨g, hg⟩ := d.reflections_normalize hu0
  exact ⟨a, ha, u, g, hdom, hg, hu0γ, reflections_metric_eq hu0,
    fun β hβ => reflections_signed_mem h.signed hu0 hβ⟩

variable [CharP K 2]

/-- Chosen nonzero root vector `E_γ ∈ g_γ` for any `γ ∈ d.signedRoots` from `p : d.RootGroups`. -/
def rootVec {d : F.Data} (p : d.RootGroups) (γ : F.P) : G.lie := by
  classical
  exact if hγ : γ ∈ d.roots then (p.root γ hγ).plus.vector
    else if hγ' : -γ ∈ d.roots then (p.root (-γ) hγ').minus.vector
    else 0

theorem rootVec_of_pos {d : F.Data} (p : d.RootGroups) {γ : F.P} (hγ : γ ∈ d.roots) :
    rootVec p γ = (p.root γ hγ).plus.vector := by
  classical
  simp [rootVec, hγ]

theorem rootVec_of_neg {d : F.Data} (hs : d.Signed) (p : d.RootGroups) {γ : F.P}
    (hγ : -γ ∈ d.roots) : rootVec p γ = (p.root (-γ) hγ).minus.vector := by
  classical
  have hn : γ ∉ d.roots := fun h => hs.asymmetric hγ (by rwa [neg_neg])
  simp [rootVec, hn, hγ]

theorem rootVec_neg_pos {d : F.Data} (hs : d.Signed) (p : d.RootGroups) {β : F.P}
    (hβ : β ∈ d.roots) : rootVec p (-β) = p.vectors β := by
  have hneg : -(-β) ∈ d.roots := by rwa [neg_neg]
  rw [rootVec_of_neg hs p hneg, p.vectors_eq hβ]
  have heq : ∀ (x : F.P) (hx : x ∈ d.roots), x = β →
      (p.root x hx).minus.vector = (p.root β hβ).minus.vector := by
    rintro _ hx rfl; rfl
  exact heq (-(-β)) hneg (neg_neg β)

theorem rootVec_weight {d : F.Data} (hs : d.Signed) (p : d.RootGroups) {γ : F.P}
    (hγ : γ ∈ d.signedRoots) : F.T.Weight γ (rootVec p γ) := by
  rcases (d.mem_signedRoots γ).mp hγ with h | h
  · rw [rootVec_of_pos p h]
    exact (p.root γ h).plus.vector_weight
  · rw [rootVec_of_neg hs p h]
    simpa [neg_neg] using (p.root (-γ) h).minus.vector_weight

theorem rootVec_ne {d : F.Data} {p : d.RootGroups} (h : p.RootSpaces) {γ : F.P}
    (hγ : γ ∈ d.signedRoots) : rootVec p γ ≠ 0 := by
  rcases (d.mem_signedRoots γ).mp hγ with hp | hn
  · rw [rootVec_of_pos p hp]; exact h.plus_nonzero hp
  · rw [rootVec_of_neg h.support.signed p hn]; exact h.minus_nonzero hn

variable [Algebra.FiniteType K A]

theorem ad_rootVec_ne_zero_iff_weyl {d : F.Data} {p : d.RootGroups} (h : p.RootSpaces)
    {u : F.P ≃ₗ[ℤ] F.P} {g : G.Point K} (hg : F.Implements g u.toLinearMap)
    (hus : ∀ β ∈ d.signedRoots, u β ∈ d.signedRoots)
    {γ δ : F.P} (hγ : γ ∈ d.signedRoots) (hδ : δ ∈ d.signedRoots) :
    G.model.ad (rootVec p γ) (rootVec p δ) ≠ 0 ↔
      G.model.ad (rootVec p (u γ)) (rootVec p (u δ)) ≠ 0 := by
  have hs := h.support.signed
  obtain ⟨c1, hc1⟩ := h.multiple (d.signedRoot_ne ⟨u γ, hus γ hγ⟩)
    (rootVec_weight hs p (hus γ hγ)) (rootVec_ne h (hus γ hγ))
    (hg.adjoint (rootVec_weight hs p hγ))
  obtain ⟨c2, hc2⟩ := h.multiple (d.signedRoot_ne ⟨u δ, hus δ hδ⟩)
    (rootVec_weight hs p (hus δ hδ)) (rootVec_ne h (hus δ hδ))
    (hg.adjoint (rootVec_weight hs p hδ))
  have hc1_ne : c1 ≠ 0 := fun hz =>
    (localAdEquiv g).map_ne_zero_iff.mpr (rootVec_ne h hγ) (by
      change localAd g (rootVec p γ) = 0; rw [hc1, hz, zero_smul])
  have hc2_ne : c2 ≠ 0 := fun hz =>
    (localAdEquiv g).map_ne_zero_iff.mpr (rootVec_ne h hδ) (by
      change localAd g (rootVec p δ) = 0; rw [hc2, hz, zero_smul])
  have had : localAd g (G.model.ad (rootVec p γ) (rootVec p δ)) =
      (c1 * c2) • G.model.ad (rootVec p (u γ)) (rootVec p (u δ)) := by
    rw [← localAd_ad, hc1, hc2, map_smul, G.model.ad_symm (c1 • _), map_smul, G.model.ad_symm,
      smul_smul, mul_comm]
  constructor
  · intro hne hz
    apply (localAdEquiv g).map_ne_zero_iff.mpr hne
    change localAd g (G.model.ad (rootVec p γ) (rootVec p δ)) = 0
    rw [had, hz, smul_zero]
  · intro hne hz
    have h0 : localAd g (G.model.ad (rootVec p γ) (rootVec p δ)) = 0 := by rw [hz, map_zero]
    rw [had, smul_eq_zero] at h0
    exact h0.elim (mul_ne_zero hc1_ne hc2_ne) hne

/-- **Characteristic-two Lie-bracket characterization of `Ω(w)`**:
for every `ξ ∈ Ψ = fixedRoots d w`, `ξ ∈ Ω(w)` iff there exists `γ ∈ Φ` with `ξ = γ + w γ`
and `[E_γ, E_{wγ}] ≠ 0` in `Lie G`. -/
theorem mem_Omega_iff_ad_ne_zero {d : F.Data} {p : d.RootGroups} (h : p.RootSpaces)
    (hd : d.NoDouble) {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    {ξ : F.P} (hξfix : ξ ∈ fixedRoots d w) :
    ξ ∈ Omega d w ↔
      ∃ γ ∈ d.signedRoots, ξ = γ + w γ ∧ G.model.ad (rootVec p γ) (rootVec p (w γ)) ≠ 0 := by
  have hs := h.support.signed
  have hξs : ξ ∈ d.signedRoots := (Finset.mem_filter.mp hξfix).1
  -- Key helper: evaluate `[E_γ, E_{wγ}] ≠ 0` for any `γ ∈ Φ` with `ξ = γ + w γ`.
  have bracket_criterion : ∀ γ ∈ d.signedRoots, ξ = γ + w γ →
      (G.model.ad (rootVec p γ) (rootVec p (w γ)) ≠ 0 ↔
        (Lattice.pair ξ (signedCoroot d γ) = 1 ∧ γ - w γ ∉ d.signedRoots) ∨
        Lattice.pair ξ (signedCoroot d γ) = 3) := by
    intro γ hγ hsum
    have hwγ := hw.signed_mem hγ
    have hdich := omega_pair_dichotomy hs hd hw hγ hξs hsum
    obtain ⟨a, ha, u, g, hdom, hg, huγ, hmet_u, hus⟩ := exists_weyl_dominant h.support hγ
    let gd : d.DominantRoot a := ⟨h.support, hd, ha, hdom⟩
    let δ := u (w γ)
    have hδ : δ ∈ d.signedRoots := hus (w γ) hwγ
    have hu_pair : Lattice.pair δ (d.coroot a) = 2 - Lattice.pair ξ (signedCoroot d γ) := by
      have h1 : Lattice.pair (u (w γ)) (signedCoroot d (u γ)) =
          Lattice.pair (w γ) (signedCoroot d γ) := by
        have hm1 := metric_pair_signed hs (hus γ hγ) (u (w γ))
        have hm2 := metric_pair_signed hs hγ (w γ)
        rw [hmet_u, hmet_u] at hm1
        exact mul_right_cancel₀ (signedRoot_metric_pos hγ).ne' (hm1.trans hm2.symm)
      have h2 : signedCoroot d (u γ) = -d.coroot a := by
        rw [huγ, signedCoroot_of_neg_mem_roots hs (by rwa [neg_neg]), neg_neg]
      rw [h2, pair_neg] at h1
      have h3 : Lattice.pair ξ (signedCoroot d γ) = 2 + Lattice.pair (w γ) (signedCoroot d γ) := by
        rw [hsum, add_pair, pair_signedCoroot_self hs hγ]
      change Lattice.pair (u (w γ)) (d.coroot a) = _
      omega
    rw [ad_rootVec_ne_zero_iff_weyl h hg hus hγ hwγ, huγ, rootVec_neg_pos hs p ha]
    change p.lowerMap a (rootVec p δ) ≠ 0 ↔ _
    rcases hdich.2.2.1 with h1 | h2 | h3
    · -- Case ⟨ξ, γ^∨⟩ = 1, so ⟨δ, a^∨⟩ = 1
      have hδp : Lattice.pair δ (d.coroot a) = 1 := by omega
      have hsub_eq : a + δ = -u (γ - w γ) := by
        rw [map_sub, huγ]; change a + u (w γ) = -(-a - u (w γ)); abel
      constructor
      · intro hne
        left
        refine ⟨h1, fun hdiff => hne ?_⟩
        have had_sig : a + δ ∈ d.signedRoots := by
          rw [hsub_eq]; exact signed_neg (hus _ hdiff)
        have had_pos : a + δ ∈ d.roots :=
          gd.from_signed had_sig (by rw [add_pair, gd.two, hδp]; decide)
        have had_ne : a + δ ≠ a := fun e => d.signedRoot_ne ⟨δ, hδ⟩ (add_eq_left.mp e)
        have hhit : rootVec p δ ∈ (p.lowerMap a).range :=
          gd.high_hit h had_pos had_ne (by rw [add_pair, gd.two, hδp]; decide)
            (by rw [add_sub_cancel_left]; exact rootVec_weight hs p hδ)
        obtain ⟨v, hv⟩ := hhit
        rw [← hv]
        exact G.model.ad_sq (p.vectors a) (G.model_zero _ (p.vectors_square ha)) v
      · rintro (⟨_, hndiff⟩ | h3'); swap; · omega
        have hnot_root : a + δ ∉ d.roots := by
          intro hroot
          have hsig : u (γ - w γ) ∈ d.signedRoots := by
            have : u (γ - w γ) = -(a + δ) := by rw [hsub_eq, neg_neg]
            rw [this]
            exact signed_neg ((d.mem_signedRoots _).mpr (.inl hroot))
          have hmem : γ - w γ ∈ d.signedRoots := by
            -- Pull back via u⁻¹? Even simpler: u is a bijection on d.signedRoots!
            have himg : d.signedRoots.image u = d.signedRoots := by
              apply Finset.eq_of_subset_of_card_le
              · exact Finset.image_subset_iff.mpr hus
              · rw [Finset.card_image_of_injective _ u.injective]
            rw [← himg, Finset.mem_image] at hsig
            obtain ⟨x, hx, hxu⟩ := hsig
            exact (u.injective hxu) ▸ hx
          exact hndiff hmem
        intro hz
        exact rootVec_ne h hδ (gd.single_injective hδp hnot_root (rootVec_weight hs p hδ) hz)
    · -- Case ⟨ξ, γ^∨⟩ = 2, so ⟨δ, a^∨⟩ = 0: bracket vanishes by `DominantRoot.perp_zero`
      have hδp : Lattice.pair δ (d.coroot a) = 0 := by omega
      have hz : p.lowerMap a (rootVec p δ) = 0 :=
        gd.perp_zero h hδp (d.signedRoot_ne ⟨δ, hδ⟩) (rootVec_weight hs p hδ)
      constructor
      · intro hne; exact (hne hz).elim
      · rintro (⟨h1, _⟩ | h3) <;> omega
    · -- Case ⟨ξ, γ^∨⟩ = 3, so ⟨δ, a^∨⟩ = -1: bracket nonzero by `DominantRoot.triple_end`
      have hδp : Lattice.pair δ (d.coroot a) = -1 := by omega
      let b := -δ
      have hb_sig : b ∈ d.signedRoots := signed_neg hδ
      have hbp : Lattice.pair b (d.coroot a) = 1 := by simp [b, neg_pair, hδp]
      have hb : b ∈ d.roots := gd.from_signed hb_sig (by omega)
      have hab_eq : a + b = -u ξ := by
        rw [hsum, map_add, huγ]; change a + -u (w γ) = -(-a + u (w γ)); abel
      have hab_sig : a + b ∈ d.signedRoots := by
        rw [hab_eq]; exact signed_neg (hus ξ hξs)
      have hab : a + b ∈ d.roots :=
        gd.from_signed hab_sig (by rw [add_pair, gd.two, hbp]; decide)
      have hne : p.lowerMap a (rootVec p δ) ≠ 0 := by
        have hr : rootVec p δ = (p.root b hb).minus.vector := by
          rw [rootVec_of_neg hs p hb]
        rw [hr]
        exact gd.triple_end h hb hbp hab
      exact ⟨fun _ => Or.inr h3, fun _ => hne⟩
  constructor
  · intro hΩ
    obtain ⟨_, γ, hγ, hsum, hmet, hdiff⟩ := (mem_Omega d).mp hΩ
    have hdich := omega_pair_dichotomy hs hd hw hγ hξs hsum
    have h1 : Lattice.pair ξ (signedCoroot d γ) = 1 := by
      have hm := hdich.2.1
      rw [← hmet] at hm
      exact mul_right_cancel₀ (signedRoot_metric_pos hγ).ne' (by linarith)
    exact ⟨γ, hγ, hsum, (bracket_criterion γ hγ hsum).mpr (Or.inl ⟨h1, hdiff⟩)⟩
  · rintro ⟨γ, hγ, hsum, had⟩
    have hdich := omega_pair_dichotomy hs hd hw hγ hξs hsum
    rcases (bracket_criterion γ hγ hsum).mp had with ⟨h1, hdiff⟩ | h3
    · refine (mem_Omega d).mpr ⟨hξfix, γ, hγ, hsum, ?_, hdiff⟩
      rw [hdich.2.1, h1, one_mul]
    · exact (hdich.2.2.2.2 h3).2.2.2.2

end ObstructionSet

/-! ## Section 4: `lem:ranks` — Exact orbit differential ranks `p(w) + a(w)` for arbitrary `w² = 1` -/

section OrbitDifferentialRanks

variable {K A : Type} [Field K] [Infinite K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}

/-! ### Toral coordinates and the group-side differential `1 - Ad(n_w)` -/

/-- Basis embedding `(Fin F.rank → K) →ₗ[K] G.lie` onto `subgroupLie F.T.τ.range` via
the differentiated coordinate cocharacters. -/
def toralAxes (F : G.Flag) : (Fin F.rank → K) →ₗ[K] G.lie :=
  Fintype.linearCombination K fun i => F.T.cocharacterTangent (Pi.basisFun ℤ (Fin F.rank) i)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem toralAxes_mem (F : G.Flag) (x : Fin F.rank → K) :
    toralAxes F x ∈ subgroupLie F.T.τ.range :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    ((F.T.cocharacter_frame (Pi.basisFun ℤ (Fin F.rank))).toral i)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem toralAxes_injective (F : G.Flag) : Function.Injective (toralAxes F) := by
  intro x y h
  funext i
  have q := F.T.cocharacter_frame (Pi.basisFun ℤ (Fin F.rank))
  exact (q.coordinate x i).symm.trans ((congrArg
    (F.T.dChar (dualChar (Pi.basisFun ℤ (Fin F.rank)) i)) h).trans (q.coordinate y i))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem toralAxes_range (F : G.Flag) :
    (toralAxes F).range = subgroupLie F.T.τ.range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; exact toralAxes_mem F x
  · intro v hv; exact ⟨_, (F.T.cocharacter_frame (Pi.basisFun ℤ (Fin F.rank))).sum hv⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem toralAxes_char (F : G.Flag) (x : Fin F.rank → K) (a : F.P) :
    F.T.dChar a (toralAxes F x) = ∑ i, (a i : K) * x i := by
  rw [toralAxes, Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, (F.T.cocharacter_frame (Pi.basisFun ℤ (Fin F.rank))).pairing, smul_eq_mul, mul_comm]
  congr 1
  have hcoord : Lattice.pair a (Pi.basisFun ℤ (Fin F.rank) i) = a i := by
    rw [Lattice.pair, Pi.basisFun_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [hcoord]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem toralAxes_integral (F : G.Flag) {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range)
    {y : F.Y} (he : ∀ a : F.P, F.T.dChar a v = (Lattice.pair a y : K)) :
    toralAxes F (fun i => (y i : K)) = v :=
  (F.T.cocharacter_frame (Pi.basisFun ℤ (Fin F.rank))).integral_sum hv he

theorem toral_localAd_mem {d : F.Data} (r : d.RootRank) {w : F.P ≃ₗ[ℤ] F.P}
    {n : G.Point K} (himp : F.Implements n w.toLinearMap)
    {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range) :
    localAd n v ∈ subgroupLie F.T.τ.range := by
  apply r.central
  have he := himp.adjoint (F.T.tangent_weight_zero hv)
  rwa [map_zero] at he

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem toral_localAd_char {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    (himp : F.Implements n w.toLinearMap) (hn : n ^ 2 = 1)
    {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range) (a : F.P) :
    F.T.dChar a (localAd n v) = F.T.dChar (w a) v := by
  apply Eq.symm
  apply F.T.dChar_eq hv (w a) (z := (conjugate n⁻¹).pull (F.T.charLift a))
  intro t
  obtain ⟨u, hu, he⟩ := himp t
  have hi : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hn])
  rw [hi] at hu
  rw [localAd_pull, hi, hu, F.T.charLift_eval]
  exact congrArg Units.val (he a).symm

/-- On the toral Lie algebra `t`, `1 - Ad(n_w)` is conjugate via `toralAxes` to the transpose of
the mod-2 difference matrix `diffMatrix w`. -/
theorem group_diff_toralAxes {d : F.Data} (r : d.RootRank) {w : F.P ≃ₗ[ℤ] F.P}
    {n : G.Point K} (himp : F.Implements n w.toLinearMap) (hn : n ^ 2 = 1)
    (x : Fin F.rank → K) :
    (LinearMap.id - localAd n : G.lie →ₗ[K] G.lie) (toralAxes F x) =
      toralAxes F (((diffMatrix w)ᵀ.map (Int.castRingHom K)).mulVecLin x) := by
  have hmem1 : (LinearMap.id - localAd n : G.lie →ₗ[K] G.lie) (toralAxes F x) ∈ subgroupLie F.T.τ.range :=
    Submodule.sub_mem _ (toralAxes_mem F x) (toral_localAd_mem r himp (toralAxes_mem F x))
  apply sub_eq_zero.mp
  apply F.T.dChar_detect (Submodule.sub_mem _ hmem1 (toralAxes_mem F _))
  intro a
  rw [map_sub, sub_eq_zero]
  change F.T.dChar a (toralAxes F x - localAd n (toralAxes F x)) = _
  rw [map_sub, toral_localAd_char himp hn (toralAxes_mem F x), toralAxes_char, toralAxes_char,
    toralAxes_char]
  have hsub : ∑ i, (a i : K) * x i - ∑ i, ((w a) i : K) * x i =
      ∑ i, (((a - w a) i : ℤ) : K) * x i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, Int.cast_sub, sub_mul]
  rw [hsub]
  have hmul : ∀ i, (((a - w a) i : ℤ) : K) = ∑ j, ((diffMatrix w i j : ℤ) : K) * (a j : K) := by
    intro i
    have hi := congrFun (diffMatrix_mulVec w a) i
    rw [← hi, Matrix.mulVec, dotProduct, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul]
  simp_rw [hmul, Finset.sum_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Matrix.transpose_apply, Int.coe_castRingHom, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **`lem:ranks` (Group side)** for ANY Weyl involution `w² = 1` and ANY lift `n_w : G.Point K`
implementing `w` with `n_w ^ 2 = 1`:
`dim_K im(1 - Ad(n_w)) = p(w) + a(w)`. -/
theorem group_differential_rank {d : F.Data} (r : d.RootRank) {w : F.P ≃ₗ[ℤ] F.P}
    (hw : Function.Involutive w) (hsig : ∀ {α : F.P}, α ∈ d.signedRoots → w α ∈ d.signedRoots)
    {n : G.Point K} (himp : F.Implements n w.toLinearMap) (hn : n ^ 2 = 1) :
    Module.finrank K (LinearMap.range (LinearMap.id - localAd n)) = p_w d w + a_w w := by
  let := G.finite_lie
  let D : G.lie →ₗ[K] G.lie := LinearMap.id - localAd n
  -- (1) Toral contribution = a(w)
  let M_T : Submodule K G.lie := (D.comp (toralAxes F)).range
  have hMT_le : M_T ≤ D.range := LinearMap.range_comp_le_range _ _
  have hMT_toral : M_T ≤ subgroupLie F.T.τ.range := by
    rintro _ ⟨x, rfl⟩
    change D (toralAxes F x) ∈ _
    rw [group_diff_toralAxes r himp hn]
    exact toralAxes_mem F _
  have hMT_rank : Module.finrank K M_T = a_w w := by
    let Tmat : (Fin F.rank → K) →ₗ[K] (Fin F.rank → K) :=
      ((diffMatrix w)ᵀ.map (Int.castRingHom K)).mulVecLin
    have hcomp : D.comp (toralAxes F) = (toralAxes F).comp Tmat := by
      apply LinearMap.ext
      intro x
      exact group_diff_toralAxes r himp hn x
    have hr1 : Module.finrank K M_T = Module.finrank K Tmat.range := by
      change Module.finrank K (D.comp (toralAxes F)).range = _
      rw [hcomp, LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective (toralAxes F) (toralAxes_injective F) Tmat.range).finrank_eq.symm
    rw [hr1]
    change (((diffMatrix w).map (Int.castRingHom K))ᵀ).rank = a_w w
    rw [Matrix.rank_transpose]
    exact OrbitLattice.rank_mod_two (diffMatrix w) K
  -- (2) Fixed root vectors are killed by D = 1 - Ad(n) (in char 2, c^2 = 1 → c = 1)
  have hfix_zero : ∀ (i : d.signedRoots), w i.val = i.val → D (d.signedVector i) = 0 := by
    intro i hwi
    have hwt : F.T.Weight i.val (localAd n (d.signedVector i)) := by
      have ht := himp.adjoint (d.signedVector_weight i)
      change F.T.Weight (w i.val) _ at ht
      rwa [hwi] at ht
    obtain ⟨c, hc⟩ := r.weight i _ hwt
    have hsq : localAd n (localAd n (d.signedVector i)) = d.signedVector i := by
      rw [← localAd_mul, ← pow_two, hn, localAd_one]
    rw [hc, map_smul, hc, smul_smul] at hsq
    have hc2 : c ^ 2 = 1 ^ 2 := by
      rw [sq, one_pow]
      have h1 : (c * c) • d.signedVector i = (1 : K) • d.signedVector i := by
        rw [one_smul]; exact hsq
      exact smul_left_injective K (d.signedVector_ne i) h1
    have hc1 : c = 1 := frobenius_inj K 2 hc2
    change d.signedVector i - localAd n (d.signedVector i) = 0
    rw [hc, hc1, one_smul, sub_self]
  -- (3) Moved orbits contribute p(w) independent vectors disjoint from t
  let v_orb (α : movedOrbits d w) : G.lie :=
    d.signedVector ⟨α.val, (Finset.mem_filter.mp (Finset.mem_filter.mp α.property).1).1⟩
  let u_orb (α : movedOrbits d w) : G.lie := D (v_orb α)
  let M_orb : Submodule K G.lie := Submodule.span K (Set.range u_orb)
  have hMorb_le : M_orb ≤ D.range := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact ⟨v_orb α, rfl⟩
  have hproj_u : ∀ (α β : movedOrbits d w),
      d.weightProj α.val (u_orb β) = if α = β then v_orb α else 0 := by
    intro α β
    have hvβ : F.T.Weight β.val (v_orb β) := d.signedVector_weight _
    have hnvβ : F.T.Weight (w β.val) (localAd n (v_orb β)) := himp.adjoint hvβ
    have hne_w : α.val ≠ w β.val := by
      intro heq
      exact Finset.disjoint_left.mp (movedOrbits_disjoint_image d hw) α.property
        (Finset.mem_image.mpr ⟨β.val, β.property, heq.symm⟩)
    change d.weightProj α.val (v_orb β - localAd n (v_orb β)) = _
    rw [map_sub, d.weightProj_other hne_w hnvβ, sub_zero]
    by_cases hαβ : α = β
    · subst hαβ; rw [ite_eq_left rfl, d.weightProj_same hvβ]
    · rw [ite_eq_right hαβ, d.weightProj_other (fun h => hαβ (Subtype.ext h)) hvβ]
  have hu_indep : LinearIndependent K u_orb := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro c hc α
    have hp := congrArg (d.weightProj α.val) hc
    rw [map_sum, map_zero, Finset.sum_eq_single α] at hp
    · rw [map_smul, hproj_u α α, ite_eq_left rfl] at hp
      exact (smul_eq_zero.mp hp).resolve_right (d.signedVector_ne _)
    · intro β _ hβα
      rw [map_smul, hproj_u α β, ite_eq_right (Ne.symm hβα), smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hMorb_rank : Module.finrank K M_orb = p_w d w := by
    rw [finrank_span_eq_card hu_indep, Fintype.card_coe, movedOrbits_card_eq_p_w d hw hsig]
  have hdisj : Disjoint M_T M_orb := by
    rw [Submodule.disjoint_def]
    intro x hxT hxO
    have hx_toral : x ∈ subgroupLie F.T.τ.range := hMT_toral hxT
    have hx_zero : F.T.Weight 0 x := F.T.tangent_weight_zero hx_toral
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hxO
    have hc_zero : ∀ α : movedOrbits d w, c α = 0 := by
      intro α
      have hαne : α.val ≠ 0 :=
        d.signedRoot_ne ⟨α.val, (Finset.mem_filter.mp (Finset.mem_filter.mp α.property).1).1⟩
      have hp := d.weightProj_other hαne hx_zero
      rw [map_sum, Finset.sum_eq_single α] at hp
      · rw [map_smul, hproj_u α α, ite_eq_left rfl] at hp
        exact (smul_eq_zero.mp hp).resolve_right (d.signedVector_ne _)
      · intro β _ hβα
        rw [map_smul, hproj_u α β, ite_eq_right (Ne.symm hβα), smul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    simp [hc_zero]
  -- (4) Full range = M_T ⊔ M_orb
  have hrange_eq : D.range = M_T ⊔ M_orb := by
    apply le_antisymm _ (sup_le hMT_le hMorb_le)
    rintro _ ⟨v, rfl⟩
    obtain ⟨⟨⟨xt, hxt⟩, coords⟩, rfl⟩ := r.onto v
    rw [d.rootEmbedding_apply, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => ?_)
    · obtain ⟨y, hy⟩ := (toralAxes_range F).ge hxt
      exact Submodule.mem_sup_left ⟨y, by change D (toralAxes F y) = D xt; rw [hy]⟩
    · rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hfix : w i.val = i.val
      · rw [hfix_zero i hfix]; exact Submodule.zero_mem _
      · have hmov : i.val ∈ movedRoots d w := Finset.mem_filter.mpr ⟨i.property, hfix⟩
        rw [movedRoots_eq_union_movedOrbits d hw hsig, Finset.mem_union] at hmov
        rcases hmov with horb | himg
        · let α : movedOrbits d w := ⟨i.val, horb⟩
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨α, rfl⟩)
        · obtain ⟨βval, hβ, hβeq⟩ := Finset.mem_image.mp himg
          let β : movedOrbits d w := ⟨βval, hβ⟩
          have hwt : F.T.Weight i.val (localAd n (v_orb β)) := by
            have ht : F.T.Weight (w βval) (localAd n (v_orb β)) :=
              himp.adjoint (d.signedVector_weight
                ⟨β.val, (Finset.mem_filter.mp (Finset.mem_filter.mp β.property).1).1⟩)
            exact hβeq ▸ ht
          have hne_nv : localAd n (v_orb β) ≠ 0 :=
            (localAdEquiv n).map_ne_zero_iff.mpr (d.signedVector_ne _)
          obtain ⟨c, hc⟩ := r.spans (d.signedRoot_ne i) hwt hne_nv (d.signedVector_weight i)
          rw [hc, map_smul]
          have hDn : D (localAd n (v_orb β)) = -u_orb β := by
            change localAd n (v_orb β) - localAd n (localAd n (v_orb β)) =
              -(v_orb β - localAd n (v_orb β))
            rw [← localAd_mul, ← pow_two, hn, localAd_one, neg_sub]
          rw [hDn]
          exact Submodule.smul_mem _ c
            (Submodule.neg_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨β, rfl⟩)))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq M_T M_orb
  rw [hdisj.eq_bot, finrank_bot, add_zero, ← hrange_eq, hMT_rank, hMorb_rank] at hsum
  change Module.finrank K D.range = p_w d w + a_w w
  omega

/-! ### Strongly orthogonal cascade for an arbitrary Weyl involution `w` -/

/-- A strongly orthogonal cascade `C ⊆ d.roots` whose reflections expand `w`. -/
structure InvolutionCascade (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) (C : Finset F.P) : Prop where
  sub : C ⊆ d.roots
  orth : ∀ β ∈ C, ∀ β' ∈ C, β ≠ β' → Lattice.pair β (d.coroot β') = 0
  strong : ∀ β ∈ C, ∀ β' ∈ C, β ≠ β' → β + β' ∉ d.signedRoots
  expand : ∀ x : F.P, x - w x = ∑ β ∈ C, Lattice.pair x (d.coroot β) • β

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem cascade_strong_of_add_closed {d : F.Data} (hs : d.Signed)
    {S C : Finset F.P} (hS : S ⊆ d.roots)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ d.roots → a + b ∈ S)
    (hcas : Cascade d.coroot S C) :
    ∀ β ∈ C, ∀ β' ∈ C, β ≠ β' → β + β' ∉ d.signedRoots := by
  induction hcas with
  | empty => intro β hβ; simp at hβ
  | @step S C' a high rest ih =>
    intro β hβ β' hβ' hne hsum
    have hpos : β + β' ∈ d.roots := by
      rcases (d.mem_signedRoots _).mp hsum with hp | hm
      · exact hp
      · exfalso
        have h1 := hs.positive β (hS ((Cascade.step high rest).subset hβ))
        have h2 := hs.positive β' (hS ((Cascade.step high rest).subset hβ'))
        have h3 := hs.positive _ hm
        rw [Data.height, neg_pair] at h3
        change 0 < -d.height (β + β') at h3
        rw [d.height_add] at h3
        omega
    have hsumS : β + β' ∈ S :=
      hadd β ((Cascade.step high rest).subset hβ) β' ((Cascade.step high rest).subset hβ') hpos
    rcases Finset.mem_insert.mp hβ with rfl | hβC
    · have hβ'C := (Finset.mem_insert.mp hβ').resolve_left hne.symm
      have hmem' := rest.subset hβ'C
      have heq := high.2 (β + β') hsumS (by
        rw [add_sub_cancel_left]
        exact AddSubmonoid.subset_closure (Finset.mem_filter.mp hmem').1)
      have hβ'0 : β' = 0 := add_left_cancel (heq.trans (add_zero β).symm)
      exact ((d.positive _).mp (hS (Finset.mem_filter.mp hmem').1)).1 hβ'0
    · rcases Finset.mem_insert.mp hβ' with rfl | hβ'C
      · have hmem := rest.subset hβC
        have heq := high.2 (β + β') hsumS (by
          rw [add_sub_cancel_right]
          exact AddSubmonoid.subset_closure (Finset.mem_filter.mp hmem).1)
        have hβ0 : β = 0 := add_right_cancel (heq.trans (zero_add β').symm)
        exact ((d.positive _).mp (hS (Finset.mem_filter.mp hmem).1)).1 hβ0
      · apply ih ((Finset.filter_subset _ _).trans hS)
        · intro x hx y hy hxy
          obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
          obtain ⟨hyS, hyp⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hadd x hxS y hyS hxy, by rw [add_pair, hxp, hyp, add_zero]⟩
        · exact hβC
        · exact hβ'C
        · exact hne
        · exact hsum

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Any `Cascade d.coroot (d.roots.filter (fun α => w α = -α)) C` expanding `w` is an
`InvolutionCascade` (pairwise orthogonality and strong orthogonality are automatic). -/
theorem InvolutionCascade.of_cascade {d : F.Data} (hs : d.Signed) {w : F.P ≃ₗ[ℤ] F.P}
    {C : Finset F.P} (hcas : Cascade d.coroot (d.roots.filter (fun α => w α = -α)) C)
    (hexp : ∀ x : F.P, x - w x = ∑ β ∈ C, Lattice.pair x (d.coroot β) • β) :
    InvolutionCascade d w C where
  sub := hcas.subset.trans (Finset.filter_subset _ _)
  orth := fun β hβ β' hβ' hne =>
    d.perpendicular hcas (Finset.filter_subset _ _) hβ hβ' hne
  strong := cascade_strong_of_add_closed hs (Finset.filter_subset _ _) (fun a ha b hb hab => by
    obtain ⟨_, hwa⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hwb⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hab, by rw [map_add, hwa, hwb, neg_add]⟩) hcas
  expand := hexp

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- For `w = d.w₀` (with `d.Expansion` and `d.Signed`), `d.cascade` is an
`InvolutionCascade d d.w₀ d.cascade`. -/
theorem InvolutionCascade.of_w₀ {d : F.Data} (hs : d.Signed) (he : d.Expansion) :
    InvolutionCascade d d.w₀ d.cascade where
  sub := d.recursion.subset
  orth := fun _ hβ _ hβ' hne => d.perpendicular d.recursion (Finset.Subset.refl _) hβ hβ' hne
  strong := cascade_strong_of_add_closed hs (Finset.Subset.refl _) (fun _ _ _ _ h => h) d.recursion
  expand := he

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem InvolutionCascade.no_mix {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} {C : Finset F.P} (hc : InvolutionCascade d w C)
    {β β' : F.P} (hβ : β ∈ C) (hβ' : β' ∈ C) (hne : β ≠ β')
    {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    m • β + n • β' ≠ 0 ∧ m • β + n • β' ∉ d.signedRoots := by
  have hβr := hc.sub hβ
  have hβ'r := hc.sub hβ'
  have hβs : β ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl hβr)
  have hβ's : β' ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl hβ'r)
  have hne0 : m • β + n • β' ≠ 0 := by
    intro h0
    have hp := congrArg (fun x => Lattice.pair x (d.coroot β)) h0
    rw [zero_pair, add_pair, smul_pair, smul_pair, (d.reflection β hβr).1,
      hc.orth β' hβ' β hβ hne.symm, mul_zero, add_zero] at hp
    omega
  refine ⟨hne0, fun hmem => ?_⟩
  have hb1 := abs_pair_le_three hs hd hmem hβs
  have hb2 := abs_pair_le_three hs hd hmem hβ's
  rw [signedCoroot_of_mem_roots d hβr, add_pair, smul_pair, smul_pair,
    (d.reflection β hβr).1, hc.orth β' hβ' β hβ hne.symm, mul_zero, add_zero] at hb1
  rw [signedCoroot_of_mem_roots d hβ'r, add_pair, smul_pair, smul_pair,
    hc.orth β hβ β' hβ' hne, (d.reflection β' hβ'r).1, mul_zero, zero_add] at hb2
  have hm1 : m = 1 ∨ m = -1 := by omega
  have hn1 : n = 1 ∨ n = -1 := by omega
  have hsub_not : β - β' ∉ d.signedRoots := by
    intro hsub
    have hr := hs.reflect hβ'r hsub
    rw [d.reflection_apply, sub_pair, hc.orth β hβ β' hβ' hne, (d.reflection β' hβ'r).1] at hr
    have heq : β - β' - (0 - 2 : ℤ) • β' = β + β' := by module
    exact hc.strong β hβ β' hβ' hne (heq ▸ hr)
  rcases hm1 with rfl | rfl <;> rcases hn1 with rfl | rfl
  · rw [one_smul, one_smul] at hmem; exact hc.strong β hβ β' hβ' hne hmem
  · rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at hmem; exact hsub_not hmem
  · have : -(β - β') ∈ d.signedRoots := by
      simpa [show -(β - β') = (-1 : ℤ) • β + (1 : ℤ) • β' by module] using hmem
    exact hsub_not (by simpa [neg_neg] using signed_neg this)
  · have : -(β + β') ∈ d.signedRoots := by
      simpa [show -(β + β') = (-1 : ℤ) • β + (-1 : ℤ) • β' by module] using hmem
    exact hc.strong β hβ β' hβ' hne (by simpa [neg_neg] using signed_neg this)

/-- Concrete involutive lift `n_C = ∏_{β ∈ C} (p.root β).n` of `w` from any
`InvolutionCascade d w C`. -/
def cascadeLift {d : F.Data} (p : d.RootGroups) {C : Finset F.P} (hsub : C ⊆ d.roots) :
    G.Point K :=
  (C.attach.toList.map fun β => (p.root β.val (hsub β.property)).n).prod

omit [Algebra.FiniteType K A] in
theorem cascadeLift_spec {d : F.Data} {p : d.RootGroups} (h : p.RootSpaces) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} {C : Finset F.P} (hc : InvolutionCascade d w C) :
    (cascadeLift p hc.sub) ^ 2 = 1 ∧ F.Implements (cascadeLift p hc.sub) w.toLinearMap := by
  have hs := h.support.signed
  have hwt_zero : ∀ (β β' : C), β ≠ β' → ∀ (m n : ℤ), m ≠ 0 → n ≠ 0 →
      ∀ v : G.lie, F.T.Weight (m • β.val + n • β'.val) v → v = 0 := by
    intro β β' hne m n hm hn v hv
    by_contra hv0
    have hnm := hc.no_mix hs hd β.property β'.property (Subtype.val_injective.ne hne) hm hn
    exact hnm.2 ((d.mem_signedRoots _).mpr (h.support _ hnm.1 _ hv0 hv))
  have hcomm_n : ∀ (β β' : C), β ≠ β' →
      Commute (p.root β.val (hc.sub β.property)).n (p.root β'.val (hc.sub β'.property)).n := by
    intro β β' hne
    have hpp : ∀ x y, Commute ((p.root β.val (hc.sub β.property)).plus.u x)
        ((p.root β'.val (hc.sub β'.property)).plus.u y) :=
      (p.root β.val (hc.sub β.property)).plus.commutes (p.root β'.val (hc.sub β'.property)).plus
        (fun i j hi hj v hv => hwt_zero β β' hne i j (by omega) (by omega) v hv)
    have hmm : ∀ x y, Commute ((p.root β.val (hc.sub β.property)).minus.u x)
        ((p.root β'.val (hc.sub β'.property)).minus.u y) :=
      (p.root β.val (hc.sub β.property)).minus.commutes (p.root β'.val (hc.sub β'.property)).minus
        (fun i j hi hj v hv => by
          rw [smul_neg, smul_neg, ← neg_smul, ← neg_smul] at hv
          exact hwt_zero β β' hne (-i) (-j) (by omega) (by omega) v hv)
    have hpm : ∀ x y, Commute ((p.root β.val (hc.sub β.property)).plus.u x)
        ((p.root β'.val (hc.sub β'.property)).minus.u y) :=
      (p.root β.val (hc.sub β.property)).plus.commutes (p.root β'.val (hc.sub β'.property)).minus
        (fun i j hi hj v hv => by
          rw [smul_neg, ← neg_smul] at hv
          exact hwt_zero β β' hne i (-j) (by omega) (by omega) v hv)
    have hmp : ∀ x y, Commute ((p.root β.val (hc.sub β.property)).minus.u x)
        ((p.root β'.val (hc.sub β'.property)).plus.u y) :=
      fun x y => ((p.root β'.val (hc.sub β'.property)).plus.commutes
        (p.root β.val (hc.sub β.property)).minus (fun i j hi hj v hv => by
          rw [smul_neg, ← neg_smul] at hv
          exact hwt_zero β' β hne.symm i (-j) (by omega) (by omega) v hv) y x).symm
    have hnp : ∀ x, Commute (p.root β.val (hc.sub β.property)).n
        ((p.root β'.val (hc.sub β'.property)).plus.u x) := by
      intro x
      rw [(p.root β.val (hc.sub β.property)).representative]
      exact ((hpp 1 x).mul_left (hmp 1 x)).mul_left (hpp 1 x)
    have hnm : ∀ x, Commute (p.root β.val (hc.sub β.property)).n
        ((p.root β'.val (hc.sub β'.property)).minus.u x) := by
      intro x
      rw [(p.root β.val (hc.sub β.property)).representative]
      exact ((hpm 1 x).mul_left (hmm 1 x)).mul_left (hpm 1 x)
    rw [(p.root β'.val (hc.sub β'.property)).representative]
    exact ((hnp 1).mul_right (hnm 1)).mul_right (hnp 1)
  have hinv : (cascadeLift p hc.sub)⁻¹ = cascadeLift p hc.sub :=
    OrderedProduct.inverse (Finset.nodup_toList _) hcomm_n
      (fun β => (p.root β.val (hc.sub β.property)).inv)
  have hsq : (cascadeLift p hc.sub) ^ 2 = 1 := by
    rw [pow_two]
    nth_rw 1 [← hinv]
    exact inv_mul_cancel _
  -- Check `Implements` on any nodup list of elements of C
  have hlist : ∀ (L : List C), L.Nodup →
      ∃ u : Module.End ℤ F.P,
        F.Implements (L.map fun β => (p.root β.val (hc.sub β.property)).n).prod u ∧
        ∀ x : F.P, u x = x - (L.map fun β => Lattice.pair x (d.coroot β.val) • β.val).sum := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨1, Implements.one, fun x => ?_⟩
      simp
    | cons β L ih =>
      intro hnd
      obtain ⟨hβL, hndL⟩ := List.nodup_cons.mp hnd
      obtain ⟨uL, himpL, huL⟩ := ih hndL
      refine ⟨d.rootReflection β.val * uL,
        (p.root β.val (hc.sub β.property)).implements.mul himpL, fun x => ?_⟩
      change d.rootReflection β.val (uL x) = _
      rw [d.reflection_apply, huL x]
      have hpair_sum : ∀ (M : List C), β ∉ M →
          Lattice.pair (M.map fun γ => Lattice.pair x (d.coroot γ.val) • γ.val).sum (d.coroot β.val) = 0 := by
        intro M
        induction M with
        | nil => intro _; simp
        | cons γ M' ih' =>
          intro hnot
          have hγne : γ.val ≠ β.val := fun e => hnot (by
            rw [show β = γ from Subtype.ext e.symm]; exact List.mem_cons_self ..)
          simp only [List.map_cons, List.sum_cons, add_pair, smul_pair,
            hc.orth γ.val γ.property β.val β.property hγne, mul_zero, zero_add]
          exact ih' (fun h => hnot (List.mem_cons_of_mem _ h))
      rw [sub_pair, hpair_sum L hβL, sub_zero, List.map_cons, List.sum_cons]
      abel
  obtain ⟨u, himp, hu⟩ := hlist C.attach.toList (Finset.nodup_toList _)
  have hu_eq : u = w.toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [hu x]
    have hsum : (C.attach.toList.map fun β => Lattice.pair x (d.coroot β.val) • β.val).sum =
        ∑ β ∈ C, Lattice.pair x (d.coroot β) • β := by
      rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
      simp only [Finset.toList_toFinset]
      exact Finset.sum_attach C (fun β => Lattice.pair x (d.coroot β) • β)
    rw [hsum, ← hc.expand x, sub_sub_cancel]
    rfl
  exact ⟨hsq, hu_eq ▸ himp⟩

/-- **`lem:ranks` (Group side via explicit cascade lift `n_C`)**:
`dim_K im(1 - Ad(n_C)) = p(w) + a(w)`. -/
theorem group_differential_rank_cascadeLift {d : F.Data} {p : d.RootGroups}
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    {C : Finset F.P} (hc : InvolutionCascade d w C) :
    Module.finrank K (LinearMap.range (LinearMap.id - localAd (cascadeLift p hc.sub))) =
      p_w d w + a_w w := by
  obtain ⟨hsq, himp⟩ := cascadeLift_spec h hd hc
  exact group_differential_rank (h.rank ht) hw.involutive hw.signed_mem himp hsq

/-! ### Lie-side differential `ad(X_w)` for `X_w = ∑_{β ∈ C} E_{-β}` (`lem:ranks` Lie side) -/

/-- The nilpotent cascade representative `X_w = ∑_{β ∈ C} E_{-β}` in `Lie G`. -/
def cascadeSumVec {d : F.Data} (p : d.RootGroups) (C : Finset F.P) : G.lie :=
  ∑ β ∈ C, p.vectors β

/-- `X_w = ∑_{β ∈ C} E_{-β}` has restricted square zero for every strongly orthogonal cascade `C`. -/
theorem cascadeSumVec_rsq_zero {d : F.Data} {p : d.RootGroups} (h : p.RootSpaces)
    (hd : d.NoDouble) {w : F.P ≃ₗ[ℤ] F.P} {C : Finset F.P} (hc : InvolutionCascade d w C) :
    G.rsq (cascadeSumVec p C) = 0 := by
  rw [← G.model_rsq, cascadeSumVec]
  have haux : ∀ S : Finset F.P, S ⊆ C → G.model.squareMap (∑ β ∈ S, p.vectors β) = 0 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty]
      have h0 : G.model.squareMap ((0 : K) • (0 : G.lie)) = 0 := by
        rw [G.model.squareMap_smul]; simp
      simpa using h0
    | @insert a S ha ih =>
      intro hsub
      have haC : a ∈ C := hsub (Finset.mem_insert_self a S)
      have hSC : S ⊆ C := (Finset.subset_insert a S).trans hsub
      rw [Finset.sum_insert ha, G.model.squareMap_add,
        G.model_zero _ (p.vectors_square (hc.sub haC)), ih hSC, zero_add, zero_add, map_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbC : b ∈ C := hSC hb
      have hab : a ≠ b := fun e => ha (e ▸ hb)
      have hwt : F.T.Weight ((-1 : ℤ) • a + (-1 : ℤ) • b) (G.model.ad (p.vectors a) (p.vectors b)) := by
        have := (p.vectors_weight (hc.sub haC)).ad (p.vectors_weight (hc.sub hbC))
        simpa [neg_one_smul] using this
      have hnm := hc.no_mix h.support.signed hd haC hbC hab (by decide : (-1 : ℤ) ≠ 0) (by decide : (-1 : ℤ) ≠ 0)
      by_contra hne
      exact hnm.2 ((d.mem_signedRoots _).mpr (h.support _ hnm.1 _ hne hwt))
  exact haux C (Finset.Subset.refl C)

/-- General direct-sum rank additivity for an endomorphism preserving an internal direct sum. -/
theorem finrank_range_of_iSup_invariant {L V ι : Type} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [Fintype ι]
    (D : V →ₗ[L] V) (M : ι → Submodule L V)
    (hinv : ∀ i, ∀ x ∈ M i, D x ∈ M i)
    (hindep : iSupIndep M) (hspan : ⨆ i, M i = ⊤) :
    Module.finrank L D.range = ∑ i, Module.finrank L (D.domRestrict (M i)).range := by
  classical
  let R : ι → Submodule L V := fun i => (D.domRestrict (M i)).range
  have hR_le : ∀ i, R i ≤ M i := by
    rintro i _ ⟨⟨x, hx⟩, rfl⟩
    exact hinv i x hx
  have hR_indep : iSupIndep R := fun i =>
    (hindep i).mono (hR_le i) (iSup₂_mono fun j _ => hR_le j)
  have hmap_le : ∀ S : Finset ι, ∀ x ∈ ⨆ i ∈ S, M i, D x ∈ ⨆ i ∈ S, R i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    | @insert a S ha ih =>
      intro x hx
      rw [Finset.iSup_insert] at hx ⊢
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.add_mem_sup ⟨⟨u, hu⟩, rfl⟩ (ih v hv)
  have hR_sup : ⨆ i, R i = D.range := by
    apply le_antisymm
    · exact iSup_le fun i => LinearMap.range_comp_le_range (M i).subtype D
    · rintro _ ⟨v, rfl⟩
      have hv : v ∈ ⨆ i ∈ (Finset.univ : Finset ι), M i := by
        simp [hspan]
      have hDv := hmap_le Finset.univ v hv
      simpa using hDv
  have hfin_finset : ∀ S : Finset ι,
      Module.finrank L ↥(⨆ i ∈ S, R i) = ∑ i ∈ S, Module.finrank L ↥(R i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hdisj : Disjoint (R a) (⨆ i ∈ S, R i) := by
        refine (hR_indep a).mono_right ?_
        exact iSup₂_le fun j hj => le_iSup₂_of_le j (fun h => ha (h ▸ hj)) le_rfl
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (R a) (⨆ i ∈ S, R i)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
      rw [hadd, ih]
  have huniv : (⨆ i ∈ (Finset.univ : Finset ι), R i) = ⨆ i, R i := by simp
  rw [← hR_sup, ← huniv]
  exact hfin_finset Finset.univ

/-- Submodule of `G.lie` supported on the fiber `f ⁻¹' {i}` of a weight partition `f : F.P → ι`. -/
def fiberBlock {ι : Type} (d : F.Data) (f : F.P → ι) (i : ι) : Submodule K G.lie where
  carrier := {v : G.lie | ∀ b : F.P, f b ≠ i → d.weightProj b v = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy b hb => by rw [map_add, hx b hb, hy b hb, add_zero]
  smul_mem' := fun c _ hx b hb => by rw [map_smul, hx b hb, smul_zero]

theorem fiberBlock_iSupIndep {ι : Type} (d : F.Data) (f : F.P → ι) :
    iSupIndep (fiberBlock d f) := by
  intro i
  rw [Submodule.disjoint_def]
  intro v hv_i hv_other
  apply d.adSplit.zero_of_proj
  intro b
  by_cases hfb : f b = i
  · have hker : (⨆ (j : ι) (_ : j ≠ i), fiberBlock d f j) ≤ LinearMap.ker (d.weightProj b) :=
      iSup₂_le fun j hj x hx => LinearMap.mem_ker.mpr (hx b (fun h => hj (h.symm.trans hfb)))
    exact LinearMap.mem_ker.mp (hker hv_other)
  · exact hv_i b hfb

theorem fiberBlock_iSup_eq_top {ι : Type} (d : F.Data) (f : F.P → ι) :
    ⨆ i, fiberBlock d f i = ⊤ := by
  rw [eq_top_iff]
  intro v _
  apply d.weightProj_induction
  intro b
  refine Submodule.mem_iSup_of_mem (f b) ?_
  intro c hc
  have hne : c ≠ b := fun h => hc (congrArg f h)
  exact d.weightProj_other hne (d.weightProj_weight b v)

theorem fiberBlock_mem_of_weight {ι : Type} (d : F.Data) (f : F.P → ι) {b : F.P} {v : G.lie}
    (hv : F.T.Weight b v) : v ∈ fiberBlock d f (f b) := fun _ hc =>
  d.weightProj_other (fun h => hc (congrArg f h)) hv

theorem weightProj_eq_zero_outside {d : F.Data} (r : d.RootRank) {b : F.P}
    (hb : b ∉ insert 0 d.signedRoots) (v : G.lie) : d.weightProj b v = 0 := by
  by_contra hne
  have hb0 : b ≠ 0 := fun h => hb (by rw [h]; exact Finset.mem_insert_self 0 _)
  have hsig : b ∈ d.signedRoots :=
    (d.mem_signedRoots b).mpr (r.support b hb0 _ hne (d.weightProj_weight b v))
  exact hb (Finset.mem_insert_of_mem hsig)

theorem fiberBlock_ad_mem {ι : Type} {d : F.Data} (r : d.RootRank) (p : d.RootGroups)
    (f : F.P → ι) {β : F.P} (hβ : β ∈ d.roots)
    (hstep : ∀ b ∈ insert 0 d.signedRoots, b + β ∈ insert 0 d.signedRoots → f b = f (b + β))
    {i : ι} {v : G.lie} (hv : v ∈ fiberBlock d f i) :
    G.model.ad (p.vectors β) v ∈ fiberBlock d f i := by
  intro b hfb
  by_cases hb : b ∈ insert 0 d.signedRoots
  · have hsum : (-β) + (b + β) = b := by abel
    have hproj : d.weightProj b (G.model.ad (p.vectors β) v) =
        G.model.ad (p.vectors β) (d.weightProj (b + β) v) := by
      have h1 := d.weightProj_ad (p.vectors_weight hβ) (b + β) v
      rwa [hsum] at h1
    rw [hproj]
    by_cases hbb : b + β ∈ insert 0 d.signedRoots
    · rw [hv (b + β) (by rw [← hstep b hb hbb]; exact hfb), map_zero]
    · rw [weightProj_eq_zero_outside r hbb v, map_zero]
  · exact weightProj_eq_zero_outside r hb _

/-! ### All-even root structure for `InvolutionCascade d w C` -/

section CascadeEvenRoots

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem cascade_pair_fixed {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {C : Finset F.P}
    (hc : InvolutionCascade d w C) {ξ : F.P} (hξ : ξ ∈ fixedRoots d w)
    {β : F.P} (hβ : β ∈ C) : Lattice.pair ξ (d.coroot β) = 0 := by
  have hfix : w ξ = ξ := (Finset.mem_filter.mp hξ).2
  have h0 : ∑ γ ∈ C, Lattice.pair ξ (d.coroot γ) • γ = 0 := by
    rw [← hc.expand ξ, hfix, sub_self]
  have hp := congrArg (fun x => Lattice.pair x (d.coroot β)) h0
  rw [zero_pair, sum_pair, Finset.sum_eq_single β] at hp
  · rw [smul_pair, (d.reflection β (hc.sub hβ)).1] at hp
    omega
  · intro γ hγ hne
    rw [smul_pair, hc.orth γ hγ β hβ hne, mul_zero]
  · exact fun h => (h hβ).elim

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cascade_pair_two_metric {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} {C : Finset F.P} (hc : InvolutionCascade d w C)
    {α β : F.P} (hα : α ∈ d.signedRoots) (hβ : β ∈ C) (hne : α ≠ β) (hneg : α ≠ -β)
    (hp : Lattice.pair α (d.coroot β) = 2 ∨ Lattice.pair α (d.coroot β) = -2) :
    d.metric α α = 2 * d.metric β β ∧
    (Lattice.pair α (d.coroot β) = 2 → Lattice.pair β (signedCoroot d α) = 1) ∧
    (Lattice.pair α (d.coroot β) = -2 → Lattice.pair β (signedCoroot d α) = -1) := by
  have hβr := hc.sub hβ
  have hβs : β ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl hβr)
  have hb := pair_mul_pair_bounds hs hd hα hβs hne hneg
  rw [signedCoroot_of_mem_roots d hβr] at hb
  have h1 := d.metric_pair hβr α
  have h2 := metric_pair_signed hs hα β
  rw [d.metric_symm β α] at h2
  rcases hp with h2p | hm2p
  · have hq : Lattice.pair β (signedCoroot d α) = 1 := by
      have hne0 : Lattice.pair β (signedCoroot d α) ≠ 0 :=
        mt (pair_zero_iff_signed hs hα hβs).mpr (by rw [signedCoroot_of_mem_roots d hβr, h2p]; decide)
      rw [h2p] at hb; omega
    refine ⟨by rw [h2p] at h1; rw [hq, one_mul] at h2; linarith, fun _ => hq, fun h => by omega⟩
  · have hq : Lattice.pair β (signedCoroot d α) = -1 := by
      have hne0 : Lattice.pair β (signedCoroot d α) ≠ 0 :=
        mt (pair_zero_iff_signed hs hα hβs).mpr (by rw [signedCoroot_of_mem_roots d hβr, hm2p]; decide)
      rw [hm2p] at hb; omega
    refine ⟨by rw [hm2p] at h1; rw [hq] at h2; linarith, fun h => by omega, fun _ => hq⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cascade_at_most_one_two {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} {C : Finset F.P} (hc : InvolutionCascade d w C)
    {α β β' : F.P} (hα : α ∈ d.signedRoots) (hβ : β ∈ C) (hβ' : β' ∈ C) (hneC : β ≠ β')
    (h1 : α ≠ β) (h2 : α ≠ -β) (h3 : α ≠ β') (h4 : α ≠ -β')
    (hp : Lattice.pair α (d.coroot β) = 2 ∨ Lattice.pair α (d.coroot β) = -2)
    (hp' : Lattice.pair α (d.coroot β') = 2 ∨ Lattice.pair α (d.coroot β') = -2) : False := by
  have hm1 := (cascade_pair_two_metric hs hd hc hα hβ h1 h2 hp).1
  have hm2 := (cascade_pair_two_metric hs hd hc hα hβ' h3 h4 hp').1
  have hmeq : d.metric β β = d.metric β' β' := by omega
  have horth_m : d.metric β β' = 0 := by
    have h := d.metric_pair (hc.sub hβ') β
    rw [hc.orth β hβ β' hβ' hneC, zero_mul] at h
    omega
  -- Choose signs s, s' ∈ {1, -1} so pair α (coroot β) = 2 * s, pair α (coroot β') = 2 * s'.
  obtain ⟨s, hs1, hsp⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ Lattice.pair α (d.coroot β) = 2 * s := by
    rcases hp with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨s', hs1', hsp'⟩ : ∃ s' : ℤ, (s' = 1 ∨ s' = -1) ∧ Lattice.pair α (d.coroot β') = 2 * s' := by
    rcases hp' with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  have hmaβ : d.metric α β = s * d.metric β β := by
    have h := d.metric_pair (hc.sub hβ) α
    rw [hsp] at h; linarith
  have hmaβ' : d.metric α β' = s' * d.metric β β := by
    have h := d.metric_pair (hc.sub hβ') α
    rw [hsp', ← hmeq] at h; linarith
  have hs_sq : s * s = 1 := by rcases hs1 with rfl | rfl <;> rfl
  have hs'_sq : s' * s' = 1 := by rcases hs1' with rfl | rfl <;> rfl
  have hmet0 : d.metric (α - s • β - s' • β') (α - s • β - s' • β') = 0 := by
    simp only [d.metric_sub, metric_sub_right, d.metric_smul, metric_smul_right,
      d.metric_symm β α, d.metric_symm β' α, d.metric_symm β' β,
      horth_m, ← hmeq, hm1, hmaβ, hmaβ']
    linear_combination -d.metric β β * hs_sq - d.metric β β * hs'_sq
  have hαeq : α = s • β + s' • β' := by
    have h0 := (metric_eq_zero_iff d _).mp hmet0
    have := sub_eq_zero.mp h0
    have := eq_add_of_sub_eq this
    simpa [add_comm] using this
  have hne_s : s ≠ 0 := by rcases hs1 with rfl | rfl <;> decide
  have hne_s' : s' ≠ 0 := by rcases hs1' with rfl | rfl <;> decide
  exact (hc.no_mix hs hd hβ hβ' hneC hne_s hne_s').2 (hαeq ▸ hα)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cascade_fixed_add_unique {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} {C : Finset F.P} (hc : InvolutionCascade d w C)
    {ξ : F.P} (hξ : ξ ∈ fixedRoots d w) {β β' : F.P} (hβ : β ∈ C) (hβ' : β' ∈ C)
    (h1 : ξ + β ∈ d.signedRoots) (h2 : ξ + β' ∈ d.signedRoots) : β = β' := by
  by_contra hne
  have hξs : ξ ∈ d.signedRoots := (Finset.mem_filter.mp hξ).1
  have hpξβ : Lattice.pair ξ (d.coroot β) = 0 := cascade_pair_fixed hc hξ hβ
  have hpξβ' : Lattice.pair ξ (d.coroot β') = 0 := cascade_pair_fixed hc hξ hβ'
  have hmξβ : d.metric ξ β = 0 := by
    have h := d.metric_pair (hc.sub hβ) ξ; rw [hpξβ, zero_mul] at h; omega
  have hmξβ' : d.metric ξ β' = 0 := by
    have h := d.metric_pair (hc.sub hβ') ξ; rw [hpξβ', zero_mul] at h; omega
  have hmββ' : d.metric β β' = 0 := by
    have h := d.metric_pair (hc.sub hβ') β; rw [hc.orth β hβ β' hβ' hne, zero_mul] at h; omega
  have hpair1 : Lattice.pair (ξ + β) (d.coroot β) = 2 := by
    rw [add_pair, hpξβ, (d.reflection β (hc.sub hβ)).1, zero_add]
  have hpair2 : Lattice.pair (ξ + β') (d.coroot β') = 2 := by
    rw [add_pair, hpξβ', (d.reflection β' (hc.sub hβ')).1, zero_add]
  have hne1 : ξ + β ≠ β := fun h => d.signedRoot_ne ⟨ξ, hξs⟩ (add_eq_right.mp h)
  have hneg1 : ξ + β ≠ -β := fun h => by
    have hp := congrArg (fun x => Lattice.pair x (d.coroot β)) h
    rw [hpair1, neg_pair, (d.reflection β (hc.sub hβ)).1] at hp; omega
  have hne2 : ξ + β' ≠ β' := fun h => d.signedRoot_ne ⟨ξ, hξs⟩ (add_eq_right.mp h)
  have hneg2 : ξ + β' ≠ -β' := fun h => by
    have hp := congrArg (fun x => Lattice.pair x (d.coroot β')) h
    rw [hpair2, neg_pair, (d.reflection β' (hc.sub hβ')).1] at hp; omega
  have hm1 := (cascade_pair_two_metric hs hd hc h1 hβ hne1 hneg1 (Or.inl hpair1)).1
  have hm2 := (cascade_pair_two_metric hs hd hc h2 hβ' hne2 hneg2 (Or.inl hpair2)).1
  have hexp1 : d.metric (ξ + β) (ξ + β) = d.metric ξ ξ + d.metric β β := by
    rw [d.index_metric_add, metric_add_right, metric_add_right, d.metric_symm β ξ, hmξβ]; omega
  have hexp2 : d.metric (ξ + β') (ξ + β') = d.metric ξ ξ + d.metric β' β' := by
    rw [d.index_metric_add, metric_add_right, metric_add_right, d.metric_symm β' ξ, hmξβ']; omega
  have hm_eq : d.metric (ξ + β') (ξ + β') = 2 * d.metric ξ ξ := by omega
  have hdot : d.metric (ξ + β) (ξ + β') = d.metric ξ ξ := by
    rw [d.index_metric_add, metric_add_right, metric_add_right, hmξβ', d.metric_symm β ξ, hmξβ,
      hmββ']; omega
  have hpair_top : Lattice.pair (ξ + β) (signedCoroot d (ξ + β')) = 1 := by
    have h := metric_pair_signed hs h2 (ξ + β)
    rw [hdot, hm_eq] at h
    exact mul_right_cancel₀ (signedRoot_metric_pos hξs).ne' (by linarith)
  have hrefl := signedReflection_mem_signedRoots hs h2 h1
  rw [signedReflection_apply, hpair_top, one_smul] at hrefl
  have hdiff : (ξ + β) - (ξ + β') = (1 : ℤ) • β + (-1 : ℤ) • β' := by module
  exact (hc.no_mix hs hd hβ hβ' hne (by decide) (by decide)).2 (hdiff ▸ hrefl)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cascade_even_root_trichotomy {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} {C : Finset F.P} (hc : InvolutionCascade d w C)
    {α : F.P} (hα : α ∈ d.signedRoots)
    (heven : ∀ β ∈ C, Even (Lattice.pair α (d.coroot β))) :
    (α ∈ C ∨ -α ∈ C) ∨
    α ∈ fixedRoots d w ∨
    (∃ β ∈ C,
      (α - β ∈ fixedRoots d w ∧ (α - β) + β = α) ∨
      (α + β ∈ fixedRoots d w ∧ (α + β) - β = α ∧ (α + β) + β ∈ d.signedRoots)) := by
  by_cases hC : α ∈ C ∨ -α ∈ C
  · exact Or.inl hC
  right
  by_cases hall0 : ∀ β ∈ C, Lattice.pair α (d.coroot β) = 0
  · left
    refine Finset.mem_filter.mpr ⟨hα, ?_⟩
    have hsub : α - w α = 0 := by
      rw [hc.expand α]
      exact Finset.sum_eq_zero fun β hβ => by rw [hall0 β hβ, zero_smul]
    exact (sub_eq_zero.mp hsub).symm
  · right
    push Not at hall0
    obtain ⟨β, hβ, hpne⟩ := hall0
    have hne : α ≠ β := fun h => hC (Or.inl (h ▸ hβ))
    have hneg : α ≠ -β := fun h => hC (Or.inr (by rw [h, neg_neg]; exact hβ))
    have hβr := hc.sub hβ
    have hβs : β ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl hβr)
    have hbnd := abs_pair_le_three hs hd hα hβs
    rw [signedCoroot_of_mem_roots d hβr] at hbnd
    obtain ⟨k, hk⟩ := heven β hβ
    have hp2 : Lattice.pair α (d.coroot β) = 2 ∨ Lattice.pair α (d.coroot β) = -2 := by omega
    have hother0 : ∀ γ ∈ C, γ ≠ β → Lattice.pair α (d.coroot γ) = 0 := by
      intro γ hγ hγne
      by_contra hpγne
      have hneγ : α ≠ γ := fun h => hC (Or.inl (h ▸ hγ))
      have hnegγ : α ≠ -γ := fun h => hC (Or.inr (by rw [h, neg_neg]; exact hγ))
      have hγr := hc.sub hγ
      have hγs : γ ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl hγr)
      have hbndγ := abs_pair_le_three hs hd hα hγs
      rw [signedCoroot_of_mem_roots d hγr] at hbndγ
      obtain ⟨k', hk'⟩ := heven γ hγ
      have hp2γ : Lattice.pair α (d.coroot γ) = 2 ∨ Lattice.pair α (d.coroot γ) = -2 := by omega
      exact cascade_at_most_one_two hs hd hc hα hβ hγ hγne.symm hne hneg hneγ hnegγ hp2 hp2γ
    have hmet := cascade_pair_two_metric hs hd hc hα hβ hne hneg hp2
    refine ⟨β, hβ, ?_⟩
    rcases hp2 with h2 | hm2
    · left
      have hq := hmet.2.1 h2
      have hrefl := signedReflection_mem_signedRoots hs hα hβs
      rw [signedReflection_apply, hq, one_smul] at hrefl
      have hξs : α - β ∈ d.signedRoots := by
        simpa [neg_sub] using signed_neg hrefl
      have hξfix : α - β ∈ fixedRoots d w := by
        refine Finset.mem_filter.mpr ⟨hξs, ?_⟩
        have hsub : (α - β) - w (α - β) = 0 := by
          rw [hc.expand (α - β)]
          refine Finset.sum_eq_zero fun γ hγ => ?_
          by_cases hγβ : γ = β
          · subst hγβ; rw [sub_pair, h2, (d.reflection γ hβr).1, sub_self, zero_smul]
          · rw [sub_pair, hother0 γ hγ hγβ, hc.orth β hβ γ hγ (Ne.symm hγβ), sub_self, zero_smul]
        exact (sub_eq_zero.mp hsub).symm
      exact ⟨hξfix, sub_add_cancel α β⟩
    · right
      have hq := hmet.2.2 hm2
      have hrefl := signedReflection_mem_signedRoots hs hα hβs
      rw [signedReflection_apply, hq, neg_one_smul, sub_neg_eq_add, add_comm] at hrefl
      have hξfix : α + β ∈ fixedRoots d w := by
        refine Finset.mem_filter.mpr ⟨hrefl, ?_⟩
        have hsub : (α + β) - w (α + β) = 0 := by
          rw [hc.expand (α + β)]
          refine Finset.sum_eq_zero fun γ hγ => ?_
          by_cases hγβ : γ = β
          · rw [hγβ, add_pair, hm2, (d.reflection β hβr).1]; simp
          · rw [add_pair, hother0 γ hγ hγβ, hc.orth β hβ γ hγ (Ne.symm hγβ), add_zero, zero_smul]
        exact (sub_eq_zero.mp hsub).symm
      have htop : (α + β) + β ∈ d.signedRoots := by
        have hr := hs.reflect hβr hα
        rw [d.reflection_apply, hm2] at hr
        have heq : α - (-2 : ℤ) • β = (α + β) + β := by module
        exact heq ▸ hr
      exact ⟨hξfix, add_sub_cancel_right α β, htop⟩

end CascadeEvenRoots

/-- **`lem:ranks` (Lie side)** for ANY Weyl involution `w² = 1` and ANY strongly orthogonal
cascade `C` expanding `w` (`X_w = ∑_{β ∈ C} E_{-β}`):
`dim_K im(ad X_w) = p(w) + a(w)`. -/
theorem lie_differential_rank {d : F.Data} {p : d.RootGroups}
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    {C : Finset F.P} (hc : InvolutionCascade d w C) :
    Module.finrank K (LinearMap.range (G.model.ad (cascadeSumVec p C))) = p_w d w + a_w w := by
  classical
  let := G.finite_lie
  have r : d.RootRank := h.rank ht
  have hs := h.support.signed
  let D : G.lie →ₗ[K] G.lie := G.model.ad (cascadeSumVec p C)
  have hD_sq : ∀ v : G.lie, D (D v) = 0 :=
    G.model.ad_sq (cascadeSumVec p C) (G.model_zero _ (cascadeSumVec_rsq_zero h hd hc))
  -- Parity signature modulo 2 on the cascade coroots
  let par : F.P → (↥C → ZMod 2) := fun b β => (Lattice.pair b (d.coroot β.val) : ZMod 2)
  have hpar_add_C : ∀ (b : F.P) (γ : F.P), γ ∈ C → par (b + γ) = par b := by
    intro b γ hγ
    funext β
    change (Lattice.pair (b + γ) (d.coroot β.val) : ZMod 2) = _
    rw [add_pair, Int.cast_add]
    by_cases hγβ : γ = β.val
    · rw [hγβ, (d.reflection β.val (hc.sub β.property)).1, Int.cast_ofNat]
      change _ + (2 : ZMod 2) = par b β
      simp [par]
    · rw [hc.orth γ hγ β.val β.property hγβ, Int.cast_zero, add_zero]
  have hpar_even_iff : ∀ b : F.P, par b = 0 ↔ ∀ β ∈ C, Even (Lattice.pair b (d.coroot β)) := by
    intro b
    constructor
    · intro h0 β hβ
      have h1 : (Lattice.pair b (d.coroot β) : ZMod 2) = 0 := congrFun h0 ⟨β, hβ⟩
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa using h1)
      exact ⟨k, by omega⟩
    · intro hev
      funext β
      obtain ⟨k, hk⟩ := hev β.val β.property
      change (Lattice.pair b (d.coroot β.val) : ZMod 2) = 0
      rw [hk, Int.cast_add, CharTwo.add_self_eq_zero]
  -- Triples and singletons inside fixedRoots d w
  let tripleCenters : Finset F.P :=
    (fixedRoots d w).filter (fun ξ => ∃ β ∈ C, ξ + β ∈ d.signedRoots)
  let singletons : Finset F.P :=
    (fixedRoots d w).filter (fun ξ => ∀ β ∈ C, ξ + β ∉ d.signedRoots)
  let tripleBeta (ξ : ↥tripleCenters) : F.P :=
    (Finset.mem_filter.mp ξ.property).2.choose
  have htripleBeta_mem : ∀ ξ : ↥tripleCenters, tripleBeta ξ ∈ C :=
    fun ξ => (Finset.mem_filter.mp ξ.property).2.choose_spec.1
  have htripleBeta_top : ∀ ξ : ↥tripleCenters, ξ.val + tripleBeta ξ ∈ d.signedRoots :=
    fun ξ => (Finset.mem_filter.mp ξ.property).2.choose_spec.2
  have htripleBeta_bot : ∀ ξ : ↥tripleCenters, ξ.val - tripleBeta ξ ∈ d.signedRoots := by
    intro ξ
    have hξfix := (Finset.mem_filter.mp ξ.property).1
    have hβ := htripleBeta_mem ξ
    have hr := hs.reflect (hc.sub hβ) (htripleBeta_top ξ)
    rw [d.reflection_apply, add_pair, cascade_pair_fixed hc hξfix hβ,
      (d.reflection _ (hc.sub hβ)).1, zero_add] at hr
    have heq : ξ.val + tripleBeta ξ - (2 : ℤ) • tripleBeta ξ = ξ.val - tripleBeta ξ := by module
    exact heq ▸ hr
  have htripleBeta_eq : ∀ (ξ : ↥tripleCenters) (β : F.P), β ∈ C →
      ξ.val + β ∈ d.signedRoots → β = tripleBeta ξ := fun ξ β hβ htop =>
    cascade_fixed_add_unique hs hd hc (Finset.mem_filter.mp ξ.property).1 hβ
      (htripleBeta_mem ξ) htop (htripleBeta_top ξ)
  -- Helper: triples are disjoint from each other and from ±C and {0}
  have htriple_in_core_false : ∀ (ξ : ↥tripleCenters) (b : F.P),
      (b = ξ.val ∨ b = ξ.val + tripleBeta ξ ∨ b = ξ.val - tripleBeta ξ) →
      b ≠ 0 ∧ b ∉ C ∧ -b ∉ C := by
    intro ξ b hb
    have hξfix := (Finset.mem_filter.mp ξ.property).1
    have hξs : ξ.val ∈ d.signedRoots := (Finset.mem_filter.mp hξfix).1
    have hβ := htripleBeta_mem ξ
    have hβr := hc.sub hβ
    have hξβ0 := cascade_pair_fixed hc hξfix hβ
    have hnot_C : ∀ x ∈ d.signedRoots, x ∈ C ∨ -x ∈ C →
        (∀ γ ∈ C, Lattice.pair x (d.coroot γ) = 0) → False := by
      intro x _ hx hall
      rcases hx with hxC | hnxC
      · have := hall x hxC; rw [(d.reflection x (hc.sub hxC)).1] at this; omega
      · have h1 := hall (-x) hnxC
        have h2 := (d.reflection (-x) (hc.sub hnxC)).1
        rw [neg_pair] at h2; omega
    rcases hb with rfl | rfl | rfl
    · refine ⟨d.signedRoot_ne ⟨_, hξs⟩, fun hC => ?_, fun hC => ?_⟩
      · exact hnot_C _ hξs (Or.inl hC) (fun γ hγ => cascade_pair_fixed hc hξfix hγ)
      · exact hnot_C _ hξs (Or.inr hC) (fun γ hγ => cascade_pair_fixed hc hξfix hγ)
    · refine ⟨d.signedRoot_ne ⟨_, htripleBeta_top ξ⟩, fun hC => ?_, fun hC => ?_⟩
      · by_cases heq : ξ.val + tripleBeta ξ = tripleBeta ξ
        · exact d.signedRoot_ne ⟨_, hξs⟩ (add_eq_right.mp heq)
        · have h0 := hc.orth _ hC _ hβ heq
          rw [add_pair, hξβ0, (d.reflection _ hβr).1] at h0; omega
      · by_cases heq : -(ξ.val + tripleBeta ξ) = tripleBeta ξ
        · have hp := congrArg (fun x => Lattice.pair x (d.coroot (tripleBeta ξ))) heq
          rw [neg_pair, add_pair, hξβ0, (d.reflection _ hβr).1] at hp; omega
        · have h0 := hc.orth _ hC _ hβ heq
          rw [neg_pair, add_pair, hξβ0, (d.reflection _ hβr).1] at h0; omega
    · refine ⟨d.signedRoot_ne ⟨_, htripleBeta_bot ξ⟩, fun hC => ?_, fun hC => ?_⟩
      · by_cases heq : ξ.val - tripleBeta ξ = tripleBeta ξ
        · have hp := congrArg (fun x => Lattice.pair x (d.coroot (tripleBeta ξ))) heq
          rw [sub_pair, hξβ0, (d.reflection _ hβr).1] at hp; omega
        · have h0 := hc.orth _ hC _ hβ heq
          rw [sub_pair, hξβ0, (d.reflection _ hβr).1] at h0; omega
      · by_cases heq : -(ξ.val - tripleBeta ξ) = tripleBeta ξ
        · have : ξ.val = 0 := by
            have h1 : -ξ.val + tripleBeta ξ = tripleBeta ξ := by simpa [neg_sub, sub_eq_add_neg, add_comm] using heq
            exact neg_eq_zero.mp (add_eq_right.mp h1)
          exact d.signedRoot_ne ⟨_, hξs⟩ this
        · have h0 := hc.orth _ hC _ hβ heq
          rw [neg_pair, sub_pair, hξβ0, (d.reflection _ hβr).1] at h0; omega
  have htriple_unique : ∀ (ξ₁ ξ₂ : ↥tripleCenters) (b : F.P),
      (b = ξ₁.val ∨ b = ξ₁.val + tripleBeta ξ₁ ∨ b = ξ₁.val - tripleBeta ξ₁) →
      (b = ξ₂.val ∨ b = ξ₂.val + tripleBeta ξ₂ ∨ b = ξ₂.val - tripleBeta ξ₂) →
      ξ₁ = ξ₂ := by
    intro ξ₁ ξ₂ b h1 h2
    have hξ₁fix := (Finset.mem_filter.mp ξ₁.property).1
    have hξ₂fix := (Finset.mem_filter.mp ξ₂.property).1
    have hβ₁ := htripleBeta_mem ξ₁
    have hβ₂ := htripleBeta_mem ξ₂
    have hpair_eq : ∀ (ξ : ↥tripleCenters) (x : F.P),
        (x = ξ.val → ∀ γ ∈ C, Lattice.pair x (d.coroot γ) = 0) ∧
        (x = ξ.val + tripleBeta ξ → Lattice.pair x (d.coroot (tripleBeta ξ)) = 2 ∧
          ∀ γ ∈ C, γ ≠ tripleBeta ξ → Lattice.pair x (d.coroot γ) = 0) ∧
        (x = ξ.val - tripleBeta ξ → Lattice.pair x (d.coroot (tripleBeta ξ)) = -2 ∧
          ∀ γ ∈ C, γ ≠ tripleBeta ξ → Lattice.pair x (d.coroot γ) = 0) := by
      intro ξ x
      have hfix := (Finset.mem_filter.mp ξ.property).1
      have hβ := htripleBeta_mem ξ
      refine ⟨fun hx γ hγ => hx ▸ cascade_pair_fixed hc hfix hγ,
        fun hx => ⟨by rw [hx, add_pair, cascade_pair_fixed hc hfix hβ, (d.reflection _ (hc.sub hβ)).1, zero_add],
          fun γ hγ hne => by rw [hx, add_pair, cascade_pair_fixed hc hfix hγ, hc.orth _ hβ γ hγ hne.symm, add_zero]⟩,
        fun hx => ⟨by rw [hx, sub_pair, cascade_pair_fixed hc hfix hβ, (d.reflection _ (hc.sub hβ)).1, zero_sub],
          fun γ hγ hne => by rw [hx, sub_pair, cascade_pair_fixed hc hfix hγ, hc.orth _ hβ γ hγ hne.symm, sub_zero]⟩⟩
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact Subtype.ext (h1.symm.trans h2)
    · exfalso; have := (hpair_eq ξ₁ b).1 h1 (tripleBeta ξ₂) hβ₂
      have := ((hpair_eq ξ₂ b).2.1 h2).1; omega
    · exfalso; have := (hpair_eq ξ₁ b).1 h1 (tripleBeta ξ₂) hβ₂
      have := ((hpair_eq ξ₂ b).2.2 h2).1; omega
    · exfalso; have := (hpair_eq ξ₂ b).1 h2 (tripleBeta ξ₁) hβ₁
      have := ((hpair_eq ξ₁ b).2.1 h1).1; omega
    · have hβeq : tripleBeta ξ₁ = tripleBeta ξ₂ := by
        by_contra hne
        have := ((hpair_eq ξ₁ b).2.1 h1).2 (tripleBeta ξ₂) hβ₂ (Ne.symm hne)
        have := ((hpair_eq ξ₂ b).2.1 h2).1; omega
      exact Subtype.ext (add_right_cancel (h1.symm.trans (h2.trans (by rw [hβeq]))))
    · exfalso
      by_cases hβeq : tripleBeta ξ₁ = tripleBeta ξ₂
      · have ha := ((hpair_eq ξ₁ b).2.1 h1).1
        have hb := ((hpair_eq ξ₂ b).2.2 h2).1
        rw [hβeq] at ha; omega
      · have := ((hpair_eq ξ₁ b).2.1 h1).2 (tripleBeta ξ₂) hβ₂ (Ne.symm hβeq)
        have := ((hpair_eq ξ₂ b).2.2 h2).1; omega
    · exfalso; have := (hpair_eq ξ₂ b).1 h2 (tripleBeta ξ₁) hβ₁
      have := ((hpair_eq ξ₁ b).2.2 h1).1; omega
    · exfalso
      by_cases hβeq : tripleBeta ξ₁ = tripleBeta ξ₂
      · have ha := ((hpair_eq ξ₁ b).2.2 h1).1
        have hb := ((hpair_eq ξ₂ b).2.1 h2).1
        rw [hβeq] at ha; omega
      · have := ((hpair_eq ξ₁ b).2.2 h1).2 (tripleBeta ξ₂) hβ₂ (Ne.symm hβeq)
        have := ((hpair_eq ξ₂ b).2.1 h2).1; omega
    · have hβeq : tripleBeta ξ₁ = tripleBeta ξ₂ := by
        by_contra hne
        have := ((hpair_eq ξ₁ b).2.2 h1).2 (tripleBeta ξ₂) hβ₂ (Ne.symm hne)
        have := ((hpair_eq ξ₂ b).2.2 h2).1; omega
      exact Subtype.ext (sub_left_inj.mp (h1.symm.trans (h2.trans (by rw [hβeq]))))
  -- Single unified block index type
  let BlockIdx := Unit ⊕ ↥tripleCenters ⊕ ↥singletons ⊕ {ε : ↥C → ZMod 2 // ε ≠ 0}
  let blockOf : F.P → BlockIdx := fun b =>
    if hpar : par b ≠ 0 then
      Sum.inr (Sum.inr (Sum.inr ⟨par b, hpar⟩))
    else if hcore : b = 0 ∨ b ∈ C ∨ -b ∈ C then
      Sum.inl ()
    else if htri : ∃ ξ : ↥tripleCenters,
        b = ξ.val ∨ b = ξ.val + tripleBeta ξ ∨ b = ξ.val - tripleBeta ξ then
      Sum.inr (Sum.inl htri.choose)
    else if hsing : b ∈ singletons then
      Sum.inr (Sum.inr (Sum.inl ⟨b, hsing⟩))
    else
      Sum.inl ()
  -- Characterize `blockOf` on `insert 0 d.signedRoots`
  have hblock_odd : ∀ b : F.P, ∀ (ε : {ε : ↥C → ZMod 2 // ε ≠ 0}),
      blockOf b = Sum.inr (Sum.inr (Sum.inr ε)) ↔ par b = ε.val := by
    intro b ε
    by_cases hp : par b ≠ 0
    · simp only [blockOf, dite_eq_left hp]
      constructor
      · intro heq; cases heq; rfl
      · intro heq; exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inr x))) (Subtype.ext heq)
    · push Not at hp
      have hnp : ¬(par b ≠ 0) := not_not.mpr hp
      simp only [blockOf, dite_eq_right hnp]
      constructor
      · intro heq
        split_ifs at heq <;> cases heq
      · intro heq; exact (ε.property (heq.symm.trans hp)).elim
  have hblock_triple : ∀ (b : F.P) (ξ : ↥tripleCenters),
      (b = ξ.val ∨ b = ξ.val + tripleBeta ξ ∨ b = ξ.val - tripleBeta ξ) →
      blockOf b = Sum.inr (Sum.inl ξ) := by
    intro b ξ hb
    have hpar0 : par b = 0 := by
      rw [hpar_even_iff]
      intro γ hγ
      have hξfix := (Finset.mem_filter.mp ξ.property).1
      have hβ := htripleBeta_mem ξ
      rcases hb with rfl | rfl | rfl
      · rw [cascade_pair_fixed hc hξfix hγ]; exact ⟨0, rfl⟩
      · rw [add_pair, cascade_pair_fixed hc hξfix hγ, zero_add]
        by_cases hγβ : γ = tripleBeta ξ
        · subst hγβ; rw [(d.reflection _ (hc.sub hβ)).1]; exact ⟨1, rfl⟩
        · rw [hc.orth _ hβ γ hγ (Ne.symm hγβ)]; exact ⟨0, rfl⟩
      · rw [sub_pair, cascade_pair_fixed hc hξfix hγ, zero_sub]
        by_cases hγβ : γ = tripleBeta ξ
        · subst hγβ; rw [(d.reflection _ (hc.sub hβ)).1]; exact ⟨-1, rfl⟩
        · rw [hc.orth _ hβ γ hγ (Ne.symm hγβ), neg_zero]; exact ⟨0, rfl⟩
    have hncore : ¬(b = 0 ∨ b ∈ C ∨ -b ∈ C) := by
      have hc' := htriple_in_core_false ξ b hb
      tauto
    have htri : ∃ ξ' : ↥tripleCenters,
        b = ξ'.val ∨ b = ξ'.val + tripleBeta ξ' ∨ b = ξ'.val - tripleBeta ξ' := ⟨ξ, hb⟩
    simp only [blockOf, dite_eq_right (not_not.mpr hpar0), dite_eq_right hncore, dite_eq_left htri]
    exact congrArg (fun x => Sum.inr (Sum.inl x)) (htriple_unique htri.choose ξ b htri.choose_spec hb)
  have hblock_triple_iff : ∀ (b : F.P) (ξ : ↥tripleCenters),
      blockOf b = Sum.inr (Sum.inl ξ) ↔
        (b = ξ.val ∨ b = ξ.val + tripleBeta ξ ∨ b = ξ.val - tripleBeta ξ) := by
    intro b ξ
    refine ⟨fun h => ?_, hblock_triple b ξ⟩
    dsimp only [blockOf] at h
    split_ifs at h with hp hcore htri hsing <;> cases h
    exact htri.choose_spec
  have hblock_single_iff : ∀ (b : F.P) (ξ : ↥singletons),
      blockOf b = Sum.inr (Sum.inr (Sum.inl ξ)) ↔ b = ξ.val := by
    intro b ξ
    constructor
    · intro h
      dsimp only [blockOf] at h
      split_ifs at h with hp hcore htri hsing <;> cases h
      rfl
    · rintro rfl
      have hξfix := (Finset.mem_filter.mp ξ.property).1
      have hξs : ξ.val ∈ d.signedRoots := (Finset.mem_filter.mp hξfix).1
      have hpar0 : par ξ.val = 0 :=
        (hpar_even_iff _).mpr fun γ hγ => by rw [cascade_pair_fixed hc hξfix hγ]; exact ⟨0, rfl⟩
      have hncore : ¬(ξ.val = 0 ∨ ξ.val ∈ C ∨ -ξ.val ∈ C) := by
        rintro (h0 | hC | hC)
        · exact d.signedRoot_ne ⟨_, hξs⟩ h0
        · have := cascade_pair_fixed hc hξfix hC; rw [(d.reflection _ (hc.sub hC)).1] at this; omega
        · have := cascade_pair_fixed hc hξfix hC
          have h2 := (d.reflection (-ξ.val) (hc.sub hC)).1
          rw [neg_pair] at h2; omega
      have hntri : ¬∃ ξ' : ↥tripleCenters,
          ξ.val = ξ'.val ∨ ξ.val = ξ'.val + tripleBeta ξ' ∨ ξ.val = ξ'.val - tripleBeta ξ' := by
        rintro ⟨ξ', h'⟩
        have hξ'fix := (Finset.mem_filter.mp ξ'.property).1
        have hβ' := htripleBeta_mem ξ'
        rcases h' with heq | heq | heq
        · exact (Finset.mem_filter.mp ξ.property).2 (tripleBeta ξ') hβ' (heq ▸ htripleBeta_top ξ')
        · have hp := cascade_pair_fixed hc hξfix hβ'
          rw [heq, add_pair, cascade_pair_fixed hc hξ'fix hβ', (d.reflection _ (hc.sub hβ')).1] at hp
          omega
        · have hp := cascade_pair_fixed hc hξfix hβ'
          rw [heq, sub_pair, cascade_pair_fixed hc hξ'fix hβ', (d.reflection _ (hc.sub hβ')).1] at hp
          omega
      simp only [blockOf, dite_eq_right (not_not.mpr hpar0), dite_eq_right hncore,
        dite_eq_right hntri, dite_eq_left ξ.property]
  have hblock_core_iff : ∀ b ∈ insert 0 d.signedRoots,
      blockOf b = Sum.inl () ↔ (b = 0 ∨ b ∈ C ∨ -b ∈ C) := by
    intro b hb
    constructor
    · intro h
      by_cases hcore : b = 0 ∨ b ∈ C ∨ -b ∈ C
      · exact hcore
      exfalso
      have hb0 : b ≠ 0 := fun e => hcore (Or.inl e)
      have hbs : b ∈ d.signedRoots := (Finset.mem_insert.mp hb).resolve_left hb0
      by_cases hp : par b ≠ 0
      · simp [blockOf, hp] at h
      push Not at hp
      have hev := (hpar_even_iff b).mp hp
      rcases cascade_even_root_trichotomy hs hd hc hbs hev with hC | hfix | ⟨β, hβ, hcase⟩
      · exact hcore (Or.inr hC)
      · by_cases ht : ∃ β ∈ C, b + β ∈ d.signedRoots
        · have hmem : b ∈ tripleCenters := Finset.mem_filter.mpr ⟨hfix, ht⟩
          have hb' := hblock_triple b ⟨b, hmem⟩ (Or.inl rfl)
          have hcontr := h.symm.trans hb'; cases hcontr
        · push Not at ht
          have hmem : b ∈ singletons := Finset.mem_filter.mpr ⟨hfix, ht⟩
          have hb' := (hblock_single_iff b ⟨b, hmem⟩).mpr rfl
          have hcontr := h.symm.trans hb'; cases hcontr
      · rcases hcase with ⟨hξfix, hsum⟩ | ⟨hξfix, hsub, htop⟩
        · have hmem : b - β ∈ tripleCenters :=
            Finset.mem_filter.mpr ⟨hξfix, β, hβ, hsum.symm ▸ hbs⟩
          have hβeq := htripleBeta_eq ⟨b - β, hmem⟩ β hβ (hsum.symm ▸ hbs)
          have hb' := hblock_triple b ⟨b - β, hmem⟩ (Or.inr (Or.inl (by rw [← hβeq]; exact hsum.symm)))
          have hcontr := h.symm.trans hb'; cases hcontr
        · have hmem : b + β ∈ tripleCenters :=
            Finset.mem_filter.mpr ⟨hξfix, β, hβ, htop⟩
          have hβeq := htripleBeta_eq ⟨b + β, hmem⟩ β hβ htop
          have hb' := hblock_triple b ⟨b + β, hmem⟩ (Or.inr (Or.inr (by rw [← hβeq]; exact hsub.symm)))
          have hcontr := h.symm.trans hb'; cases hcontr
    · intro hcore
      have hpar0 : par b = 0 := by
        rw [hpar_even_iff]
        intro γ hγ
        rcases hcore with rfl | hC | hC
        · rw [zero_pair]; exact ⟨0, rfl⟩
        · by_cases h : b = γ
          · subst h; rw [(d.reflection b (hc.sub hC)).1]; exact ⟨1, rfl⟩
          · rw [hc.orth b hC γ hγ h]; exact ⟨0, rfl⟩
        · by_cases h : -b = γ
          · rw [← h]
            have h2 := (d.reflection (-b) (hc.sub hC)).1
            rw [neg_pair] at h2
            exact ⟨-1, by omega⟩
          · have h0 := hc.orth (-b) hC γ hγ h
            rw [neg_pair] at h0
            have : Lattice.pair b (d.coroot γ) = 0 := by omega
            rw [this]; exact ⟨0, rfl⟩
      simp only [blockOf, dite_eq_right (not_not.mpr hpar0), dite_eq_left hcore]
  -- Step invariance of `blockOf` for every `β ∈ C`
  have hblock_step : ∀ β ∈ C, ∀ b ∈ insert 0 d.signedRoots, b + β ∈ insert 0 d.signedRoots →
      blockOf b = blockOf (b + β) := by
    intro β hβ b hb hbb
    by_cases hp : par b ≠ 0
    · have hp' : par (b + β) ≠ 0 := by rwa [hpar_add_C b β hβ]
      simp only [blockOf, dite_eq_left hp, dite_eq_left hp']
      exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inr x))) (Subtype.ext (hpar_add_C b β hβ).symm)
    push Not at hp
    have hp' : par (b + β) = 0 := (hpar_add_C b β hβ).trans hp
    have hcore_step : (b = 0 ∨ b ∈ C ∨ -b ∈ C) ↔ (b + β = 0 ∨ b + β ∈ C ∨ -(b + β) ∈ C) := by
      constructor
      · rintro (rfl | hC | hC)
        · rw [zero_add]; exact Or.inr (Or.inl hβ)
        · exfalso
          by_cases h : b = β
          · subst h
            have h2 := noDouble_signed hs hd ((d.mem_signedRoots _).mpr (.inl (hc.sub hβ)))
            have hne0 : b + b ≠ 0 := by
              intro h0
              have := congrArg (fun x => Lattice.pair x (d.coroot b)) h0
              rw [add_pair, zero_pair, (d.reflection b (hc.sub hβ)).1] at this; omega
            exact h2 (by rw [two_zsmul]; exact (Finset.mem_insert.mp hbb).resolve_left hne0)
          · have hnm := hc.no_mix hs hd hC hβ h (by decide : (1 : ℤ) ≠ 0) (by decide : (1 : ℤ) ≠ 0)
            rw [one_smul, one_smul] at hnm
            exact hnm.2 ((Finset.mem_insert.mp hbb).resolve_left hnm.1)
        · by_cases h : -b = β
          · left; have : b = -β := neg_eq_iff_eq_neg.mp h; rw [this, neg_add_cancel]
          · exfalso
            have hnm := hc.no_mix hs hd hC hβ h (by decide : (-1 : ℤ) ≠ 0) (by decide : (1 : ℤ) ≠ 0)
            have heq : (-1 : ℤ) • (-b) + (1 : ℤ) • β = b + β := by module
            rw [heq] at hnm
            exact hnm.2 ((Finset.mem_insert.mp hbb).resolve_left hnm.1)
      · rintro (h0 | hC | hC)
        · right; right
          have : -b = β := by
            have := eq_neg_of_add_eq_zero_left h0; rw [this, neg_neg]
          rwa [this]
        · by_cases h : b + β = β
          · left; exact add_eq_right.mp h
          · exfalso
            have hnm := hc.no_mix hs hd hC hβ h (by decide : (1 : ℤ) ≠ 0) (by decide : (-1 : ℤ) ≠ 0)
            have heq : (1 : ℤ) • (b + β) + (-1 : ℤ) • β = b := by module
            rw [heq] at hnm
            exact hnm.2 ((Finset.mem_insert.mp hb).resolve_left hnm.1)
        · exfalso
          by_cases h : -(b + β) = β
          · have h2 : b = -(2 : ℤ) • β := by
              have h1 : b + β = -β := neg_eq_iff_eq_neg.mp h
              have hsub := congrArg (· - β) h1
              rw [add_sub_cancel_right] at hsub
              rw [hsub]; module
            have hne0 : b ≠ 0 := by
              rw [h2]; intro h0
              have := congrArg (fun x => Lattice.pair x (d.coroot β)) h0
              rw [neg_smul, neg_pair, smul_pair, zero_pair, (d.reflection β (hc.sub hβ)).1] at this
              omega
            have hbs := (Finset.mem_insert.mp hb).resolve_left hne0
            have h2β : (2 : ℤ) • β ∈ d.signedRoots := by
              have := signed_neg hbs; rw [h2, neg_smul, neg_neg] at this; exact this
            exact noDouble_signed hs hd ((d.mem_signedRoots _).mpr (.inl (hc.sub hβ))) h2β
          · have hnm := hc.no_mix hs hd hC hβ h (by decide : (-1 : ℤ) ≠ 0) (by decide : (-1 : ℤ) ≠ 0)
            have heq : (-1 : ℤ) • (-(b + β)) + (-1 : ℤ) • β = b := by module
            rw [heq] at hnm
            exact hnm.2 ((Finset.mem_insert.mp hb).resolve_left hnm.1)
    by_cases hcore : b = 0 ∨ b ∈ C ∨ -b ∈ C
    · rw [(hblock_core_iff b hb).mpr hcore, (hblock_core_iff (b + β) hbb).mpr (hcore_step.mp hcore)]
    · have hcore' : ¬(b + β = 0 ∨ b + β ∈ C ∨ -(b + β) ∈ C) := mt hcore_step.mpr hcore
      have hbs : b ∈ d.signedRoots := (Finset.mem_insert.mp hb).resolve_left (fun e => hcore (Or.inl e))
      have hbbs : b + β ∈ d.signedRoots :=
        (Finset.mem_insert.mp hbb).resolve_left (fun e => hcore' (Or.inl e))
      have hβr := hc.sub hβ
      have hβs : β ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl hβr)
      have hbnd1 := abs_pair_le_three hs hd hbs hβs
      have hbnd2 := abs_pair_le_three hs hd hbbs hβs
      rw [signedCoroot_of_mem_roots d hβr] at hbnd1 hbnd2
      rw [add_pair, (d.reflection β hβr).1] at hbnd2
      obtain ⟨k, hk⟩ := (hpar_even_iff b).mp hp β hβ
      have hcases : Lattice.pair b (d.coroot β) = 0 ∨ Lattice.pair b (d.coroot β) = -2 := by omega
      rcases hcases with h0 | hm2
      · -- b has pair 0 with β, b + β has pair 2 with β ⇒ b ∈ tripleCenters with partner β!
        have hb_fix : b ∈ fixedRoots d w := by
          rcases cascade_even_root_trichotomy hs hd hc hbs ((hpar_even_iff b).mp hp) with hC | hfix | ⟨γ, hγ, hcase⟩
          · exact (hcore (Or.inr hC)).elim
          · exact hfix
          · exfalso
            have hγne : γ ≠ β := by
              intro hγeq
              rw [hγeq] at hcase
              rcases hcase with ⟨hξf, _⟩ | ⟨hξf, _, _⟩
              · have := cascade_pair_fixed hc hξf hβ
                rw [sub_pair, h0, (d.reflection β hβr).1] at this; omega
              · have := cascade_pair_fixed hc hξf hβ
                rw [add_pair, h0, (d.reflection β hβr).1] at this; omega
            have hpγ : Lattice.pair (b + β) (d.coroot γ) = 2 ∨ Lattice.pair (b + β) (d.coroot γ) = -2 := by
              rw [add_pair, hc.orth β hβ γ hγ (Ne.symm hγne), add_zero]
              rcases hcase with ⟨hξf, _⟩ | ⟨hξf, _, _⟩
              · left; have := cascade_pair_fixed hc hξf hγ
                rw [sub_pair, (d.reflection γ (hc.sub hγ)).1] at this; omega
              · right; have := cascade_pair_fixed hc hξf hγ
                rw [add_pair, (d.reflection γ (hc.sub hγ)).1] at this; omega
            have hne1 : b + β ≠ β := fun e => hcore' (Or.inr (Or.inl (by rw [e]; exact hβ)))
            have hneg1 : b + β ≠ -β := fun e => hcore' (Or.inr (Or.inr (by rw [e, neg_neg]; exact hβ)))
            have hne2 : b + β ≠ γ := fun e => hcore' (Or.inr (Or.inl (by rw [e]; exact hγ)))
            have hneg2 : b + β ≠ -γ := fun e => hcore' (Or.inr (Or.inr (by rw [e, neg_neg]; exact hγ)))
            exact cascade_at_most_one_two hs hd hc hbbs hβ hγ hγne.symm hne1 hneg1 hne2 hneg2
              (Or.inl (by rw [add_pair, h0, (d.reflection β hβr).1, zero_add])) hpγ
        have hmem : b ∈ tripleCenters := Finset.mem_filter.mpr ⟨hb_fix, β, hβ, hbbs⟩
        have hβeq := htripleBeta_eq ⟨b, hmem⟩ β hβ hbbs
        rw [hblock_triple b ⟨b, hmem⟩ (Or.inl rfl),
            hblock_triple (b + β) ⟨b, hmem⟩ (Or.inr (Or.inl (by rw [← hβeq])))]
      · -- b has pair -2 with β, b + β has pair 0 with β ⇒ b + β ∈ tripleCenters with partner β!
        have hbb_fix : b + β ∈ fixedRoots d w := by
          rcases cascade_even_root_trichotomy hs hd hc hbbs ((hpar_even_iff _).mp hp') with hC | hfix | ⟨γ, hγ, hcase⟩
          · exact (hcore' (Or.inr hC)).elim
          · exact hfix
          · exfalso
            have hγne : γ ≠ β := by
              intro hγeq
              rw [hγeq] at hcase
              rcases hcase with ⟨hξf, _⟩ | ⟨hξf, _, _⟩
              · have := cascade_pair_fixed hc hξf hβ
                rw [sub_pair, add_pair, hm2, (d.reflection β hβr).1] at this; omega
              · have := cascade_pair_fixed hc hξf hβ
                rw [add_pair, add_pair, hm2, (d.reflection β hβr).1] at this; omega
            have hpγ : Lattice.pair b (d.coroot γ) = 2 ∨ Lattice.pair b (d.coroot γ) = -2 := by
              have h1 : Lattice.pair (b + β) (d.coroot γ) = Lattice.pair b (d.coroot γ) := by
                rw [add_pair, hc.orth β hβ γ hγ (Ne.symm hγne), add_zero]
              rw [← h1]
              rcases hcase with ⟨hξf, _⟩ | ⟨hξf, _, _⟩
              · left; have := cascade_pair_fixed hc hξf hγ
                rw [sub_pair, (d.reflection γ (hc.sub hγ)).1] at this; omega
              · right; have := cascade_pair_fixed hc hξf hγ
                rw [add_pair, (d.reflection γ (hc.sub hγ)).1] at this; omega
            have hne1 : b ≠ β := fun e => hcore (Or.inr (Or.inl (e ▸ hβ)))
            have hneg1 : b ≠ -β := fun e => hcore (Or.inr (Or.inr (by rw [e, neg_neg]; exact hβ)))
            have hne2 : b ≠ γ := fun e => hcore (Or.inr (Or.inl (e ▸ hγ)))
            have hneg2 : b ≠ -γ := fun e => hcore (Or.inr (Or.inr (by rw [e, neg_neg]; exact hγ)))
            exact cascade_at_most_one_two hs hd hc hbs hβ hγ hγne.symm hne1 hneg1 hne2 hneg2
              (Or.inr hm2) hpγ
        have htop : (b + β) + β ∈ d.signedRoots := by
          have hr := hs.reflect hβr hbs
          rw [d.reflection_apply, hm2] at hr
          have heq : b - (-2 : ℤ) • β = (b + β) + β := by module
          exact heq ▸ hr
        have hmem : b + β ∈ tripleCenters := Finset.mem_filter.mpr ⟨hbb_fix, β, hβ, htop⟩
        have hβeq := htripleBeta_eq ⟨b + β, hmem⟩ β hβ htop
        rw [hblock_triple b ⟨b + β, hmem⟩ (Or.inr (Or.inr (by rw [← hβeq, add_sub_cancel_right]))),
            hblock_triple (b + β) ⟨b + β, hmem⟩ (Or.inl rfl)]
  -- D preserves every `fiberBlock d blockOf i`
  have hD_inv : ∀ i : BlockIdx, ∀ v ∈ fiberBlock d blockOf i, D v ∈ fiberBlock d blockOf i := by
    intro i v hv
    change G.model.ad (∑ β ∈ C, p.vectors β) v ∈ _
    rw [G.model.ad_symm, map_sum]
    refine Submodule.sum_mem _ fun β hβ => ?_
    rw [G.model.ad_symm]
    exact fiberBlock_ad_mem r p blockOf (hc.sub hβ) (hblock_step β hβ) hv
  -- Apply direct-sum rank formula
  have hrank_sum := finrank_range_of_iSup_invariant D (fiberBlock d blockOf) hD_inv
    (fiberBlock_iSupIndep d blockOf) (fiberBlock_iSup_eq_top d blockOf)
  -- (A) Core block `Sum.inl ()` has rank `C.card + a_w w`
  have hrank_core : Module.finrank K (D.domRestrict (fiberBlock d blockOf (Sum.inl ()))).range =
      C.card + a_w w := by
    let U := (↥C → K) × (Fin F.rank → K) × (↥C → K)
    let plusM : (↥C → K) →ₗ[K] G.lie :=
      Fintype.linearCombination K fun β : ↥C => (p.root β.val (hc.sub β.property)).plus.vector
    let minusM : (↥C → K) →ₗ[K] G.lie :=
      Fintype.linearCombination K fun β : ↥C => (p.root β.val (hc.sub β.property)).minus.vector
    let M : U →ₗ[K] G.lie := {
      toFun := fun z => plusM z.1 + toralAxes F z.2.1 + minusM z.2.2
      map_add' := fun z1 z2 => by
        change plusM (z1.1 + z2.1) + toralAxes F (z1.2.1 + z2.2.1) + minusM (z1.2.2 + z2.2.2) = _
        rw [map_add, map_add, map_add]; abel
      map_smul' := fun c z => by
        change plusM (c • z.1) + toralAxes F (c • z.2.1) + minusM (c • z.2.2) =
          c • (plusM z.1 + toralAxes F z.2.1 + minusM z.2.2)
        rw [map_smul, map_smul, map_smul, smul_add, smul_add]
    }
    have hM_inj : Function.Injective M := by
      intro z1 z2 heq
      have hne0 : ∀ β : ↥C, β.val ≠ 0 := fun β => ((d.positive _).mp (hc.sub β.property)).1
      have hproj0 : ∀ z : U, d.weightProj 0 (M z) = toralAxes F z.2.1 := by
        intro z
        change d.weightProj 0 (plusM z.1 + toralAxes F z.2.1 + minusM z.2.2) = _
        rw [map_add, map_add, d.weightProj_same (F.T.tangent_weight_zero (toralAxes_mem F z.2.1)),
          Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum, map_sum,
          Finset.sum_eq_zero (fun β _ => by
            rw [map_smul, d.weightProj_other (Ne.symm (hne0 β)) (p.root _ _).plus.vector_weight, smul_zero]),
          Finset.sum_eq_zero (fun β _ => by
            rw [map_smul, d.weightProj_other (Ne.symm (neg_ne_zero.mpr (hne0 β)))
              (p.root _ _).minus.vector_weight, smul_zero]),
          zero_add, add_zero]
      have hproj_plus : ∀ (z : U) (β : ↥C),
          d.weightProj β.val (M z) = z.1 β • (p.root β.val (hc.sub β.property)).plus.vector := by
        intro z β
        change d.weightProj β.val (plusM z.1 + toralAxes F z.2.1 + minusM z.2.2) = _
        rw [map_add, map_add,
          d.weightProj_other (hne0 β) (F.T.tangent_weight_zero (toralAxes_mem F z.2.1)),
          Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum, map_sum,
          Finset.sum_eq_single β,
          Finset.sum_eq_zero (fun γ _ => by
            have hne : β.val ≠ -γ.val := fun e => hs.asymmetric (hc.sub γ.property) (e ▸ hc.sub β.property)
            rw [map_smul, d.weightProj_other hne (p.root _ _).minus.vector_weight, smul_zero]),
          map_smul, d.weightProj_same (p.root _ _).plus.vector_weight, add_zero, add_zero]
        · intro γ _ hne; rw [map_smul, d.weightProj_other (Subtype.val_injective.ne hne.symm)
            (p.root _ _).plus.vector_weight, smul_zero]
        · exact fun h => (h (Finset.mem_univ _)).elim
      have hproj_minus : ∀ (z : U) (β : ↥C),
          d.weightProj (-β.val) (M z) = z.2.2 β • (p.root β.val (hc.sub β.property)).minus.vector := by
        intro z β
        change d.weightProj (-β.val) (plusM z.1 + toralAxes F z.2.1 + minusM z.2.2) = _
        rw [map_add, map_add,
          d.weightProj_other (neg_ne_zero.mpr (hne0 β)) (F.T.tangent_weight_zero (toralAxes_mem F z.2.1)),
          Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum, map_sum,
          Finset.sum_eq_zero (fun γ _ => by
            have hne : -β.val ≠ γ.val := fun e => hs.asymmetric (hc.sub β.property) (e.symm ▸ hc.sub γ.property)
            rw [map_smul, d.weightProj_other hne (p.root _ _).plus.vector_weight, smul_zero]),
          Finset.sum_eq_single β,
          map_smul, d.weightProj_same (p.root _ _).minus.vector_weight, zero_add, zero_add]
        · intro γ _ hne
          have hne' : -β.val ≠ -γ.val := fun e => hne (Subtype.ext (neg_injective e.symm))
          rw [map_smul, d.weightProj_other hne' (p.root _ _).minus.vector_weight, smul_zero]
        · exact fun h => (h (Finset.mem_univ _)).elim
      apply Prod.ext
      · funext β
        apply smul_left_injective K (h.plus_nonzero (hc.sub β.property))
        change z1.1 β • (p.root β.val (hc.sub β.property)).plus.vector =
          z2.1 β • (p.root β.val (hc.sub β.property)).plus.vector
        rw [← hproj_plus z1 β, ← hproj_plus z2 β, heq]
      apply Prod.ext
      · apply toralAxes_injective F
        rw [← hproj0 z1, ← hproj0 z2, heq]
      · funext β
        apply smul_left_injective K (h.minus_nonzero (hc.sub β.property))
        change z1.2.2 β • (p.root β.val (hc.sub β.property)).minus.vector =
          z2.2.2 β • (p.root β.val (hc.sub β.property)).minus.vector
        rw [← hproj_minus z1 β, ← hproj_minus z2 β, heq]
    have hM_range : M.range = fiberBlock d blockOf (Sum.inl ()) := by
      apply le_antisymm
      · rintro _ ⟨z, rfl⟩
        change plusM z.1 + toralAxes F z.2.1 + minusM z.2.2 ∈ fiberBlock d blockOf (Sum.inl ())
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · rw [Fintype.linearCombination_apply]
          refine Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ ?_
          have hbf : blockOf β.val = Sum.inl () :=
            (hblock_core_iff β.val (Finset.mem_insert_of_mem ((d.mem_signedRoots _).mpr (.inl (hc.sub β.property))))).mpr
              (Or.inr (Or.inl β.property))
          exact hbf ▸ fiberBlock_mem_of_weight d blockOf (p.root β.val (hc.sub β.property)).plus.vector_weight
        · have hbf : blockOf 0 = Sum.inl () :=
            (hblock_core_iff 0 (Finset.mem_insert_self 0 _)).mpr (Or.inl rfl)
          exact hbf ▸ fiberBlock_mem_of_weight d blockOf (F.T.tangent_weight_zero (toralAxes_mem F z.2.1))
        · rw [Fintype.linearCombination_apply]
          refine Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ ?_
          have hbf : blockOf (-β.val) = Sum.inl () :=
            (hblock_core_iff (-β.val) (Finset.mem_insert_of_mem ((d.mem_signedRoots _).mpr (.inr (by rw [neg_neg]; exact hc.sub β.property))))).mpr
              (Or.inr (Or.inr (by rw [neg_neg]; exact β.property)))
          exact hbf ▸ fiberBlock_mem_of_weight d blockOf (p.root β.val (hc.sub β.property)).minus.vector_weight
      · intro v hv
        apply d.weightProj_induction
        intro b
        by_cases hzero : d.weightProj b v = 0
        · rw [hzero]; exact Submodule.zero_mem _
        have hbin : b ∈ insert 0 d.signedRoots := by
          by_contra hnot; exact hzero (weightProj_eq_zero_outside r hnot v)
        have hbf : blockOf b = Sum.inl () := by
          by_contra hne; exact hzero (hv b hne)
        rcases (hblock_core_iff b hbin).mp hbf with rfl | hC | hC
        · obtain ⟨x, hx⟩ := (toralAxes_range F).ge (r.central _ (d.weightProj_weight 0 v))
          refine ⟨(0, x, 0), ?_⟩
          change plusM 0 + toralAxes F x + minusM 0 = d.weightProj 0 v
          rw [map_zero, map_zero, zero_add, add_zero, hx]
        · obtain ⟨c, hc'⟩ := h.plus b (hc.sub hC) _ (d.weightProj_weight b v)
          refine ⟨(Pi.single ⟨b, hC⟩ c, 0, 0), ?_⟩
          change plusM (Pi.single ⟨b, hC⟩ c) + toralAxes F 0 + minusM 0 = d.weightProj b v
          rw [map_zero, map_zero, add_zero, add_zero, Fintype.linearCombination_apply,
            Finset.sum_eq_single ⟨b, hC⟩, Pi.single_eq_same, ← hc']
          · intro γ _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
          · exact fun h => (h (Finset.mem_univ _)).elim
        · obtain ⟨c, hc'⟩ := h.minus (-b) (hc.sub hC) _ (by rw [neg_neg]; exact d.weightProj_weight b v)
          refine ⟨(0, 0, Pi.single ⟨-b, hC⟩ c), ?_⟩
          change plusM 0 + toralAxes F 0 + minusM (Pi.single ⟨-b, hC⟩ c) = d.weightProj b v
          rw [map_zero, map_zero, zero_add, zero_add, Fintype.linearCombination_apply,
            Finset.sum_eq_single ⟨-b, hC⟩, Pi.single_eq_same, ← hc']
          · intro γ _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
          · exact fun h => (h (Finset.mem_univ _)).elim
    -- Integral matrices B_Z (coroot columns) and A_Z (root rows)
    let B_Z : Matrix (Fin F.rank) ↥C ℤ := Matrix.of fun i β => d.coroot β.val i
    let A_Z : Matrix ↥C (Fin F.rank) ℤ := Matrix.of fun β j => β.val j
    let B_K : (↥C → K) →ₗ[K] (Fin F.rank → K) := (B_Z.map (Int.castRingHom K)).mulVecLin
    let A_K : (Fin F.rank → K) →ₗ[K] (↥C → K) := (A_Z.map (Int.castRingHom K)).mulVecLin
    have hD_M : ∀ z : U, D (M z) = M (0, B_K z.1, A_K z.2.1) := by
      intro z
      change G.model.ad (cascadeSumVec p C) (plusM z.1 + toralAxes F z.2.1 + minusM z.2.2) =
        plusM 0 + toralAxes F (B_K z.1) + minusM (A_K z.2.1)
      rw [map_add, map_add, map_zero, zero_add]
      have hplus : G.model.ad (cascadeSumVec p C) (plusM z.1) = toralAxes F (B_K z.1) := by
        rw [Fintype.linearCombination_apply, map_sum]
        have hB : B_K z.1 = ∑ β : ↥C, z.1 β • fun i => (d.coroot β.val i : K) := by
          funext i
          rw [Finset.sum_apply]
          change ∑ β : ↥C, (d.coroot β.val i : K) * z.1 β = ∑ β : ↥C, z.1 β * (d.coroot β.val i : K)
          exact Finset.sum_congr rfl fun β _ => mul_comm _ _
        rw [hB, map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_smul, map_smul]
        congr 1
        rw [cascadeSumVec, G.model.ad_symm, map_sum, Finset.sum_eq_single β.val]
        · rw [G.model.ad_symm, p.vectors_eq (hc.sub β.property),
            (p.root β.val (hc.sub β.property)).coroot_bracket (hc.sub β.property)]
          exact (toralAxes_integral F (p.root _ _).coroot_mem (p.root _ _).coroot_pair).symm
        · intro γ hγ hne
          have hwt : F.T.Weight ((1 : ℤ) • β.val + (-1 : ℤ) • γ)
              (G.model.ad (p.root β.val (hc.sub β.property)).plus.vector (p.vectors γ)) := by
            have := (p.root β.val (hc.sub β.property)).plus.vector_weight.ad (p.vectors_weight (hc.sub hγ))
            simpa [one_smul, neg_one_smul] using this
          have hnm := hc.no_mix hs hd β.property hγ (Ne.symm hne) (by decide : (1 : ℤ) ≠ 0) (by decide : (-1 : ℤ) ≠ 0)
          by_contra hne0
          exact hnm.2 ((d.mem_signedRoots _).mpr (h.support _ hnm.1 _ hne0 hwt))
        · exact fun h => (h β.property).elim
      have htor : G.model.ad (cascadeSumVec p C) (toralAxes F z.2.1) = minusM (A_K z.2.1) := by
        rw [cascadeSumVec, G.model.ad_symm, map_sum, Fintype.linearCombination_apply,
          ← Finset.sum_attach C]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [F.T.tangent_ad (toralAxes_mem F z.2.1) (p.vectors_weight (hc.sub β.property)),
          F.T.dChar_neg (toralAxes_mem F z.2.1), toralAxes_char,
          neg_eq_of_add_eq_zero_left (twice K _), p.vectors_eq (hc.sub β.property)]
        rfl
      have hminus : G.model.ad (cascadeSumVec p C) (minusM z.2.2) = 0 := by
        rw [Fintype.linearCombination_apply, map_sum]
        refine Finset.sum_eq_zero fun β _ => ?_
        rw [map_smul, cascadeSumVec, G.model.ad_symm, map_sum, Finset.sum_eq_zero, smul_zero]
        intro γ hγ
        by_cases hγβ : γ = β.val
        · subst hγβ
          rw [p.vectors_eq (hc.sub hγ)]
          apply Subtype.ext; rw [G.model_ad, twice K]; rfl
        · have hwt : F.T.Weight ((-1 : ℤ) • β.val + (-1 : ℤ) • γ)
              (G.model.ad (p.root β.val (hc.sub β.property)).minus.vector (p.vectors γ)) := by
            have := (p.root β.val (hc.sub β.property)).minus.vector_weight.ad (p.vectors_weight (hc.sub hγ))
            simpa [neg_one_smul] using this
          have hnm := hc.no_mix hs hd β.property hγ (Ne.symm hγβ) (by decide : (-1 : ℤ) ≠ 0) (by decide : (-1 : ℤ) ≠ 0)
          by_contra hne0
          exact hnm.2 ((d.mem_signedRoots _).mpr (h.support _ hnm.1 _ hne0 hwt))
      rw [hplus, htor, hminus, add_zero]
    -- Compute finrank of (D.domRestrict M.range).range = finrank B_K.range + finrank A_K.range
    have hDM_rank : Module.finrank K (D.domRestrict (fiberBlock d blockOf (Sum.inl ()))).range =
        Module.finrank K B_K.range + Module.finrank K A_K.range := by
      have hrange_eq : (D.domRestrict (fiberBlock d blockOf (Sum.inl ()))).range = (D.comp M).range := by
        rw [← hM_range]
        ext y
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, LinearMap.comp_apply]
        constructor
        · rintro ⟨⟨_, z, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
        · rintro ⟨z, rfl⟩; exact ⟨⟨M z, ⟨z, rfl⟩⟩, rfl⟩
      rw [hrange_eq]
      let q : U →ₗ[K] (↥C → K) × (Fin F.rank → K) :=
        (LinearMap.fst K (↥C → K) ((Fin F.rank → K) × (↥C → K))).prod
          ((LinearMap.fst K (Fin F.rank → K) (↥C → K)).comp
            (LinearMap.snd K (↥C → K) ((Fin F.rank → K) × (↥C → K))))
      have hq_surj : Function.Surjective q := fun y => ⟨(y.1, y.2, 0), rfl⟩
      have hker : (D.comp M).ker = ((B_K.prodMap A_K).comp q).ker := by
        ext z
        rw [LinearMap.mem_ker, LinearMap.comp_apply, hD_M, LinearMap.mem_ker, ← map_zero M,
          hM_inj.eq_iff]
        change (0, B_K z.1, A_K z.2.1) = ((0 : ↥C → K), (0 : Fin F.rank → K), (0 : ↥C → K)) ↔
          (B_K z.1, A_K z.2.1) = ((0 : Fin F.rank → K), (0 : ↥C → K))
        simp only [Prod.mk.injEq, true_and]
      have h1 := (D.comp M).finrank_range_add_finrank_ker
      have h2 := ((B_K.prodMap A_K).comp q).finrank_range_add_finrank_ker
      rw [hker] at h1
      have h3 : Module.finrank K (D.comp M).range =
          Module.finrank K ((B_K.prodMap A_K).comp q).range := by omega
      rw [h3, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hq_surj),
        LinearMap.range_prodMap, (B_K.range.prodEquiv A_K.range).finrank_eq, Module.finrank_prod]
    -- Integral matrix identities: A_Z * B_Z = 2 • I and B_Z * A_Z = (diffMatrix w)ᵀ
    have hAB : A_Z * B_Z = Matrix.diagonal (fun _ => (2 : ℤ)) := by
      ext β γ
      rw [Matrix.mul_apply]
      change Lattice.pair β.val (d.coroot γ.val) = _
      by_cases h : β = γ
      · subst h; rw [Matrix.diagonal_apply_eq, (d.reflection _ (hc.sub β.property)).1]
      · rw [Matrix.diagonal_apply_ne _ h, hc.orth _ β.property _ γ.property (Subtype.val_injective.ne h)]
    have hBA : B_Z * A_Z = (diffMatrix w)ᵀ := by
      ext i j
      rw [Matrix.mul_apply, Matrix.transpose_apply]
      change ∑ β : ↥C, d.coroot β.val i * β.val j = (Pi.single i 1 - w (Pi.single i 1) : F.P) j
      rw [hc.expand (Pi.single i 1), Finset.sum_apply]
      have hp : ∀ a : F.Y, Lattice.pair (Pi.single i 1) a = a i := fun a => by
        rw [Lattice.pair, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same, one_mul]
        exact fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]
      simp only [hp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_coe_sort C (fun β => d.coroot β i * β j)
    have hBA_rank : Module.finrank (ZMod 2)
        (LinearMap.range ((B_Z.map (Int.castRingHom (ZMod 2))).mulVecLin.comp
          (A_Z.map (Int.castRingHom (ZMod 2))).mulVecLin)) = a_w w := by
      rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, hBA]
      change (((diffMatrix w).map (Int.castRingHom (ZMod 2)))ᵀ).rank = a_w w
      rw [Matrix.rank_transpose]
      rfl
    have hsum_mod2 := (OrbitLattice.rank_sum_iff
      (A_Z.map (Int.castRingHom (ZMod 2))).mulVecLin
      (B_Z.map (Int.castRingHom (ZMod 2))).mulVecLin).mpr
      (OrbitLattice.lift_kernel B_Z A_Z hAB)
    rw [Module.finrank_pi, Fintype.card_coe, hBA_rank] at hsum_mod2
    rw [hDM_rank]
    change (B_Z.map (Int.castRingHom K)).rank + (A_Z.map (Int.castRingHom K)).rank = C.card + a_w w
    rw [OrbitLattice.rank_mod_two B_Z K, OrbitLattice.rank_mod_two A_Z K]
    exact hsum_mod2
  -- (B) Each triple block `Sum.inr (Sum.inl ξ)` has rank `1`
  have hrank_triple : ∀ ξ : ↥tripleCenters,
      Module.finrank K (D.domRestrict (fiberBlock d blockOf (Sum.inr (Sum.inl ξ)))).range = 1 := by
    intro ξ
    have hξfix := (Finset.mem_filter.mp ξ.property).1
    have hξs : ξ.val ∈ d.signedRoots := (Finset.mem_filter.mp hξfix).1
    have hβ := htripleBeta_mem ξ
    have htop := htripleBeta_top ξ
    have hbot := htripleBeta_bot ξ
    let v_top := rootVec p (ξ.val + tripleBeta ξ)
    let v_mid := rootVec p ξ.val
    let v_bot := rootVec p (ξ.val - tripleBeta ξ)
    have hv_top_mem : v_top ∈ fiberBlock d blockOf (Sum.inr (Sum.inl ξ)) :=
      hblock_triple _ ξ (Or.inr (Or.inl rfl)) ▸ fiberBlock_mem_of_weight d blockOf (rootVec_weight hs p htop)
    have hv_mid_mem : v_mid ∈ fiberBlock d blockOf (Sum.inr (Sum.inl ξ)) :=
      hblock_triple _ ξ (Or.inl rfl) ▸ fiberBlock_mem_of_weight d blockOf (rootVec_weight hs p hξs)
    have hv_bot_mem : v_bot ∈ fiberBlock d blockOf (Sum.inr (Sum.inl ξ)) :=
      hblock_triple _ ξ (Or.inr (Or.inr rfl)) ▸ fiberBlock_mem_of_weight d blockOf (rootVec_weight hs p hbot)
    -- Nonzero arrow `D v_top = c • v_mid` with `c ≠ 0`
    have hD_top_eq : D v_top = G.model.ad (p.vectors (tripleBeta ξ)) v_top := by
      change G.model.ad (∑ γ ∈ C, p.vectors γ) v_top = _
      rw [G.model.ad_symm, map_sum, Finset.sum_eq_single (tripleBeta ξ)]
      · rw [G.model.ad_symm]
      · intro γ hγ hne
        have hwt : F.T.Weight (ξ.val + tripleBeta ξ - γ) (G.model.ad v_top (p.vectors γ)) := by
          have := (rootVec_weight hs p htop).ad (p.vectors_weight (hc.sub hγ))
          rwa [← sub_eq_add_neg] at this
        by_contra hne0
        have hα0 : ξ.val + tripleBeta ξ - γ ≠ 0 := by
          intro h0
          have hp := congrArg (fun x => Lattice.pair x (d.coroot (tripleBeta ξ))) h0
          rw [zero_pair, sub_pair, add_pair, cascade_pair_fixed hc hξfix hβ,
            (d.reflection _ (hc.sub hβ)).1, hc.orth γ hγ _ hβ hne] at hp; omega
        have hαs : ξ.val + tripleBeta ξ - γ ∈ d.signedRoots :=
          (d.mem_signedRoots _).mpr (h.support _ hα0 _ hne0 hwt)
        have hne1 : ξ.val + tripleBeta ξ - γ ≠ tripleBeta ξ := fun e => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot γ)) e
          rw [sub_pair, add_pair, cascade_pair_fixed hc hξfix hγ, hc.orth _ hβ γ hγ hne.symm,
            (d.reflection γ (hc.sub hγ)).1] at hp; omega
        have hneg1 : ξ.val + tripleBeta ξ - γ ≠ -tripleBeta ξ := fun e => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot γ)) e
          rw [sub_pair, add_pair, cascade_pair_fixed hc hξfix hγ, hc.orth _ hβ γ hγ hne.symm,
            (d.reflection γ (hc.sub hγ)).1, neg_pair, hc.orth _ hβ γ hγ hne.symm] at hp; omega
        have hne2 : ξ.val + tripleBeta ξ - γ ≠ γ := fun e => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot (tripleBeta ξ))) e
          rw [sub_pair, add_pair, cascade_pair_fixed hc hξfix hβ, (d.reflection _ (hc.sub hβ)).1,
            hc.orth γ hγ _ hβ hne] at hp; omega
        have hneg2 : ξ.val + tripleBeta ξ - γ ≠ -γ := fun e => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot (tripleBeta ξ))) e
          rw [sub_pair, add_pair, cascade_pair_fixed hc hξfix hβ, (d.reflection _ (hc.sub hβ)).1,
            hc.orth γ hγ _ hβ hne, neg_pair, hc.orth γ hγ _ hβ hne] at hp; omega
        exact cascade_at_most_one_two hs hd hc hαs hβ hγ hne.symm hne1 hneg1 hne2 hneg2
          (Or.inl (by rw [sub_pair, add_pair, cascade_pair_fixed hc hξfix hβ,
            (d.reflection _ (hc.sub hβ)).1, hc.orth γ hγ _ hβ hne]; omega))
          (Or.inr (by rw [sub_pair, add_pair, cascade_pair_fixed hc hξfix hγ,
            hc.orth _ hβ γ hγ hne.symm, (d.reflection γ (hc.sub hγ)).1]; omega))
      · exact fun h => (h hβ).elim
    have hD_top_ne : D v_top ≠ 0 := by
      rw [hD_top_eq, ← rootVec_neg_pos hs p (hc.sub hβ)]
      have hnegβ : -tripleBeta ξ ∈ d.signedRoots :=
        signed_neg ((d.mem_signedRoots _).mpr (.inl (hc.sub hβ)))
      obtain ⟨a, ha, u, g, hdom, hg, hu_eq, hmet_u, hus⟩ := exists_weyl_dominant h.support hnegβ
      let gd : d.DominantRoot a := ⟨h.support, hd, ha, hdom⟩
      rw [ad_rootVec_ne_zero_iff_weyl h hg hus hnegβ htop, hu_eq, rootVec_neg_pos hs p ha]
      have hupair : Lattice.pair (u (ξ.val + tripleBeta ξ)) (d.coroot a) = 2 := by
        have hm1 := metric_pair_signed hs (hus _ hnegβ) (u (ξ.val + tripleBeta ξ))
        have hm2 := metric_pair_signed hs hnegβ (ξ.val + tripleBeta ξ)
        rw [hmet_u, hmet_u] at hm1
        have hpeq := mul_right_cancel₀ (signedRoot_metric_pos hnegβ).ne' (hm1.trans hm2.symm)
        rw [hu_eq, signedCoroot_of_neg_mem_roots hs (by rwa [neg_neg]), neg_neg, pair_neg] at hpeq
        rw [signedCoroot_of_neg_mem_roots hs (by rw [neg_neg]; exact hc.sub hβ), neg_neg, pair_neg,
          add_pair, cascade_pair_fixed hc hξfix hβ, (d.reflection _ (hc.sub hβ)).1] at hpeq
        omega
      have hu_pos : u (ξ.val + tripleBeta ξ) ∈ d.roots :=
        gd.from_signed (hus _ htop) (by omega)
      have hu_ne : u (ξ.val + tripleBeta ξ) ≠ a := by
        intro heq
        have huβ : u (tripleBeta ξ) = a := by
          have := congrArg Neg.neg hu_eq; simpa [map_neg] using this
        have h0 : u ξ.val = 0 := by
          rw [map_add, huβ] at heq; exact add_eq_right.mp heq
        exact d.signedRoot_ne ⟨_, hξs⟩ (u.injective (h0.trans (map_zero u).symm))
      rw [rootVec_of_pos p hu_pos]
      exact gd.high_arrow h hu_pos hu_ne (by omega)
    have hD_top_wt : F.T.Weight ξ.val (D v_top) := by
      rw [hD_top_eq]
      have := (p.vectors_weight (hc.sub hβ)).ad (rootVec_weight hs p htop)
      simpa [add_comm, add_assoc] using this
    obtain ⟨c, hc_eq⟩ := h.multiple (d.signedRoot_ne ⟨_, hξs⟩) (rootVec_weight hs p hξs)
      (rootVec_ne h hξs) hD_top_wt
    have hc_ne : c ≠ 0 := fun hz => hD_top_ne (by rw [hc_eq, hz, zero_smul])
    have hD_mid_zero : D v_mid = 0 := by
      have hv_eq : v_mid = c⁻¹ • D v_top := by rw [hc_eq, inv_smul_smul₀ hc_ne]
      rw [hv_eq, map_smul, hD_sq, smul_zero]
    have hD_bot_zero : D v_bot = 0 := by
      change G.model.ad (∑ γ ∈ C, p.vectors γ) v_bot = 0
      rw [G.model.ad_symm, map_sum]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hwt : F.T.Weight (ξ.val - tripleBeta ξ - γ) (G.model.ad v_bot (p.vectors γ)) := by
        have := (rootVec_weight hs p hbot).ad (p.vectors_weight (hc.sub hγ))
        rwa [← sub_eq_add_neg] at this
      by_contra hne0
      by_cases hγβ : γ = tripleBeta ξ
      · rw [hγβ] at hwt hne0
        have hα0 : ξ.val - tripleBeta ξ - tripleBeta ξ ≠ 0 := by
          intro h0
          have hp := congrArg (fun x => Lattice.pair x (d.coroot (tripleBeta ξ))) h0
          rw [zero_pair, sub_pair, sub_pair, cascade_pair_fixed hc hξfix hβ,
            (d.reflection _ (hc.sub hβ)).1] at hp; omega
        have hαs : ξ.val - tripleBeta ξ - tripleBeta ξ ∈ d.signedRoots :=
          (d.mem_signedRoots _).mpr (h.support _ hα0 _ hne0 hwt)
        have hbnd := abs_pair_le_three hs hd hαs ((d.mem_signedRoots _).mpr (.inl (hc.sub hβ)))
        rw [signedCoroot_of_mem_roots d (hc.sub hβ), sub_pair, sub_pair,
          cascade_pair_fixed hc hξfix hβ, (d.reflection _ (hc.sub hβ)).1] at hbnd
        omega
      · have hα0 : ξ.val - tripleBeta ξ - γ ≠ 0 := by
          intro h0
          have hp := congrArg (fun x => Lattice.pair x (d.coroot (tripleBeta ξ))) h0
          rw [zero_pair, sub_pair, sub_pair, cascade_pair_fixed hc hξfix hβ,
            (d.reflection _ (hc.sub hβ)).1, hc.orth γ hγ _ hβ hγβ] at hp; omega
        have hαs : ξ.val - tripleBeta ξ - γ ∈ d.signedRoots :=
          (d.mem_signedRoots _).mpr (h.support _ hα0 _ hne0 hwt)
        have hne1 : ξ.val - tripleBeta ξ - γ ≠ tripleBeta ξ := fun e => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot γ)) e
          rw [sub_pair, sub_pair, cascade_pair_fixed hc hξfix hγ, hc.orth _ hβ γ hγ (Ne.symm hγβ),
            (d.reflection γ (hc.sub hγ)).1] at hp; omega
        have hneg1 : ξ.val - tripleBeta ξ - γ ≠ -tripleBeta ξ := fun e => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot γ)) e
          rw [sub_pair, sub_pair, cascade_pair_fixed hc hξfix hγ, hc.orth _ hβ γ hγ (Ne.symm hγβ),
            (d.reflection γ (hc.sub hγ)).1, neg_pair, hc.orth _ hβ γ hγ (Ne.symm hγβ)] at hp; omega
        have hne2 : ξ.val - tripleBeta ξ - γ ≠ γ := fun e => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot (tripleBeta ξ))) e
          rw [sub_pair, sub_pair, cascade_pair_fixed hc hξfix hβ, (d.reflection _ (hc.sub hβ)).1,
            hc.orth γ hγ _ hβ hγβ] at hp; omega
        have hneg2 : ξ.val - tripleBeta ξ - γ ≠ -γ := fun e => by
          have hp := congrArg (fun x => Lattice.pair x (d.coroot (tripleBeta ξ))) e
          rw [sub_pair, sub_pair, cascade_pair_fixed hc hξfix hβ, (d.reflection _ (hc.sub hβ)).1,
            hc.orth γ hγ _ hβ hγβ, neg_pair, hc.orth γ hγ _ hβ hγβ] at hp; omega
        exact cascade_at_most_one_two hs hd hc hαs hβ hγ (Ne.symm hγβ) hne1 hneg1 hne2 hneg2
          (Or.inr (by rw [sub_pair, sub_pair, cascade_pair_fixed hc hξfix hβ,
            (d.reflection _ (hc.sub hβ)).1, hc.orth γ hγ _ hβ hγβ]; omega))
          (Or.inr (by rw [sub_pair, sub_pair, cascade_pair_fixed hc hξfix hγ,
            hc.orth _ hβ γ hγ (Ne.symm hγβ), (d.reflection γ (hc.sub hγ)).1]; omega))
    -- Show range equals `K ∙ v_mid`
    have hrange_mid : (D.domRestrict (fiberBlock d blockOf (Sum.inr (Sum.inl ξ)))).range = K ∙ v_mid := by
      apply le_antisymm
      · rintro _ ⟨⟨v, hv⟩, rfl⟩
        change D v ∈ K ∙ v_mid
        rw [← d.adSplit.sum_proj v, map_sum]
        refine Submodule.sum_mem _ fun b _ => ?_
        change D (d.weightProj b v) ∈ K ∙ v_mid
        by_cases hzero : d.weightProj b v = 0
        · rw [hzero, map_zero]; exact Submodule.zero_mem _
        have hbf : blockOf b = Sum.inr (Sum.inl ξ) := by
          by_contra hne; exact hzero (hv b hne)
        rcases (hblock_triple_iff b ξ).mp hbf with hb | hb | hb
        · rw [hb]
          obtain ⟨k, hk⟩ := h.multiple (d.signedRoot_ne ⟨_, hξs⟩) (rootVec_weight hs p hξs)
            (rootVec_ne h hξs) (d.weightProj_weight _ v)
          rw [hk, map_smul, hD_mid_zero, smul_zero]; exact Submodule.zero_mem _
        · rw [hb]
          obtain ⟨k, hk⟩ := h.multiple (d.signedRoot_ne ⟨_, htop⟩) (rootVec_weight hs p htop)
            (rootVec_ne h htop) (d.weightProj_weight _ v)
          rw [hk, map_smul, hc_eq, smul_smul]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · rw [hb]
          obtain ⟨k, hk⟩ := h.multiple (d.signedRoot_ne ⟨_, hbot⟩) (rootVec_weight hs p hbot)
            (rootVec_ne h hbot) (d.weightProj_weight _ v)
          rw [hk, map_smul, hD_bot_zero, smul_zero]; exact Submodule.zero_mem _
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨⟨c⁻¹ • v_top, Submodule.smul_mem _ _ hv_top_mem⟩, ?_⟩
        change D (c⁻¹ • v_top) = v_mid
        rw [map_smul, hc_eq, inv_smul_smul₀ hc_ne]
    rw [hrange_mid, finrank_span_singleton (rootVec_ne h hξs)]
  -- (C) Each singleton block `Sum.inr (Sum.inr (Sum.inl ξ))` has rank `0`
  have hrank_single : ∀ ξ : ↥singletons,
      Module.finrank K (D.domRestrict (fiberBlock d blockOf (Sum.inr (Sum.inr (Sum.inl ξ))))).range = 0 := by
    intro ξ
    have hξfix := (Finset.mem_filter.mp ξ.property).1
    have hξs : ξ.val ∈ d.signedRoots := (Finset.mem_filter.mp hξfix).1
    have hno_add := (Finset.mem_filter.mp ξ.property).2
    have hrange_bot : (D.domRestrict (fiberBlock d blockOf (Sum.inr (Sum.inr (Sum.inl ξ))))).range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      rw [Submodule.mem_bot]
      change D v = 0
      rw [← d.adSplit.sum_proj v, map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      change D (d.weightProj b v) = 0
      by_cases hzero : d.weightProj b v = 0
      · rw [hzero, map_zero]
      have hbf : blockOf b = Sum.inr (Sum.inr (Sum.inl ξ)) := by
        by_contra hne; exact hzero (hv b hne)
      have hbξ : b = ξ.val := (hblock_single_iff b ξ).mp hbf
      rw [hbξ]
      change G.model.ad (∑ β ∈ C, p.vectors β) (d.weightProj ξ.val v) = 0
      rw [G.model.ad_symm, map_sum]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hwt : F.T.Weight (ξ.val - β) (G.model.ad (d.weightProj ξ.val v) (p.vectors β)) := by
        have := (d.weightProj_weight ξ.val v).ad (p.vectors_weight (hc.sub hβ))
        rwa [← sub_eq_add_neg] at this
      by_contra hne0
      have hα0 : ξ.val - β ≠ 0 := by
        intro h0
        have hp := congrArg (fun x => Lattice.pair x (d.coroot β)) h0
        rw [zero_pair, sub_pair, cascade_pair_fixed hc hξfix hβ, (d.reflection β (hc.sub hβ)).1] at hp
        omega
      have hsub_s : ξ.val - β ∈ d.signedRoots :=
        (d.mem_signedRoots _).mpr (h.support _ hα0 _ hne0 hwt)
      have htop_s : ξ.val + β ∈ d.signedRoots := by
        have hr := hs.reflect (hc.sub hβ) hsub_s
        rw [d.reflection_apply, sub_pair, cascade_pair_fixed hc hξfix hβ,
          (d.reflection β (hc.sub hβ)).1] at hr
        have heq : ξ.val - β - (0 - 2 : ℤ) • β = ξ.val + β := by module
        exact heq ▸ hr
      exact hno_add β hβ htop_s
    rw [hrange_bot, finrank_bot]
  -- (D) Each nonzero parity block `Sum.inr (Sum.inr (Sum.inr ε))` is acyclic via Jacobi contraction
  have hrank_odd : ∀ ε : {ε : ↥C → ZMod 2 // ε ≠ 0},
      2 * Module.finrank K (D.domRestrict (fiberBlock d blockOf (Sum.inr (Sum.inr (Sum.inr ε))))).range =
        (d.signedRoots.filter (fun α => par α = ε.val)).card := by
    intro ε
    let Vε := fiberBlock d blockOf (Sum.inr (Sum.inr (Sum.inr ε)))
    -- Pick β ∈ C with ε β = 1
    have hexβ : ∃ β : ↥C, ε.val β ≠ 0 := by
      by_contra! hall
      exact ε.property (funext hall)
    obtain ⟨β, hβne⟩ := hexβ
    have hεβ : ε.val β = 1 := by
      have h2 := ZMod.val_lt (ε.val β)
      have h0 : (ε.val β).val ≠ 0 := fun h => hβne ((ZMod.val_eq_zero _).mp h)
      have h1 : (ε.val β).val = 1 := by omega
      exact (ZMod.natCast_zmod_val (ε.val β)).symm.trans (by rw [h1]; rfl)
    let Eβ : G.lie := (p.root β.val (hc.sub β.property)).plus.vector
    let H : G.lie →ₗ[K] G.lie := G.model.ad Eβ
    -- H preserves Vε
    have hH_inv : ∀ v ∈ Vε, H v ∈ Vε := by
      intro v hv b hfb
      have hsum : β.val + (b - β.val) = b := by abel
      have hproj : d.weightProj b (H v) = H (d.weightProj (b - β.val) v) := by
        have h1 := d.weightProj_ad (p.root β.val (hc.sub β.property)).plus.vector_weight (b - β.val) v
        rwa [hsum] at h1
      rw [hproj]
      have hpar_sub : par (b - β.val) = par b := by
        have h1 := hpar_add_C (b - β.val) β.val β.property
        rw [sub_add_cancel] at h1
        exact h1.symm
      have hfb' : blockOf (b - β.val) ≠ Sum.inr (Sum.inr (Sum.inr ε)) := by
        rw [ne_eq, hblock_odd] at hfb ⊢
        rwa [hpar_sub]
      rw [hv (b - β.val) hfb', map_zero]
    -- `D Eβ = corootTangent β`
    have hDEβ : D Eβ = (p.root β.val (hc.sub β.property)).corootTangent := by
      change G.model.ad (∑ γ ∈ C, p.vectors γ) Eβ = _
      rw [G.model.ad_symm, map_sum, Finset.sum_eq_single β.val]
      · rw [G.model.ad_symm, p.vectors_eq (hc.sub β.property),
          (p.root β.val (hc.sub β.property)).coroot_bracket (hc.sub β.property)]
      · intro γ hγ hne
        have hwt : F.T.Weight ((1 : ℤ) • β.val + (-1 : ℤ) • γ) (G.model.ad Eβ (p.vectors γ)) := by
          have := (p.root β.val (hc.sub β.property)).plus.vector_weight.ad (p.vectors_weight (hc.sub hγ))
          simpa [one_smul, neg_one_smul] using this
        have hnm := hc.no_mix hs hd β.property hγ (Ne.symm hne) (by decide : (1 : ℤ) ≠ 0) (by decide : (-1 : ℤ) ≠ 0)
        by_contra hne0
        exact hnm.2 ((d.mem_signedRoots _).mpr (h.support _ hnm.1 _ hne0 hwt))
      · exact fun h => (h β.property).elim
    -- Jacobi contraction: `D (H v) + H (D v) = v` on `Vε`
    have hcontract : ∀ v ∈ Vε, D (H v) + H (D v) = v := by
      intro v hv
      have hjac := G.model.ad_ad (cascadeSumVec p C) Eβ v
      change D (H v) = G.model.ad (D Eβ) v + H (D v) at hjac
      have hsum_eq : D (H v) + H (D v) = G.model.ad (D Eβ) v := by
        rw [hjac, add_assoc, twice K, add_zero]
      rw [hsum_eq, hDEβ]
      rw [← d.adSplit.sum_proj v, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change G.model.ad (p.root β.val (hc.sub β.property)).corootTangent (d.weightProj b v) =
        d.weightProj b v
      by_cases hzero : d.weightProj b v = 0
      · rw [hzero, map_zero]
      have hparb : par b = ε.val := (hblock_odd b ε).mp (by
        by_contra hne; exact hzero (hv b hne))
      have hodd : (Lattice.pair b (d.coroot β.val) : K) = 1 := by
        have h1 : (Lattice.pair b (d.coroot β.val) : ZMod 2) = 1 := by
          have := congrFun hparb β; rwa [hεβ] at this
        have hcast : (ZMod.castHom (dvd_refl 2) K) (Lattice.pair b (d.coroot β.val) : ZMod 2) =
            (Lattice.pair b (d.coroot β.val) : K) := map_intCast _ _
        rw [← hcast, h1, map_one]
      rw [(p.root β.val (hc.sub β.property)).coroot_action (d.weightProj_weight b v), hodd, one_smul]
    -- Exactness: `ker (D|_Vε) = range (D|_Vε)`
    let Dε : Vε →ₗ[K] Vε :=
      (D.domRestrict Vε).codRestrict Vε (fun x => hD_inv _ x.val x.property)
    have hker_eq_range : Dε.ker = Dε.range := by
      apply le_antisymm
      · intro x hx
        have hDx : D x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
        refine ⟨⟨H x.val, hH_inv x.val x.property⟩, Subtype.ext ?_⟩
        have hc' := hcontract x.val x.property
        rw [hDx, map_zero, add_zero] at hc'
        exact hc'
      · rintro _ ⟨x, rfl⟩
        exact LinearMap.mem_ker.mpr (Subtype.ext (hD_sq x.val))
    have hrn := Dε.finrank_range_add_finrank_ker
    rw [hker_eq_range, ← two_mul] at hrn
    have hr_eq : Module.finrank K Dε.range = Module.finrank K (D.domRestrict Vε).range := by
      have hmap : Dε.range.map Vε.subtype = (D.domRestrict Vε).range := by
        ext y
        simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨Dε x, ⟨x, rfl⟩, rfl⟩
      rw [← hmap]
      exact (Submodule.equivMapOfInjective Vε.subtype Vε.subtype_injective Dε.range).finrank_eq
    rw [← hr_eq, hrn]
    -- Compute `finrank K Vε = (d.signedRoots.filter (par · = ε.val)).card`
    let Φε := d.signedRoots.filter (fun α => par α = ε.val)
    let vec : ↥Φε → G.lie := fun i => d.signedVector ⟨i.val, (Finset.mem_filter.mp i.property).1⟩
    have hvec_indep : LinearIndependent K vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc' i
      have hp := congrArg (d.weightProj i.val) hc'
      rw [map_sum, map_zero, Finset.sum_eq_single i] at hp
      · dsimp only [vec] at hp
        have hwi := d.signedVector_weight ⟨i.val, (Finset.mem_filter.mp i.property).1⟩
        rw [map_smul, d.weightProj_same hwi] at hp
        exact (smul_eq_zero.mp hp).resolve_right (d.signedVector_ne _)
      · intro j _ hji
        dsimp only [vec]
        rw [map_smul, d.weightProj_other (Subtype.val_injective.ne hji.symm)
          (d.signedVector_weight _), smul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    have hVε_eq : Vε = Submodule.span K (Set.range vec) := by
      apply le_antisymm
      · intro v hv
        apply d.weightProj_induction
        intro b
        by_cases hzero : d.weightProj b v = 0
        · rw [hzero]; exact Submodule.zero_mem _
        have hparb : par b = ε.val := (hblock_odd b ε).mp (by
          by_contra hne; exact hzero (hv b hne))
        have hb0 : b ≠ 0 := by
          intro h0; subst h0
          have hpar0 : par 0 = 0 := funext fun β => by
            change (Lattice.pair 0 (d.coroot β.val) : ZMod 2) = 0; simp
          exact ε.property (hparb.symm.trans hpar0)
        have hbs : b ∈ d.signedRoots :=
          (d.mem_signedRoots b).mpr (r.support b hb0 _ hzero (d.weightProj_weight b v))
        let i : ↥Φε := ⟨b, Finset.mem_filter.mpr ⟨hbs, hparb⟩⟩
        obtain ⟨c, hc'⟩ := r.weight ⟨b, hbs⟩ _ (d.weightProj_weight b v)
        rw [hc']
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hbf : blockOf i.val = Sum.inr (Sum.inr (Sum.inr ε)) :=
          (hblock_odd i.val ε).mpr (Finset.mem_filter.mp i.property).2
        change vec i ∈ fiberBlock d blockOf (Sum.inr (Sum.inr (Sum.inr ε)))
        rw [← hbf]
        exact fiberBlock_mem_of_weight d blockOf (d.signedVector_weight _)
    rw [hVε_eq, finrank_span_eq_card hvec_indep, Fintype.card_coe]
  -- (E) Count moved roots across all blocks and assemble!
  have hmoved_count : 2 * p_w d w =
      2 * C.card + 2 * tripleCenters.card +
        ∑ ε : {ε : ↥C → ZMod 2 // ε ≠ 0}, (d.signedRoots.filter (fun α => par α = ε.val)).card := by
    have hmov_eq : (movedRoots d w).card = 2 * p_w d w := by
      rw [movedRoots_card_eq_two_mul_movedOrbits d hw.involutive hw.signed_mem,
        movedOrbits_card_eq_p_w d hw.involutive hw.signed_mem]
    rw [← hmov_eq]
    -- Partition `movedRoots d w` into: `C ∪ C.image Neg.neg`, `tripleTops ∪ tripleBots`, and `oddRoots`
    let M_core_roots : Finset F.P := C ∪ C.image (fun β => -β)
    let M_tri_roots : Finset F.P :=
      tripleCenters.attach.image (fun ξ => ξ.val + tripleBeta ξ) ∪
      tripleCenters.attach.image (fun ξ => ξ.val - tripleBeta ξ)
    let M_odd_roots : Finset F.P := d.signedRoots.filter (fun α => par α ≠ 0)
    have hM_core_card : M_core_roots.card = 2 * C.card := by
      have hdisj : Disjoint C (C.image (fun β => -β)) := by
        rw [Finset.disjoint_left]
        intro x hx himg
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp himg
        exact hs.asymmetric (hc.sub hβ) (hc.sub hx)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => neg_injective h), two_mul]
    have hM_tri_card : M_tri_roots.card = 2 * tripleCenters.card := by
      have hinj1 : Function.Injective (fun ξ : ↥tripleCenters => ξ.val + tripleBeta ξ) :=
        fun ξ₁ ξ₂ heq => htriple_unique ξ₁ ξ₂ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl heq))
      have hinj2 : Function.Injective (fun ξ : ↥tripleCenters => ξ.val - tripleBeta ξ) :=
        fun ξ₁ ξ₂ heq => htriple_unique ξ₁ ξ₂ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr heq))
      have hdisj : Disjoint (tripleCenters.attach.image (fun ξ => ξ.val + tripleBeta ξ))
          (tripleCenters.attach.image (fun ξ => ξ.val - tripleBeta ξ)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨ξ₁, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨ξ₂, _, heq⟩ := Finset.mem_image.mp hx2
        have hξeq := htriple_unique ξ₁ ξ₂ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr heq.symm))
        subst hξeq
        have hβ := htripleBeta_mem ξ₁
        have hp := congrArg (fun y => Lattice.pair y (d.coroot (tripleBeta ξ₁))) heq
        rw [sub_pair, add_pair, cascade_pair_fixed hc (Finset.mem_filter.mp ξ₁.property).1 hβ,
          (d.reflection _ (hc.sub hβ)).1] at hp
        omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ hinj2, Finset.card_attach, two_mul]
    have hM_odd_card : M_odd_roots.card =
        ∑ ε : {ε : ↥C → ZMod 2 // ε ≠ 0}, (d.signedRoots.filter (fun α => par α = ε.val)).card := by
      have hbi : M_odd_roots =
          Finset.univ.biUnion (fun ε : {ε : ↥C → ZMod 2 // ε ≠ 0} =>
            d.signedRoots.filter (fun α => par α = ε.val)) := by
        ext α
        simp only [M_odd_roots, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hα, hne⟩; exact ⟨⟨par α, hne⟩, hα, rfl⟩
        · rintro ⟨ε, hα, hpar⟩; exact ⟨hα, hpar.symm ▸ ε.property⟩
      rw [hbi, Finset.card_biUnion]
      intro ε₁ _ ε₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro α h1 h2
      exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hpart : movedRoots d w = M_core_roots ∪ M_tri_roots ∪ M_odd_roots := by
      ext α
      simp only [movedRoots, M_core_roots, M_tri_roots, M_odd_roots, Finset.mem_union,
        Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨hα, hmov⟩
        by_cases hp : par α ≠ 0
        · exact Or.inr ⟨hα, hp⟩
        push Not at hp
        left
        rcases cascade_even_root_trichotomy hs hd hc hα ((hpar_even_iff α).mp hp) with
          (hC | hC) | hfix | ⟨β, hβ, hcase⟩
        · exact Or.inl (Or.inl hC)
        · exact Or.inl (Or.inr ⟨-α, hC, neg_neg α⟩)
        · exact (hmov (Finset.mem_filter.mp hfix).2).elim
        · right
          rcases hcase with ⟨hξfix, hsum⟩ | ⟨hξfix, hsub, htop⟩
          · have hmem : α - β ∈ tripleCenters :=
              Finset.mem_filter.mpr ⟨hξfix, β, hβ, hsum.symm ▸ hα⟩
            have hβeq := htripleBeta_eq ⟨α - β, hmem⟩ β hβ (hsum.symm ▸ hα)
            exact Or.inl ⟨⟨α - β, hmem⟩, by rw [← hβeq]; exact hsum⟩
          · have hmem : α + β ∈ tripleCenters := Finset.mem_filter.mpr ⟨hξfix, β, hβ, htop⟩
            have hβeq := htripleBeta_eq ⟨α + β, hmem⟩ β hβ htop
            exact Or.inr ⟨⟨α + β, hmem⟩, by rw [← hβeq]; exact hsub⟩
      · rintro ((hcore | htri) | ⟨hα, hodd⟩)
        · rcases hcore with hC | ⟨β, hβ, rfl⟩
          · refine ⟨(d.mem_signedRoots _).mpr (.inl (hc.sub hC)), fun hfix => ?_⟩
            have := cascade_pair_fixed hc (Finset.mem_filter.mpr ⟨(d.mem_signedRoots _).mpr (.inl (hc.sub hC)), hfix⟩) hC
            rw [(d.reflection _ (hc.sub hC)).1] at this; omega
          · refine ⟨signed_neg ((d.mem_signedRoots _).mpr (.inl (hc.sub hβ))), fun hfix => ?_⟩
            have := cascade_pair_fixed hc (Finset.mem_filter.mpr ⟨signed_neg ((d.mem_signedRoots _).mpr (.inl (hc.sub hβ))), hfix⟩) hβ
            rw [neg_pair, (d.reflection _ (hc.sub hβ)).1] at this; omega
        · rcases htri with ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩
          · refine ⟨htripleBeta_top ξ, fun hfix => ?_⟩
            have hβ := htripleBeta_mem ξ
            have := cascade_pair_fixed hc (Finset.mem_filter.mpr ⟨htripleBeta_top ξ, hfix⟩) hβ
            rw [add_pair, cascade_pair_fixed hc (Finset.mem_filter.mp ξ.property).1 hβ,
              (d.reflection _ (hc.sub hβ)).1] at this; omega
          · refine ⟨htripleBeta_bot ξ, fun hfix => ?_⟩
            have hβ := htripleBeta_mem ξ
            have := cascade_pair_fixed hc (Finset.mem_filter.mpr ⟨htripleBeta_bot ξ, hfix⟩) hβ
            rw [sub_pair, cascade_pair_fixed hc (Finset.mem_filter.mp ξ.property).1 hβ,
              (d.reflection _ (hc.sub hβ)).1] at this; omega
        · refine ⟨hα, fun hfix => hodd ?_⟩
          exact (hpar_even_iff α).mpr fun β hβ => by
            rw [cascade_pair_fixed hc (Finset.mem_filter.mpr ⟨hα, hfix⟩) hβ]; exact ⟨0, rfl⟩
    have hdisj1 : Disjoint M_core_roots M_tri_roots := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [M_core_roots, M_tri_roots, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
        true_and] at hx1 hx2
      rcases hx2 with ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩
      · have hc' := htriple_in_core_false ξ _ (Or.inr (Or.inl rfl))
        rcases hx1 with hC | ⟨β, hβ, heq⟩
        · exact hc'.2.1 hC
        · exact hc'.2.2 (by rw [← heq, neg_neg]; exact hβ)
      · have hc' := htriple_in_core_false ξ _ (Or.inr (Or.inr rfl))
        rcases hx1 with hC | ⟨β, hβ, heq⟩
        · exact hc'.2.1 hC
        · exact hc'.2.2 (by rw [← heq, neg_neg]; exact hβ)
    have hdisj2 : Disjoint (M_core_roots ∪ M_tri_roots) M_odd_roots := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hodd := (Finset.mem_filter.mp hx2).2
      apply hodd
      rw [Finset.mem_union] at hx1
      rcases hx1 with hc1 | ht1
      · simp only [M_core_roots, Finset.mem_union, Finset.mem_image] at hc1
        rw [hpar_even_iff]
        intro γ hγ
        rcases hc1 with hC | ⟨β, hβ, rfl⟩
        · by_cases h : x = γ
          · subst h; rw [(d.reflection x (hc.sub hC)).1]; exact ⟨1, rfl⟩
          · rw [hc.orth x hC γ hγ h]; exact ⟨0, rfl⟩
        · by_cases h : β = γ
          · subst h; rw [neg_pair, (d.reflection β (hc.sub hβ)).1]; exact ⟨-1, rfl⟩
          · rw [neg_pair, hc.orth β hβ γ hγ h, neg_zero]; exact ⟨0, rfl⟩
      · simp only [M_tri_roots, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and] at ht1
        rw [hpar_even_iff]
        intro γ hγ
        rcases ht1 with ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩
        · have hβ := htripleBeta_mem ξ
          rw [add_pair, cascade_pair_fixed hc (Finset.mem_filter.mp ξ.property).1 hγ, zero_add]
          by_cases h : tripleBeta ξ = γ
          · rw [h, (d.reflection γ (hc.sub hγ)).1]; exact ⟨1, rfl⟩
          · rw [hc.orth _ hβ γ hγ h]; exact ⟨0, rfl⟩
        · have hβ := htripleBeta_mem ξ
          rw [sub_pair, cascade_pair_fixed hc (Finset.mem_filter.mp ξ.property).1 hγ, zero_sub]
          by_cases h : tripleBeta ξ = γ
          · rw [h, (d.reflection γ (hc.sub hγ)).1]; exact ⟨-1, rfl⟩
          · rw [hc.orth _ hβ γ hγ h, neg_zero]; exact ⟨0, rfl⟩
    rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hM_core_card, hM_tri_card, hM_odd_card]
  -- Expand `hrank_sum` over the 4-way sum `BlockIdx`
  have hsum_expand : Module.finrank K D.range =
      (C.card + a_w w) + tripleCenters.card + 0 +
        ∑ ε : {ε : ↥C → ZMod 2 // ε ≠ 0},
          Module.finrank K (D.domRestrict (fiberBlock d blockOf (Sum.inr (Sum.inr (Sum.inr ε))))).range := by
    rw [hrank_sum]
    dsimp only [BlockIdx]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.card_singleton, hrank_core,
      hrank_triple, hrank_single, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, one_mul, mul_one, mul_zero, add_assoc]
  have hdouble : 2 * Module.finrank K D.range = 2 * (p_w d w + a_w w) := by
    rw [hsum_expand, mul_add, mul_add, mul_add, Finset.mul_sum]
    simp_rw [hrank_odd]
    omega
  change Module.finrank K D.range = p_w d w + a_w w
  omega

end OrbitDifferentialRanks

/-! ## Section 5: Lattice obstruction theorems (`thm:exponential`, `cor:square-index`, `cor:smooth`) -/

section LatticeObstructions

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- Dual reflection formula for any root `γ ∈ Φ` negated by `w₀`:
`2 • γ^∨ = ∑_{β ∈ κ} ⟨β, γ^∨⟩ • β^∨`. -/
theorem twice_signedCoroot_cascade_expansion {d : F.Data} (hs : d.Signed) (he : d.Expansion)
    {γ : F.P} (hγ : γ ∈ d.signedRoots) (hneg : d.w₀ γ = -γ) :
    (2 : ℤ) • signedCoroot d γ =
      ∑ β ∈ d.cascade, Lattice.pair β (signedCoroot d γ) • d.coroot β := by
  have hγΓ : γ ∈ d.Γ := (d.mem_Γ γ).mpr (by rw [hneg, neg_neg])
  have h2γ : γ + γ = ∑ β ∈ d.cascade, Lattice.pair γ (d.coroot β) • β := he.twice hγΓ
  have hcoord : ∀ (i : Fin F.rank) (y : F.Y), Lattice.pair (unitVector i) y = y i := fun i y => by
    unfold Lattice.pair unitVector
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  funext i
  rw [← hcoord i ((2 : ℤ) • signedCoroot d γ),
      ← hcoord i (∑ β ∈ d.cascade, Lattice.pair β (signedCoroot d γ) • d.coroot β)]
  apply mul_right_cancel₀ (signedRoot_metric_pos hγ).ne'
  rw [pair_smul, mul_assoc, metric_pair_signed hs hγ,
    show 2 * (2 * d.metric (unitVector i) γ) = 2 * d.metric (unitVector i) (γ + γ) by
      rw [metric_add_right]; ring,
    h2γ]
  have hmet_sum : ∀ (S : Finset F.P) (f : F.P → F.P),
      d.metric (unitVector i) (∑ β ∈ S, f β) = ∑ β ∈ S, d.metric (unitVector i) (f β) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [Data.metric]
    | insert a S ha ih => rw [Finset.sum_insert ha, metric_add_right, ih, Finset.sum_insert ha]
  rw [hmet_sum, Finset.mul_sum, Lattice.pair_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hβr : β ∈ d.roots := d.recursion.subset hβ
  rw [metric_smul_right, pair_smul]
  have h1 := d.metric_pair hβr (unitVector i)
  have h2 := d.metric_pair hβr γ
  have h3 := metric_pair_signed hs hγ β
  rw [d.metric_symm β γ] at h3
  have hmul : 2 * (Lattice.pair γ (d.coroot β) * d.metric (unitVector i) β) =
      Lattice.pair γ (d.coroot β) * (2 * d.metric (unitVector i) β) := by ring
  rw [hmul, ← h1]
  calc
    Lattice.pair γ (d.coroot β) * (Lattice.pair (unitVector i) (d.coroot β) * d.metric β β)
      = Lattice.pair (unitVector i) (d.coroot β) * (Lattice.pair γ (d.coroot β) * d.metric β β) := by ring
    _ = Lattice.pair (unitVector i) (d.coroot β) * (Lattice.pair β (signedCoroot d γ) * d.metric γ γ) := by
        rw [h2, ← h3]
    _ = Lattice.pair β (signedCoroot d γ) * Lattice.pair (unitVector i) (d.coroot β) * d.metric γ γ := by ring

omit [Infinite K] in
/-- Mod-2 independence of cascade coroots in `F.Y / 2 F.Y` is equivalent to `ker (d.orbitPsi (ZMod 2)) = ⊥`. -/
theorem coroot_indep_iff_orbitPsi_ker_bot (d : F.Data) :
    LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)) ↔
      LinearMap.ker (d.orbitPsi (ZMod 2)) = ⊥ := by
  rw [Fintype.linearIndependent_iff, Submodule.eq_bot_iff]
  constructor
  · intro hindep x hx
    funext β
    apply hindep x _ β
    have hsum : d.orbitPsi (ZMod 2) x = ∑ i : d.cascade, x i • OrbitLattice.reduce (d.coroot i.val) :=
      d.orbitPsi_sum (ZMod 2) x
    rw [← hsum]
    exact LinearMap.mem_ker.mp hx
  · intro hker x hx β
    have h0 : x = 0 := hker x (by rw [LinearMap.mem_ker, d.orbitPsi_sum (ZMod 2) x]; exact hx)
    exact congrFun h0 β

/-- **`coroot_indep_forces_long_in_cascade` (`thm:exponential`, L2053–2056)**:
If the cascade coroots `{d.coroot β | β ∈ d.cascade}` are `𝔽₂`-independent in `F.Y / 2 F.Y`,
then every long root `γ ∈ d.signedRoots` negated by `d.w₀` (maximal metric among cascade roots
non-orthogonal to `γ`) lies in `±d.cascade`. -/
theorem coroot_indep_forces_long_in_cascade {d : F.Data} (hs : d.Signed) (he : d.Expansion)
    (hindep : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)))
    {γ : F.P} (hγ : γ ∈ d.signedRoots) (hneg : d.w₀ γ = -γ)
    (hlong : ∀ β ∈ d.cascade, Lattice.pair γ (d.coroot β) ≠ 0 → d.metric β β ≤ d.metric γ γ) :
    γ ∈ d.cascade ∨ -γ ∈ d.cascade := by
  have hexp := twice_signedCoroot_cascade_expansion hs he hγ hneg
  -- Step 1: Every coefficient `⟨β, γ^∨⟩` is even by mod-2 independence of cascade coroots.
  have heven : ∀ β : d.cascade, Even (Lattice.pair β.val (signedCoroot d γ)) := by
    have hlin : ∑ β : d.cascade,
        ((Lattice.pair β.val (signedCoroot d γ) : ℤ) : ZMod 2) •
          OrbitLattice.reduce (d.coroot β.val) = 0 := by
      funext i
      rw [Finset.sum_apply]
      change ∑ β : d.cascade,
        ((Lattice.pair β.val (signedCoroot d γ) : ℤ) : ZMod 2) * ((d.coroot β.val i : ℤ) : ZMod 2) = 0
      have hcast : ∑ β : d.cascade,
          ((Lattice.pair β.val (signedCoroot d γ) : ℤ) : ZMod 2) * ((d.coroot β.val i : ℤ) : ZMod 2) =
          ((∑ β ∈ d.cascade, Lattice.pair β (signedCoroot d γ) * d.coroot β i : ℤ) : ZMod 2) := by
        rw [Int.cast_sum, ← Finset.sum_attach d.cascade]
        refine Finset.sum_congr rfl fun β _ => (Int.cast_mul _ _).symm
      rw [hcast]
      have hi := congrFun hexp i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hi
      rw [← hi, Int.cast_mul, Int.cast_ofNat]
      change (2 : ZMod 2) * _ = 0
      simp
    intro β
    have hz := Fintype.linearIndependent_iff.mp hindep _ hlin β
    have hdvd : (2 : ℤ) ∣ Lattice.pair β.val (signedCoroot d γ) := by
      simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨k, by omega⟩
  -- Step 2: Divide by 2 to get `γ^∨ = ∑_{β ∈ κ} k_β • β^∨`.
  choose k hk using heven
  let kfun (β : F.P) : ℤ := if hβ : β ∈ d.cascade then k ⟨β, hβ⟩ else 0
  have hk_eq : ∀ β (hβ : β ∈ d.cascade),
      Lattice.pair β (signedCoroot d γ) = 2 * kfun β := fun β hβ => by
    simp only [kfun, dite_eq_left hβ]
    have h1 := hk ⟨β, hβ⟩
    dsimp only at h1
    omega
  have hcor_eq : signedCoroot d γ = ∑ β ∈ d.cascade, kfun β • d.coroot β := by
    funext i
    have hi := congrFun hexp i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hi ⊢
    have hsum : ∑ β ∈ d.cascade, Lattice.pair β (signedCoroot d γ) * d.coroot β i =
        2 * ∑ β ∈ d.cascade, kfun β * d.coroot β i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [hk_eq β hβ, mul_assoc]
    omega
  -- Step 3: Pair with `γ` to get `2 = ∑_{β ∈ κ} k_β * ⟨γ, β^∨⟩`, where every nonzero term is ≥ 2.
  have hsum2 : ∑ β ∈ d.cascade, kfun β * Lattice.pair γ (d.coroot β) = 2 := by
    have h1 := pair_signedCoroot_self hs hγ
    rw [hcor_eq, Lattice.pair_sum] at h1
    simpa only [pair_smul] using h1
  have hterm_nonneg : ∀ β ∈ d.cascade, 0 ≤ kfun β * Lattice.pair γ (d.coroot β) := by
    intro β hβ
    have hβr := d.recursion.subset hβ
    have hmb := d.metric_pos ((d.positive β).mp hβr).1
    have hmg := signedRoot_metric_pos hγ
    have hrel : Lattice.pair γ (d.coroot β) * d.metric β β =
        2 * kfun β * d.metric γ γ := by
      have h1 := d.metric_pair hβr γ
      have h2 := metric_pair_signed hs hγ β
      rw [d.metric_symm β γ, hk_eq β hβ] at h2
      linarith
    have hmul : kfun β * Lattice.pair γ (d.coroot β) * d.metric β β =
        2 * (kfun β) ^ 2 * d.metric γ γ := by
      calc
        kfun β * Lattice.pair γ (d.coroot β) * d.metric β β
          = kfun β * (Lattice.pair γ (d.coroot β) * d.metric β β) := by ring
        _ = kfun β * (2 * kfun β * d.metric γ γ) := by rw [hrel]
        _ = 2 * (kfun β) ^ 2 * d.metric γ γ := by ring
    exact nonneg_of_mul_nonneg_left (by rw [hmul]; positivity) hmb
  have hterm_ge2 : ∀ β ∈ d.cascade, kfun β ≠ 0 →
      2 * (kfun β) ^ 2 ≤ kfun β * Lattice.pair γ (d.coroot β) := by
    intro β hβ hk0
    have hβr := d.recursion.subset hβ
    have hmb := d.metric_pos ((d.positive β).mp hβr).1
    have hmg := signedRoot_metric_pos hγ
    have hrel : Lattice.pair γ (d.coroot β) * d.metric β β =
        2 * kfun β * d.metric γ γ := by
      have h1 := d.metric_pair hβr γ
      have h2 := metric_pair_signed hs hγ β
      rw [d.metric_symm β γ, hk_eq β hβ] at h2
      linarith
    have hpne : Lattice.pair γ (d.coroot β) ≠ 0 := by
      intro hp0
      rw [hp0, zero_mul] at hrel
      have : kfun β = 0 := by
        have := (mul_eq_zero.mp hrel.symm).resolve_right hmg.ne'
        omega
      exact hk0 this
    have hle := hlong β hβ hpne
    have hmul : 2 * (kfun β) ^ 2 * d.metric β β ≤
        kfun β * Lattice.pair γ (d.coroot β) * d.metric β β := by
      have heq : kfun β * Lattice.pair γ (d.coroot β) * d.metric β β =
          2 * (kfun β) ^ 2 * d.metric γ γ := by
        calc
          kfun β * Lattice.pair γ (d.coroot β) * d.metric β β
            = kfun β * (Lattice.pair γ (d.coroot β) * d.metric β β) := by ring
          _ = kfun β * (2 * kfun β * d.metric γ γ) := by rw [hrel]
          _ = 2 * (kfun β) ^ 2 * d.metric γ γ := by ring
      rw [heq]
      nlinarith [sq_nonneg (kfun β)]
    exact le_of_mul_le_mul_right hmul hmb
  -- Pick a β₀ ∈ d.cascade with kfun β₀ ≠ 0
  have hex : ∃ β₀ ∈ d.cascade, kfun β₀ ≠ 0 := by
    by_contra! hall
    have hz : ∑ β ∈ d.cascade, kfun β * Lattice.pair γ (d.coroot β) = 0 :=
      Finset.sum_eq_zero fun β hβ => by rw [hall β hβ, zero_mul]
    omega
  obtain ⟨β₀, hβ₀, hk₀⟩ := hex
  have hsingle := Finset.single_le_sum hterm_nonneg hβ₀
  have hge2 := hterm_ge2 β₀ hβ₀ hk₀
  have hk_sq : (kfun β₀) ^ 2 = 1 := by
    have hpos : 1 ≤ (kfun β₀) ^ 2 := by
      have hcases : kfun β₀ ≤ -1 ∨ 1 ≤ kfun β₀ := by omega
      rcases hcases with h | h <;> nlinarith
    omega
  have hterm_eq : kfun β₀ * Lattice.pair γ (d.coroot β₀) = 2 := by omega
  have hβ₀r := d.recursion.subset hβ₀
  have hmb₀ := d.metric_pos ((d.positive β₀).mp hβ₀r).1
  have hmg := signedRoot_metric_pos hγ
  have hmet_eq : d.metric β₀ β₀ = d.metric γ γ := by
    have h1 := d.metric_pair hβ₀r γ
    have h2 := metric_pair_signed hs hγ β₀
    rw [d.metric_symm β₀ γ, hk_eq β₀ hβ₀] at h2
    have hmul : kfun β₀ * Lattice.pair γ (d.coroot β₀) * d.metric β₀ β₀ =
        2 * (kfun β₀) ^ 2 * d.metric γ γ := by
      calc
        kfun β₀ * Lattice.pair γ (d.coroot β₀) * d.metric β₀ β₀
          = kfun β₀ * (Lattice.pair γ (d.coroot β₀) * d.metric β₀ β₀) := by ring
        _ = kfun β₀ * (2 * kfun β₀ * d.metric γ γ) := by congr 1; linarith
        _ = 2 * (kfun β₀) ^ 2 * d.metric γ γ := by ring
    rw [hterm_eq, hk_sq] at hmul
    linarith
  have hmet_diff : d.metric (γ - kfun β₀ • β₀) (γ - kfun β₀ • β₀) = 0 := by
    have hm1 : d.metric γ β₀ = kfun β₀ * d.metric γ γ := by
      have h2 := metric_pair_signed hs hγ β₀
      rw [d.metric_symm β₀ γ, hk_eq β₀ hβ₀] at h2
      linarith
    rw [d.metric_sub, metric_sub_right, metric_sub_right,
      d.metric_smul, metric_smul_right, d.metric_smul, metric_smul_right,
      d.metric_symm β₀ γ, hmet_eq, hm1]
    calc
      d.metric γ γ - kfun β₀ * (kfun β₀ * d.metric γ γ) -
          (kfun β₀ * (kfun β₀ * d.metric γ γ) - kfun β₀ * (kfun β₀ * d.metric γ γ))
        = (1 - (kfun β₀) ^ 2) * d.metric γ γ := by ring
      _ = 0 := by rw [hk_sq]; ring
  have hγ_eq : γ = kfun β₀ • β₀ := sub_eq_zero.mp ((metric_eq_zero_iff d _).mp hmet_diff)
  have hk_cases : kfun β₀ = 1 ∨ kfun β₀ = -1 := by
    have hfac : (kfun β₀ - 1) * (kfun β₀ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> omega
  rcases hk_cases with h1 | hm1
  · left; rw [hγ_eq, h1, one_smul]; exact hβ₀
  · right; rw [hγ_eq, hm1, neg_one_smul, neg_neg]; exact hβ₀

/-- Global long-root specialization of `coroot_indep_forces_long_in_cascade`. -/
theorem coroot_indep_forces_global_long_in_cascade {d : F.Data} (hs : d.Signed) (he : d.Expansion)
    (hindep : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)))
    {γ : F.P} (hγ : γ ∈ d.signedRoots) (hneg : d.w₀ γ = -γ)
    (hlong : ∀ β ∈ d.cascade, d.metric β β ≤ d.metric γ γ) :
    γ ∈ d.cascade ∨ -γ ∈ d.cascade :=
  coroot_indep_forces_long_in_cascade hs he hindep hγ hneg (fun β hβ _ => hlong β hβ)

/-- **`defect_zero_no_adjacent_fixed` (`cor:square-index`, L2383–2386)**:
If `Γ = (1 - w₀) P` (equivalently `f = 0`), then no two distinct opposition-fixed simple roots
are adjacent in the Dynkin diagram (`⟨α, β^∨⟩ = 0`). -/
theorem defect_zero_no_adjacent_fixed {d : F.Data} (hs : d.Signed)
    (hw : WeylInvolution d d.w₀)
    (hΓ : d.Γ = LinearMap.range (LinearMap.id - d.w₀.toLinearMap))
    {α β : F.P} (hα : α ∈ simpleRoots d.roots) (hβ : β ∈ simpleRoots d.roots)
    (hne : α ≠ β) (hαfix : -d.w₀ α = α) (hβfix : -d.w₀ β = β) :
    Lattice.pair α (d.coroot β) = 0 := by
  have hαr := (mem_simpleRoots.mp hα).1
  have hβr := (mem_simpleRoots.mp hβ).1
  have hαs : α ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl hαr)
  have hβs : β ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl hβr)
  have even_pair : ∀ (u v : F.P), u ∈ d.roots → v ∈ d.roots → -d.w₀ u = u → -d.w₀ v = v →
      Even (Lattice.pair u (d.coroot v)) := by
    intro u v _ hvr hufix hvfix
    have huΓ : u ∈ d.Γ := (d.mem_Γ u).mpr hufix.symm
    rw [hΓ] at huΓ
    obtain ⟨x, hx⟩ := huΓ
    change x - d.w₀ x = u at hx
    have hvs : v ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl hvr)
    have hpw : Lattice.pair (d.w₀ x) (d.coroot v) = -Lattice.pair x (d.coroot v) := by
      have h1 := hw.pair_coroot hs hvs x
      have hwv : d.w₀ v = -v := neg_eq_iff_eq_neg.mp hvfix
      rw [hwv, signedCoroot_neg hs hvs, signedCoroot_of_mem_roots d hvr, pair_neg] at h1
      omega
    refine ⟨Lattice.pair x (d.coroot v), ?_⟩
    rw [← hx, sub_pair, hpw]
    omega
  obtain ⟨k, hk⟩ := even_pair α β hαr hβr hαfix hβfix
  obtain ⟨l, hl⟩ := even_pair β α hβr hαr hβfix hαfix
  have hb := simple_pair_mul_pair_bounds hs hα hβ hne
  have h4 : 4 * (k * l) = Lattice.pair α (d.coroot β) * Lattice.pair β (d.coroot α) := by
    rw [hk, hl]; ring
  have hkl : k * l = 0 := by omega
  rcases mul_eq_zero.mp hkl with rfl | rfl
  · omega
  · have h0 : Lattice.pair β (d.coroot α) = 0 := by omega
    exact (d.pair_zero_iff hαr hβr).mpr h0

/-- Equivalent formulation of `defect_zero_no_adjacent_fixed` using `d.f = 0`. -/
theorem defect_zero_no_adjacent_fixed_of_f_zero {d : F.Data} (hs : d.Signed) (he : d.Expansion)
    (hw : d.InvolutiveLongest) (hf : d.f = 0)
    {α β : F.P} (hα : α ∈ simpleRoots d.roots) (hβ : β ∈ simpleRoots d.roots)
    (hne : α ≠ β) (hαfix : -d.w₀ α = α) (hβfix : -d.w₀ β = β) :
    Lattice.pair α (d.coroot β) = 0 :=
  defect_zero_no_adjacent_fixed hs (WeylInvolution.of_w₀ hs he hw)
    (hw.orbit_surjective_iff.mp hf).symm hα hβ hne hαfix hβfix

/-- **`smooth_lattice_dichotomy` (`cor:smooth`, L2434–2440)**:
If no positive root `α ∈ d.roots` has both `α` primitive in `P` (not divisible by 2) and
`α^∨` primitive in `Y` (not divisible by 2), then all simple roots are mutually orthogonal
and every simple root has either `α ∈ 2 P` or `α^∨ ∈ 2 Y`. -/
theorem smooth_lattice_dichotomy {d : F.Data} (hs : d.Signed)
    (h : ∀ α ∈ d.roots, ¬((¬ ∃ μ : F.P, α = (2 : ℤ) • μ) ∧ (¬ ∃ y : F.Y, d.coroot α = (2 : ℤ) • y))) :
    (∀ α ∈ simpleRoots d.roots, ∀ β ∈ simpleRoots d.roots, α ≠ β →
      Lattice.pair α (d.coroot β) = 0) ∧
    (∀ α ∈ simpleRoots d.roots, (∃ μ : F.P, α = (2 : ℤ) • μ) ∨ (∃ y : F.Y, d.coroot α = (2 : ℤ) • y)) := by
  have hor : ∀ α ∈ d.roots, (∃ μ : F.P, α = (2 : ℤ) • μ) ∨ (∃ y : F.Y, d.coroot α = (2 : ℤ) • y) := by
    intro α hα
    have := h α hα
    tauto
  refine ⟨?_, fun α hα => hor α (mem_simpleRoots.mp hα).1⟩
  intro α hα β hβ hne
  have hαr := (mem_simpleRoots.mp hα).1
  have hβr := (mem_simpleRoots.mp hβ).1
  have hb := simple_pair_mul_pair_bounds hs hα hβ hne
  -- Helper: if one Cartan entry is divisible by 4, both vanish by `0 ≤ p * q ≤ 3`.
  have no_dvd4 : ∀ {u v : F.P}, u ∈ simpleRoots d.roots → v ∈ simpleRoots d.roots → u ≠ v →
      (4 : ℤ) ∣ Lattice.pair u (d.coroot v) → Lattice.pair u (d.coroot v) = 0 := by
    intro u v hu hv huv ⟨c, hc⟩
    have hbu := simple_pair_mul_pair_bounds hs hu hv huv
    have hprod : 4 * (c * Lattice.pair v (d.coroot u)) =
        Lattice.pair u (d.coroot v) * Lattice.pair v (d.coroot u) := by
      rw [hc]; ring
    have hcz : c * Lattice.pair v (d.coroot u) = 0 := by omega
    rcases mul_eq_zero.mp hcz with rfl | h0
    · omega
    · exact (d.pair_zero_iff (mem_simpleRoots.mp hu).1 (mem_simpleRoots.mp hv).1).mpr h0
  -- Case split on the 2-divisibility dichotomy for α and β:
  rcases hor α hαr with ⟨μα, hμα⟩ | ⟨yα, hyα⟩ <;>
  rcases hor β hβr with ⟨μβ, hμβ⟩ | ⟨yβ, hyβ⟩
  · -- α = 2 μα, β = 2 μβ ⇒ both pairings are even
    have he1 : ∃ k, Lattice.pair α (d.coroot β) = 2 * k :=
      ⟨Lattice.pair μα (d.coroot β), by rw [hμα, smul_pair]⟩
    have he2 : ∃ l, Lattice.pair β (d.coroot α) = 2 * l :=
      ⟨Lattice.pair μβ (d.coroot α), by rw [hμβ, smul_pair]⟩
    obtain ⟨k, hk⟩ := he1; obtain ⟨l, hl⟩ := he2
    have h4 : 4 * (k * l) = Lattice.pair α (d.coroot β) * Lattice.pair β (d.coroot α) := by
      rw [hk, hl]; ring
    have hkl : k * l = 0 := by omega
    rcases mul_eq_zero.mp hkl with rfl | rfl
    · omega
    · exact (d.pair_zero_iff hαr hβr).mpr (by omega)
  · -- α = 2 μα, β^∨ = 2 yβ ⇒ ⟨α, β^∨⟩ = 4 ⟨μα, yβ⟩
    exact no_dvd4 hα hβ hne ⟨Lattice.pair μα yβ, by rw [hμα, hyβ, smul_pair, pair_smul]; ring⟩
  · -- α^∨ = 2 yα, β = 2 μβ ⇒ ⟨β, α^∨⟩ = 4 ⟨μβ, yα⟩
    have h0 := no_dvd4 hβ hα hne.symm
      ⟨Lattice.pair μβ yα, by rw [hμβ, hyα, smul_pair, pair_smul]; ring⟩
    exact (d.pair_zero_iff hαr hβr).mpr h0
  · -- α^∨ = 2 yα, β^∨ = 2 yβ ⇒ both pairings are even
    have he1 : ∃ k, Lattice.pair α (d.coroot β) = 2 * k :=
      ⟨Lattice.pair α yβ, by rw [hyβ, pair_smul]⟩
    have he2 : ∃ l, Lattice.pair β (d.coroot α) = 2 * l :=
      ⟨Lattice.pair β yα, by rw [hyα, pair_smul]⟩
    obtain ⟨k, hk⟩ := he1; obtain ⟨l, hl⟩ := he2
    have h4 : 4 * (k * l) = Lattice.pair α (d.coroot β) * Lattice.pair β (d.coroot α) := by
      rw [hk, hl]; ring
    have hkl : k * l = 0 := by omega
    rcases mul_eq_zero.mp hkl with rfl | rfl
    · omega
    · exact (d.pair_zero_iff hαr hβr).mpr (by omega)

end LatticeObstructions

end
end CharTwo.Extension.WeylInvolutions

