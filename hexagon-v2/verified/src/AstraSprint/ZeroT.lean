import AstraSprint.ZeroShort
import AstraSprint.ZeroBad

/-!
# Extending the complementary part of a weight-zero two-cycle

We decompose the complementary root set `T d` into the `Isolated` planes
(where short `A₂` triangles with vanishing bracket constants can appear)
and the remaining non-isolated part `U`.

* Isolated roots are never `Short₂`, and triangles are all-or-nothing on
  `Isolated`; hence cutting `v` to `Isolated` gives a valid global solution `k₁`.
* On `U`, the indecomposable positive roots `Δ_U` are pairwise obtuse, hence
  `ℤ`-linearly independent, and span `U`. Extending `v` linearly from `Δ_U`
  and setting it to `0` outside `U` gives a global solution `k₂` agreeing with
  `v` on `U ∩ leviRoots d J`.

Combining `k₁ + k₂` proves `extend_T`, and combining `extend_short` with
`extend_T` proves `general_extension`, `general_parabolic`, and `general_firstExt`
for all root systems and all standard parabolics in characteristic two.
-/

namespace CharTwo.AstraSprint.ZeroT
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Extension2C.ParabolicNonzeroWeights
open CharTwo.AstraSprint.ZeroRoots CharTwo.AstraSprint.ZeroTriangles
open CharTwo.AstraSprint.ZeroLengths CharTwo.AstraSprint.ZeroBad
open CharTwo.AstraSprint.Parabolic
open CharTwo.Extension.FixedVectorOrbit (no_three_lengths_chain)
open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
  [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

section Isolated

omit [Algebra.FiniteType K A] in
private theorem length_of_bad_nonorth {p : d.RootGroups} (h : p.RootSpaces) (hd : d.NoDouble)
    {J : Finset F.P} {a b z : F.P} (hbad : Bad d J a b)
    (hz : z ∈ d.signedRoots) (hn : d.metric z a ≠ 0 ∨ d.metric z b ≠ 0) :
    d.metric z z = d.metric a a ∨ d.metric z z = 3 * d.metric a a := by
  have hs := h.support.signed
  obtain ⟨haJ, hbJ, _, hminus, hab, hba⟩ := hbad
  have ha := leviRoots_subset_signedRoots d J haJ
  have hb := leviRoots_subset_signedRoots d J hbJ
  have hap := signedRoot_metric_pos ha
  have hma := metric_pair_signed hs ha b
  have hmb := metric_pair_signed hs hb a
  rw [hba, d.metric_symm b a] at hma
  rw [hab] at hmb
  have hlen : d.metric b b = d.metric a a := by omega
  have hdot : 2 * d.metric a b = -d.metric a a := by omega
  have hminuslen : d.metric (a - b) (a - b) = 3 * d.metric a a := by
    rw [d.metric_sub, metric_sub_right, metric_sub_right, d.metric_symm b a]
    omega
  have hma_ne : d.metric (a - b) a ≠ 0 := by
    rw [d.metric_sub, d.metric_symm b a]
    omega
  have hmb_ne : d.metric (a - b) b ≠ 0 := by
    rw [d.metric_sub]
    omega
  by_cases hzeq : d.metric z z = d.metric a a
  · exact Or.inl hzeq
  · right
    rcases hn with hza | hzb
    · have he := no_three_lengths_chain h hd hminus ha hz hma_ne
        (by rwa [d.metric_symm]) (by omega) hzeq
      omega
    · have he := no_three_lengths_chain h hd hminus hb hz hmb_ne
        (by rwa [d.metric_symm]) (by omega) (by omega)
      omega

omit [Algebra.FiniteType K A] in
/-- Isolated roots are never short of ratio two, hence always lie in `T d`. -/
theorem isolated_not_short {p : d.RootGroups} (h : p.RootSpaces) (hd : d.NoDouble)
    {J : Finset F.P} {x : F.P} (hx : x ∈ d.signedRoots) (hi : Isolated d J x) :
    ¬ Short₂ d x := by
  rintro ⟨y, hy, hylen, hyn⟩
  obtain ⟨a, b, hbad, hnx⟩ := hi
  have ha := leviRoots_subset_signedRoots d J hbad.1
  have hap := signedRoot_metric_pos ha
  have hxlen := length_of_bad_nonorth h hd hbad hx hnx
  obtain ⟨u, v, he⟩ := in_plane h.support.signed hd hbad hx hnx
  have hny : d.metric y a ≠ 0 ∨ d.metric y b ≠ 0 := by
    by_contra! hz
    have hm := congrArg (fun t => d.metric y t) he
    rw [metric_smul_right, metric_add_right, metric_smul_right, metric_smul_right,
      hz.1, hz.2, mul_zero, mul_zero, add_zero] at hm
    omega
  have hyl := length_of_bad_nonorth h hd hbad hy hny
  rcases hxlen with hx1 | hx3 <;> rcases hyl with hy1 | hy3 <;> omega

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- If one vertex of a signed root triangle is isolated, then all three are. -/
theorem isolated_triangle (hs : d.Signed) (hd : d.NoDouble)
    {J : Finset F.P} {a b c : F.P}
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots) (hc : c ∈ d.signedRoots)
    (hsum : a + b + c = 0) (hi : Isolated d J a) :
    Isolated d J b ∧ Isolated d J c := by
  have mzero (x : F.P) : d.metric x 0 = 0 := by
    rw [← zero_smul ℤ (0 : F.P), metric_smul_right, zero_mul]
  have hma : d.metric a a + d.metric a b + d.metric a c = 0 := by
    have hm := congrArg (fun t => d.metric a t) hsum
    rw [metric_add_right, metric_add_right, mzero] at hm
    exact hm
  have hmb : d.metric b a + d.metric b b + d.metric b c = 0 := by
    have hm := congrArg (fun t => d.metric b t) hsum
    rw [metric_add_right, metric_add_right, mzero] at hm
    exact hm
  have hmc : d.metric c a + d.metric c b + d.metric c c = 0 := by
    have hm := congrArg (fun t => d.metric c t) hsum
    rw [metric_add_right, metric_add_right, mzero] at hm
    exact hm
  have hap := signedRoot_metric_pos ha
  have hbp := signedRoot_metric_pos hb
  have hcp := signedRoot_metric_pos hc
  by_cases hab : d.metric a b = 0
  · have hac : d.metric a c ≠ 0 := by omega
    have hic := isolated_adjacent hs hd ha hi hac
    have hcb : d.metric c b ≠ 0 := by
      rw [d.metric_symm b a] at hmb
      rw [d.metric_symm c b]
      omega
    exact ⟨isolated_adjacent hs hd hc hic hcb, hic⟩
  · have hib := isolated_adjacent hs hd ha hi hab
    by_cases hac : d.metric a c = 0
    · have hbc : d.metric b c ≠ 0 := by
        rw [d.metric_symm c a] at hmc
        rw [d.metric_symm c b] at hmc
        omega
      exact ⟨hib, isolated_adjacent hs hd hb hib hbc⟩
    · exact ⟨hib, isolated_adjacent hs hd ha hi hac⟩

open Classical in
private def isoPart (d : F.Data) (J : Finset F.P) (v : F.P → K) (x : F.P) : K :=
  if Isolated d J x then v x else 0

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem isoPart_even (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {v : F.P → K}
    (he : EvenOn (leviRoots d J) v) :
    EvenOn d.signedRoots (isoPart d J v) := by
  classical
  intro x hx
  simp only [isoPart, isolated_neg]
  split_ifs with hi
  · exact he (isolated_levi hs hd hJ hx hi)
  · rfl

private theorem isoPart_triangle {p : d.RootGroups} (h : p.RootSpaces) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {v : F.P → K}
    (hv : Triangle p h (leviRoots d J) v) :
    Triangle p h d.signedRoots (isoPart d J v) := by
  classical
  intro a b c ha hb hc hsum
  by_cases hia : Isolated d J a
  · obtain ⟨hib, hic⟩ := isolated_triangle h.support.signed hd ha hb hc hsum hia
    simp only [isoPart, ite_eq_left hia, ite_eq_left hib, ite_eq_left hic]
    exact hv (isolated_levi h.support hd hJ ha hia) (isolated_levi h.support hd hJ hb hib)
      (isolated_levi h.support hd hJ hc hic) hsum
  · have hnb : ¬ Isolated d J b := fun hib =>
      hia (isolated_triangle h.support.signed hd hb hc ha
        (by rwa [add_comm _ a, ← add_assoc]) hib).2
    have hnc : ¬ Isolated d J c := fun hic =>
      hia (isolated_triangle h.support.signed hd hc ha hb
        (by rwa [add_assoc, add_comm c]) hic).1
    simp only [isoPart, ite_eq_right hia, ite_eq_right hnb, ite_eq_right hnc, zero_mul, add_zero]

end Isolated

section NonIsolated

open Classical in
private def nonIsoT (d : F.Data) (J : Finset F.P) : Finset F.P :=
  (T d).filter fun x => ¬ Isolated d J x

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem mem_nonIsoT {J : Finset F.P} {x : F.P} :
    x ∈ nonIsoT d J ↔ x ∈ T d ∧ ¬ Isolated d J x := by
  classical
  exact Finset.mem_filter

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem nonIsoT_neg {J : Finset F.P} {x : F.P} (hx : x ∈ nonIsoT d J) :
    -x ∈ nonIsoT d J := by
  obtain ⟨hT, hni⟩ := mem_nonIsoT.mp hx
  exact mem_nonIsoT.mpr ⟨T_neg hT, mt isolated_neg.mp hni⟩

private theorem nonIsoT_closed {p : d.RootGroups} (h : p.RootSpaces) (hd : d.NoDouble)
    (J : Finset F.P) : IsClosedRootSet d (nonIsoT d J) := by
  refine ⟨fun x hx => (mem_T.mp (mem_nonIsoT.mp hx).1).1, ?_⟩
  intro a ha b hb hab
  obtain ⟨haT, hna⟩ := mem_nonIsoT.mp ha
  obtain ⟨hbT, _⟩ := mem_nonIsoT.mp hb
  refine mem_nonIsoT.mpr ⟨(T_closed h hd).add_mem a haT b hbT hab, fun hi => hna ?_⟩
  have hc : -(a + b) ∈ d.signedRoots := d.signed_neg hab
  have hic : Isolated d J (-(a + b)) := isolated_neg.mpr hi
  exact (isolated_triangle h.support.signed hd hc (mem_T.mp haT).1 (mem_T.mp hbT).1
    (by abel) hic).1

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem sub_mem_of_metric_pos (hs : d.Signed) (hd : d.NoDouble)
    {a b : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hne : a ≠ b) (hpos : 0 < d.metric a b) :
    a - b ∈ d.signedRoots := by
  have hneg : a ≠ -b := by
    rintro rfl
    rw [d.metric_neg] at hpos
    linarith [signedRoot_metric_pos hb]
  set p := Lattice.pair a (signedCoroot d b)
  set q := Lattice.pair b (signedCoroot d a)
  have hp_eq : p * d.metric b b = 2 * d.metric a b := metric_pair_signed hs hb a
  have hq_eq : q * d.metric a a = 2 * d.metric a b := by
    rw [← d.metric_symm b a]
    exact metric_pair_signed hs ha b
  have hap := signedRoot_metric_pos ha
  have hbp := signedRoot_metric_pos hb
  have hp_pos : 0 < p := by nlinarith
  have hq_pos : 0 < q := by nlinarith
  have hbd : p * q ≤ 3 := (pair_mul_pair_bounds hs hd ha hb hne hneg).2
  have hpq : p = 1 ∨ q = 1 := by
    by_contra! hne1
    have hp2 : 2 ≤ p := by omega
    have hq2 : 2 ≤ q := by omega
    nlinarith
  rcases hpq with hp1 | hq1
  · have hr := signedReflection_mem_signedRoots hs hb ha
    rwa [signedReflection_apply, show Lattice.pair a (signedCoroot d b) = 1 from hp1,
      one_smul] at hr
  · have hr := d.signed_neg (signedReflection_mem_signedRoots hs ha hb)
    rwa [signedReflection_apply, show Lattice.pair b (signedCoroot d a) = 1 from hq1,
      one_smul, neg_sub] at hr

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem coords_unique_of_obtuse (hs : d.RootSupport) {Δ : Finset F.P}
    (hsub : Δ ⊆ d.roots) (hobt : ∀ a ∈ Δ, ∀ b ∈ Δ, a ≠ b → d.metric a b ≤ 0)
    {f g : F.P → ℤ} (heq : ∑ a ∈ Δ, f a • a = ∑ a ∈ Δ, g a • a) :
    ∀ a ∈ Δ, f a = g a := by
  classical
  let c (a : F.P) : ℤ := f a - g a
  have hsum0 : ∑ a ∈ Δ, c a • a = 0 := by
    simp only [c, sub_smul, Finset.sum_sub_distrib, heq, sub_self]
  let P := Δ.filter fun a => 0 < c a
  let Q := Δ.filter fun a => c a < 0
  let v : F.P := ∑ a ∈ P, c a • a
  let w : F.P := ∑ b ∈ Q, (-c b) • b
  have hvw : v = w := by
    apply sub_eq_zero.mp
    have hPQ : Disjoint P Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hsplit : v - w = ∑ a ∈ Δ, c a • a := by
      have hsub_eq : v - w = ∑ a ∈ P, c a • a + ∑ b ∈ Q, c b • b := by
        dsimp only [v, w]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun b _ => by rw [neg_smul, neg_neg]
      rw [hsub_eq, ← Finset.sum_union hPQ]
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) fun a ha hnot => ?_
      rw [Finset.mem_union] at hnot
      push Not at hnot
      have h1 : ¬ 0 < c a := fun hp => hnot.1 (Finset.mem_filter.mpr ⟨ha, hp⟩)
      have h2 : ¬ c a < 0 := fun hn => hnot.2 (Finset.mem_filter.mpr ⟨ha, hn⟩)
      have h0 : c a = 0 := by omega
      rw [h0, zero_smul]
    rw [hsplit, hsum0]
  have hmv : d.metric v v ≤ 0 := by
    conv_lhs => rhs; rw [hvw]
    dsimp only [v, w]
    rw [metric_sum_left]
    refine Finset.sum_nonpos fun a ha => ?_
    rw [metric_sum_right]
    refine Finset.sum_nonpos fun b hb => ?_
    rw [d.metric_smul, metric_smul_right]
    obtain ⟨haΔ, hap⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbΔ, hbn⟩ := Finset.mem_filter.mp hb
    have hne : a ≠ b := fun he => by subst he; omega
    exact mul_nonpos_of_nonneg_of_nonpos hap.le
      (mul_nonpos_of_nonneg_of_nonpos (by omega) (hobt a haΔ b hbΔ hne))
  have hv0 : v = 0 := (metric_eq_zero_iff d v).mp (le_antisymm hmv (d.metric_nonneg v))
  have hw0 : w = 0 := hvw.symm.trans hv0
  have hP0 : ∀ a ∈ P, False := fun a ha => by
    have hh : d.height v = 0 := by rw [hv0, d.height_zero]
    dsimp only [v] at hh
    rw [height, sum_pair] at hh
    have hnn : ∀ b ∈ P, 0 ≤ Lattice.pair (c b • b) d.twiceRho := fun b hb => by
      obtain ⟨hbΔ, hbp⟩ := Finset.mem_filter.mp hb
      rw [smul_pair]
      exact mul_nonneg hbp.le (hs.positive b (hsub hbΔ)).le
    have hpos : 0 < Lattice.pair (c a • a) d.twiceRho := by
      obtain ⟨haΔ, hap⟩ := Finset.mem_filter.mp ha
      rw [smul_pair]
      exact mul_pos hap (hs.positive a (hsub haΔ))
    have hle := Finset.single_le_sum hnn ha
    omega
  have hQ0 : ∀ b ∈ Q, False := fun b hb => by
    have hh : d.height w = 0 := by rw [hw0, d.height_zero]
    dsimp only [w] at hh
    rw [height, sum_pair] at hh
    have hnn : ∀ a ∈ Q, 0 ≤ Lattice.pair ((-c a) • a) d.twiceRho := fun a ha => by
      obtain ⟨haΔ, han⟩ := Finset.mem_filter.mp ha
      rw [smul_pair]
      exact mul_nonneg (by omega) (hs.positive a (hsub haΔ)).le
    have hpos : 0 < Lattice.pair ((-c b) • b) d.twiceRho := by
      obtain ⟨hbΔ, hbn⟩ := Finset.mem_filter.mp hb
      rw [smul_pair]
      exact mul_pos (by omega) (hs.positive b (hsub hbΔ))
    have hle := Finset.single_le_sum hnn hb
    omega
  intro a ha
  by_contra hne
  have hcne : c a ≠ 0 := sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · exact hQ0 a (Finset.mem_filter.mpr ⟨ha, hlt⟩)
  · exact hP0 a (Finset.mem_filter.mpr ⟨ha, hgt⟩)

private theorem nonIsoT_simple_obtuse {p : d.RootGroups} (h : p.RootSpaces) (hd : d.NoDouble)
    (J : Finset F.P) :
    let Upos := (nonIsoT d J).filter (· ∈ d.roots)
    ∀ a ∈ simpleRoots Upos, ∀ b ∈ simpleRoots Upos, a ≠ b → d.metric a b ≤ 0 := by
  classical
  intro Upos a ha b hb hne
  by_contra hgt
  push Not at hgt
  have haUpos := (mem_simpleRoots.mp ha).1
  have hbUpos := (mem_simpleRoots.mp hb).1
  have haU := (Finset.mem_filter.mp haUpos).1
  have hbU := (Finset.mem_filter.mp hbUpos).1
  have hUcl := nonIsoT_closed h hd J
  have hsub_s := sub_mem_of_metric_pos h.support.signed hd (hUcl.subset haU) (hUcl.subset hbU)
    hne hgt
  have hsubU : a - b ∈ nonIsoT d J := by
    rw [sub_eq_add_neg] at hsub_s ⊢
    exact hUcl.add_mem a haU (-b) (nonIsoT_neg hbU) hsub_s
  rcases (d.mem_signedRoots (a - b)).mp hsub_s with hpos | hneg
  · have hmem : a - b ∈ Upos := Finset.mem_filter.mpr ⟨hsubU, hpos⟩
    exact (mem_simpleRoots.mp ha).2 (a - b) hmem b hbUpos (sub_add_cancel a b)
  · have hmem : b - a ∈ Upos := by
      rw [show b - a = -(a - b) by abel]
      exact Finset.mem_filter.mpr ⟨nonIsoT_neg hsubU, hneg⟩
    exact (mem_simpleRoots.mp hb).2 (b - a) hmem a haUpos (sub_add_cancel b a)

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem mem_span_nonIsoT_simple (hs : d.RootSupport) (J : Finset F.P) :
    let Upos := (nonIsoT d J).filter (· ∈ d.roots)
    ∀ x ∈ nonIsoT d J, x ∈ spanRoots (simpleRoots Upos) := by
  classical
  intro Upos
  have hUpos_sub : Upos ⊆ d.roots := fun _ hx => (Finset.mem_filter.mp hx).2
  have pos (x : F.P) (hx : x ∈ Upos) : x ∈ spanRoots (simpleRoots Upos) := by
    have hcl : x ∈ AddSubmonoid.closure (simpleRoots Upos : Set F.P) := by
      rw [← hs.positive.simple_closure hUpos_sub]
      exact AddSubmonoid.subset_closure hx
    obtain ⟨f, hf⟩ := exists_nat_combo_of_mem_closure hcl
    rw [← hf]
    exact Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ (f a : ℤ) (Submodule.subset_span ha)
  intro x hx
  have hxs := (mem_T.mp (mem_nonIsoT.mp hx).1).1
  rcases (d.mem_signedRoots x).mp hxs with hp | hn
  · exact pos x (Finset.mem_filter.mpr ⟨hx, hp⟩)
  · simpa only [neg_neg] using
      Submodule.neg_mem _ (pos (-x) (Finset.mem_filter.mpr ⟨nonIsoT_neg hx, hn⟩))

private theorem extend_nonIsoT {p : d.RootGroups} (h : p.RootSpaces) (hd : d.NoDouble)
    (J : Finset F.P) (v : F.P → K) :
    let Upos := (nonIsoT d J).filter (· ∈ d.roots)
    ∃ k : F.P → K, RootAdditive (nonIsoT d J) k ∧ EvenOn d.signedRoots k ∧
      (∀ a, a ∉ nonIsoT d J → k a = 0) ∧
      (∀ a ∈ simpleRoots Upos, k a = v a) := by
  classical
  intro Upos
  let Δ := simpleRoots Upos
  have hΔ_sub : Δ ⊆ d.roots := fun x hx => (Finset.mem_filter.mp (mem_simpleRoots.mp hx).1).2
  have hΔ_obt := nonIsoT_simple_obtuse h hd J
  let coord (x : F.P) : F.P → ℤ :=
    if hx : x ∈ spanRoots Δ then (exists_int_combo_of_mem_span hx).choose else 0
  have repr (x : F.P) (hx : x ∈ nonIsoT d J) : ∑ a ∈ Δ, coord x a • a = x := by
    have hm : x ∈ spanRoots Δ := mem_span_nonIsoT_simple h.support J x hx
    dsimp only [coord]
    rw [dite_eq_left hm]
    exact (exists_int_combo_of_mem_span hm).choose_spec
  let k (x : F.P) : K :=
    if x ∈ nonIsoT d J then ∑ a ∈ Δ, coord x a • v a else 0
  have hneg_k (x : F.P) (hx : x ∈ nonIsoT d J) : k (-x) = k x := by
    have hnx : -x ∈ nonIsoT d J := nonIsoT_neg hx
    have hrepr : ∑ t ∈ Δ, coord (-x) t • t = ∑ t ∈ Δ, (-coord x t) • t := by
      simp only [neg_smul, Finset.sum_neg_distrib, repr (-x) hnx, repr x hx]
    have hcoord := coords_unique_of_obtuse h.support hΔ_sub hΔ_obt hrepr
    simp only [k, ite_eq_left hx, ite_eq_left hnx]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hcoord t ht, neg_smul, CharTwo.neg_eq]
  refine ⟨k, ⟨fun _ hx => hneg_k _ hx, ?_⟩, ?_, ?_, ?_⟩
  · intro a b ha hb hab
    have hrepr : ∑ t ∈ Δ, coord (a + b) t • t = ∑ t ∈ Δ, (coord a t + coord b t) • t := by
      simp only [add_smul, Finset.sum_add_distrib, repr (a + b) hab, repr a ha, repr b hb]
    have hcoord := coords_unique_of_obtuse h.support hΔ_sub hΔ_obt hrepr
    simp only [k, ite_eq_left ha, ite_eq_left hb, ite_eq_left hab]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht => by rw [hcoord t ht, add_smul]
  · intro x _
    by_cases hxU : x ∈ nonIsoT d J
    · exact hneg_k x hxU
    · have hnxU : -x ∉ nonIsoT d J := fun hnx => hxU (by simpa only [neg_neg] using nonIsoT_neg hnx)
      simp only [k, ite_eq_right hxU, ite_eq_right hnxU]
  · intro a ha
    simp only [k, ite_eq_right ha]
  · intro a ha
    have haU : a ∈ nonIsoT d J := (Finset.mem_filter.mp (mem_simpleRoots.mp ha).1).1
    let e (t : F.P) : ℤ := if t = a then 1 else 0
    have hrepr : ∑ t ∈ Δ, coord a t • t = ∑ t ∈ Δ, e t • t := by
      rw [repr a haU, Finset.sum_eq_single_of_mem a ha]
      · simp [e]
      · intro t _ ht
        simp [e, ht]
    have hcoord := coords_unique_of_obtuse h.support hΔ_sub hΔ_obt hrepr
    simp only [k, ite_eq_left haU]
    rw [Finset.sum_eq_single_of_mem a ha]
    · rw [hcoord a ha]
      simp [e]
    · intro t ht hne
      rw [hcoord t ht]
      simp [e, hne]

private theorem v_additive_on_nonIsoT_levi {p : d.RootGroups} (h : p.RootSpaces)
    (hd : d.NoDouble) {J : Finset F.P} {v : F.P → K}
    (he : EvenOn (leviRoots d J) v) (hv : Triangle p h (leviRoots d J) v) :
    RootAdditive ((nonIsoT d J).filter (· ∈ leviRoots d J)) v := by
  classical
  refine ⟨fun a ha => he (Finset.mem_filter.mp ha).2, ?_⟩
  intro a b ha hb hab
  obtain ⟨haU, haJ⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbU, hbJ⟩ := Finset.mem_filter.mp hb
  obtain ⟨habU, habJ⟩ := Finset.mem_filter.mp hab
  obtain ⟨haT, hna⟩ := mem_nonIsoT.mp haU
  obtain ⟨hbT, _⟩ := mem_nonIsoT.mp hbU
  obtain ⟨habT, _⟩ := mem_nonIsoT.mp habU
  let c := -(a + b)
  have hcT : c ∈ T d := T_neg habT
  have hcJ : c ∈ leviRoots d J := levi_neg d J habJ
  have ha' := (mem_T.mp haT).1
  have hb' := (mem_T.mp hbT).1
  have hc' := (mem_T.mp hcT).1
  have hsum : a + b + c = 0 := add_neg_cancel (a + b)
  have hsum' : b + c + a = 0 := by rwa [add_comm _ a, ← add_assoc]
  have hsum'' : c + a + b = 0 := by rwa [add_assoc, add_comm c]
  have hpab := T_not_perp h hd haT hb' hc' hsum
  have hpbc := T_not_perp h hd hbT hc' ha' hsum'
  have hpca := T_not_perp h hd hcT ha' hb' hsum''
  obtain ⟨h1, h2⟩ := bracket_not_perp p h hd ha' hb' hc' hsum hpab hpbc hpca
  have hne : bracketCoeff p h a b ≠ 0 := fun hz =>
    hna (isolated_of_zero h hd haT hbT hcT haJ hbJ hsum hz)
  have htri := hv haJ hbJ hcJ hsum
  rw [← h2, ← h1, ← add_mul, ← add_mul] at htri
  have h0 := (mul_eq_zero.mp htri).resolve_right hne
  have hvc : v c = v (a + b) := he habJ
  rw [hvc] at h0
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right h0

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem nonIsoT_levi_simple_subset (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) :
    let Upos := (nonIsoT d J).filter (· ∈ d.roots)
    let ULpos := (nonIsoT d J).filter (· ∈ subsystem d J)
    simpleRoots ULpos ⊆ simpleRoots Upos := by
  classical
  intro Upos ULpos x hx
  obtain ⟨hxUL, hxind⟩ := mem_simpleRoots.mp hx
  obtain ⟨hxU, hxsub⟩ := Finset.mem_filter.mp hxUL
  refine mem_simpleRoots.mpr ⟨Finset.mem_filter.mpr ⟨hxU, subsystem_subset d J hxsub⟩, ?_⟩
  intro b hb c hc hbc
  obtain ⟨hbU, hbr⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcU, hcr⟩ := Finset.mem_filter.mp hc
  have hpx : Lattice.pair x (leviCochar d J) = 0 :=
    pair_leviCochar_eq_zero_of_subsystem hs hd hJ hxsub
  have hnonneg (r : F.P) (hr : r ∈ d.roots) : 0 ≤ Lattice.pair r (leviCochar d J) := by
    by_cases hrs : r ∈ subsystem d J
    · rw [pair_leviCochar_eq_zero_of_subsystem hs hd hJ hrs]
    · exact (pair_leviCochar_pos_of_sdiff hs hd hJ (Finset.mem_sdiff.mpr ⟨hr, hrs⟩)).le
  have hsum_pair : Lattice.pair b (leviCochar d J) + Lattice.pair c (leviCochar d J) = 0 := by
    rw [← add_pair, hbc, hpx]
  have hpb0 : Lattice.pair b (leviCochar d J) = 0 := by
    linarith [hnonneg b hbr, hnonneg c hcr]
  have hpc0 : Lattice.pair c (leviCochar d J) = 0 := by
    linarith [hnonneg b hbr, hnonneg c hcr]
  have hbsub : b ∈ subsystem d J := by
    by_contra hnot
    have hp := pair_leviCochar_pos_of_sdiff hs hd hJ (Finset.mem_sdiff.mpr ⟨hbr, hnot⟩)
    omega
  have hcsub : c ∈ subsystem d J := by
    by_contra hnot
    have hp := pair_leviCochar_pos_of_sdiff hs hd hJ (Finset.mem_sdiff.mpr ⟨hcr, hnot⟩)
    omega
  exact hxind b (Finset.mem_filter.mpr ⟨hbU, hbsub⟩) c (Finset.mem_filter.mpr ⟨hcU, hcsub⟩) hbc

private theorem eq_on_nonIsoT_levi {p : d.RootGroups} (h : p.RootSpaces) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {v k : F.P → K}
    (he : EvenOn (leviRoots d J) v) (hv : Triangle p h (leviRoots d J) v)
    (hk : RootAdditive (nonIsoT d J) k)
    (hsimple : ∀ a ∈ simpleRoots ((nonIsoT d J).filter (· ∈ d.roots)), k a = v a) :
    ∀ a ∈ nonIsoT d J, a ∈ leviRoots d J → k a = v a := by
  classical
  let ULpos := (nonIsoT d J).filter (· ∈ subsystem d J)
  have hvadd := v_additive_on_nonIsoT_levi h hd he hv
  have hsub_simple := nonIsoT_levi_simple_subset h.support hd hJ
  have pos (n : ℕ) (x : F.P) (hx : x ∈ ULpos) (hn : d.height x ≤ n) : k x = v x := by
    induction n generalizing x with
    | zero =>
      have := h.support.positive x (subsystem_subset d J (Finset.mem_filter.mp hx).2)
      omega
    | succ n ih =>
      by_cases hind : ∀ b ∈ ULpos, ∀ c ∈ ULpos, b + c ≠ x
      · exact hsimple x (hsub_simple (mem_simpleRoots.mpr ⟨hx, hind⟩))
      push Not at hind
      obtain ⟨b, hb, c, hc, rfl⟩ := hind
      obtain ⟨hbU, hbsub⟩ := Finset.mem_filter.mp hb
      obtain ⟨hcU, hcsub⟩ := Finset.mem_filter.mp hc
      obtain ⟨hbcU, hbcsub⟩ := Finset.mem_filter.mp hx
      have := h.support.positive b (subsystem_subset d J hbsub)
      have := h.support.positive c (subsystem_subset d J hcsub)
      rw [d.height_add] at hn
      have hbL : b ∈ (nonIsoT d J).filter (· ∈ leviRoots d J) :=
        Finset.mem_filter.mpr ⟨hbU, (mem_leviRoots d).mpr (Or.inl hbsub)⟩
      have hcL : c ∈ (nonIsoT d J).filter (· ∈ leviRoots d J) :=
        Finset.mem_filter.mpr ⟨hcU, (mem_leviRoots d).mpr (Or.inl hcsub)⟩
      have hbcL : b + c ∈ (nonIsoT d J).filter (· ∈ leviRoots d J) :=
        Finset.mem_filter.mpr ⟨hbcU, (mem_leviRoots d).mpr (Or.inl hbcsub)⟩
      rw [hk.2 hbU hcU hbcU, hvadd.2 hbL hcL hbcL, ih b hb (by omega), ih c hc (by omega)]
  intro a haU haJ
  rcases (mem_leviRoots d).mp haJ with hp | hn
  · exact pos (d.height a).toNat a (Finset.mem_filter.mpr ⟨haU, hp⟩) (by omega)
  · rw [← hk.1 haU, ← he haJ]
    exact pos (d.height (-a)).toNat (-a)
      (Finset.mem_filter.mpr ⟨nonIsoT_neg haU, hn⟩) (by omega)

private theorem triangle_of_nonIsoT {p : d.RootGroups} (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble) {J : Finset F.P} {k : F.P → K}
    (hk : RootAdditive (nonIsoT d J) k) (hzero : ∀ a, a ∉ nonIsoT d J → k a = 0) :
    Triangle p h d.signedRoots k := by
  have perp {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
      (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0)
      (hp : Lattice.pair a (signedCoroot d b) = 0) :
      k a * bracketCoeff p h b c + k b * bracketCoeff p h c a + k c * bracketCoeff p h a b = 0 := by
    have h0 := (bracket_perp p h ht hd ha hb hc hsum hp).1
    obtain ⟨hsa, hsb, _⟩ := perp_types h hd ha hb hc hsum hp
    have hka : k a = 0 := hzero a fun haU => (mem_T.mp (mem_nonIsoT.mp haU).1).2 hsa
    have hkb : k b = 0 := hzero b fun hbU => (mem_T.mp (mem_nonIsoT.mp hbU).1).2 hsb
    rw [hka, hkb, h0, zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  intro a b c ha hb hc hsum
  by_cases hia : Isolated d J a
  · obtain ⟨hib, hic⟩ := isolated_triangle h.support.signed hd ha hb hc hsum hia
    have hka : k a = 0 := hzero a fun haU => (mem_nonIsoT.mp haU).2 hia
    have hkb : k b = 0 := hzero b fun hbU => (mem_nonIsoT.mp hbU).2 hib
    have hkc : k c = 0 := hzero c fun hcU => (mem_nonIsoT.mp hcU).2 hic
    rw [hka, hkb, hkc, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  have hnb : ¬ Isolated d J b := fun hib =>
    hia (isolated_triangle h.support.signed hd hb hc ha
      (by rwa [add_comm _ a, ← add_assoc]) hib).2
  have hnc : ¬ Isolated d J c := fun hic =>
    hia (isolated_triangle h.support.signed hd hc ha hb
      (by rwa [add_assoc, add_comm c]) hic).1
  by_cases hab : Lattice.pair a (signedCoroot d b) = 0
  · exact perp ha hb hc hsum hab
  by_cases hbc : Lattice.pair b (signedCoroot d c) = 0
  · rw [add_assoc, add_comm]
    exact perp hb hc ha (by rwa [add_comm _ a, ← add_assoc]) hbc
  by_cases hca : Lattice.pair c (signedCoroot d a) = 0
  · rw [add_comm _ (k c * _), ← add_assoc]
    exact perp hc ha hb (by rwa [add_assoc, add_comm c]) hca
  rcases not_perp_types h hd ha hb hc hsum hab hbc hca with ⟨sa, sb, sc⟩ | ⟨ta, tb, tc⟩
  · have hka : k a = 0 := hzero a fun haU => (mem_T.mp (mem_nonIsoT.mp haU).1).2 sa
    have hkb : k b = 0 := hzero b fun hbU => (mem_T.mp (mem_nonIsoT.mp hbU).1).2 sb
    have hkc : k c = 0 := hzero c fun hcU => (mem_T.mp (mem_nonIsoT.mp hcU).1).2 sc
    rw [hka, hkb, hkc, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  · have haU : a ∈ nonIsoT d J := mem_nonIsoT.mpr ⟨ta, hia⟩
    have hbU : b ∈ nonIsoT d J := mem_nonIsoT.mpr ⟨tb, hnb⟩
    have hcU : c ∈ nonIsoT d J := mem_nonIsoT.mpr ⟨tc, hnc⟩
    have he : a + b = -c := eq_neg_of_add_eq_zero_left hsum
    have hadd : k a + k b = k c := by
      rw [← hk.2 haU hbU (by rw [he]; exact nonIsoT_neg hcU), he, hk.1 hcU]
    obtain ⟨h1, h2⟩ := bracket_not_perp p h hd ha hb hc hsum hab hbc hca
    rw [← h2, ← h1, ← add_mul, hadd, twice K]

end NonIsolated

section Main

/-- Extend the complementary part of a weight-zero two-cycle from any standard Levi
to the entire root system, vanishing on all short roots of length ratio two. -/
theorem extend_T (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {v : F.P → K}
    (he : EvenOn (leviRoots d J) v) (hv : Triangle p h (leviRoots d J) v) :
    ∃ k : F.P → K, EvenOn d.signedRoots k ∧ Triangle p h d.signedRoots k ∧
      (∀ a ∈ d.signedRoots, Short₂ d a → k a = 0) ∧
      (∀ a ∈ leviRoots d J, a ∈ T d → k a = v a) := by
  classical
  let k₁ := isoPart d J v
  obtain ⟨k₂, hk₂add, hk₂even, hk₂zero, hk₂simple⟩ := extend_nonIsoT h hd J v
  have hk₁even := isoPart_even h.support hd hJ he
  have hk₁tri := isoPart_triangle h hd hJ hv
  have hk₂tri := triangle_of_nonIsoT h ht hd hk₂add hk₂zero
  have hk₂eq := eq_on_nonIsoT_levi h hd hJ he hv hk₂add hk₂simple
  refine ⟨fun a => k₁ a + k₂ a, ?_, ?_, ?_, ?_⟩
  · intro a ha
    dsimp only [k₁]
    rw [hk₁even ha, hk₂even ha]
  · intro a b c ha hb hc hsum
    have h1 := hk₁tri ha hb hc hsum
    have h2 := hk₂tri ha hb hc hsum
    linear_combination h1 + h2
  · intro a ha hs
    dsimp only
    have hni : ¬ Isolated d J a := fun hi => isolated_not_short h hd ha hi hs
    have hk1 : k₁ a = 0 := ite_eq_right hni
    have hk2 : k₂ a = 0 := hk₂zero a fun haU => (mem_T.mp (mem_nonIsoT.mp haU).1).2 hs
    rw [hk1, hk2, add_zero]
  · intro a haJ haT
    dsimp only
    by_cases hi : Isolated d J a
    · have hk1 : k₁ a = v a := ite_eq_left hi
      have hk2 : k₂ a = 0 := hk₂zero a fun haU => (mem_nonIsoT.mp haU).2 hi
      rw [hk1, hk2, add_zero]
    · have hk1 : k₁ a = 0 := ite_eq_right hi
      have haU : a ∈ nonIsoT d J := mem_nonIsoT.mpr ⟨haT, hi⟩
      rw [hk1, zero_add, hk₂eq a haU haJ]

/-- Every standard Levi subsystem in every root system admits weight-zero
triangle extension in characteristic two (no `SimplyLaced` hypothesis). -/
theorem general_extension (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hd : d.NoDouble) {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) :
    TriangleExtension p h (leviRoots d J) := by
  intro v he hv
  obtain ⟨kS, hkSe, hkSt, hkST, hkSeq⟩ := extend_short p h ht hd hJ he hv
  obtain ⟨kT, hkTe, hkTt, hkTS, hkTeq⟩ := extend_T p h ht hd hJ he hv
  refine ⟨fun a => kS a + kT a, ?_, ?_, ?_⟩
  · intro a ha
    dsimp only
    rw [hkSe ha, hkTe ha]
  · intro a b c ha hb hc hsum
    have h1 := hkSt ha hb hc hsum
    have h2 := hkTt ha hb hc hsum
    linear_combination h1 + h2
  · intro a haJ
    dsimp only
    have ha := leviRoots_subset_signedRoots d J haJ
    by_cases hs : Short₂ d a
    · rw [hkSeq a haJ hs, hkTS a ha hs, add_zero]
    · have haT : a ∈ T d := mem_T.mpr ⟨ha, hs⟩
      rw [hkST a haT, hkTeq a haJ haT, zero_add]

/-- Parabolic restriction on `subD` is surjective in every degree `q ≤ 2`,
for all reductive root systems and all standard parabolics `J ⊆ Δ`. -/
theorem general_parabolic (red : G.Reductive) (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) :
    let Φ := signedRoots_isClosedRootSet d
    let P := parabolicRoots_isClosedRootSet h.support hd hJ
    ∀ q ≤ 2, ∀ y ∈ (subD p h ht P).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
      ∃ x ∈ (subD p h ht Φ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K q),
        resH p h ht P Φ P.subset x = y :=
  parabolic_of_extension red p h ht hd hJ (general_extension p h ht hd hJ)

/-- Parabolic restriction `ι.pullExt` on `FirstExtq q` is surjective in every
degree `q ≤ 2`, for all reductive root systems and all standard parabolics `J ⊆ Δ`,
requiring only a subgroup embedding `ι : P.Hom G` whose tangent image is the
parabolic subalgebra `subLie p (parabolicRoots d J)`. -/
theorem general_firstExt {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} (ι : P.Hom G)
    (red : G.Reductive) (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    (hinj : Function.Injective ι.tangent)
    (hrange : LinearMap.range ι.tangent = subLie p (parabolicRoots_isClosedRootSet h.support hd hJ).subset) :
    ∀ q ≤ 2, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι.pullExt x = y :=
  firstExt_of_extension ι red p h ht hd hJ hinj hrange (general_extension p h ht hd hJ)

end Main

end
end CharTwo.AstraSprint.ZeroT
