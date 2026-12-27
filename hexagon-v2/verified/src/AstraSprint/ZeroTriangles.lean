import AstraSprint.ZeroRoots
import Extension.FixedVectorOrbit

/-!
# Opposite-pair coefficients in root triangles

In characteristic two, Jacobi controls the constants in every triangle
with no perpendicular pair. A perpendicular pair requires a group-level
argument when a short coroot tangent vanishes. Conjugating the second
divided power on opposite root vectors by a reflection detects both
scales, including in this inseparable case.
-/

namespace CharTwo.AstraSprint.ZeroTriangles
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions hiding rootVec rootVec_of_pos rootVec_of_neg rootVec_ne rootVec_weight
open CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Extension2C.ParabolicNonzeroWeights
open CharTwo.Extension.FixedVector (parameter_expansion_exact)
open CharTwo.Extension.FixedVectorOrbit (root_plus_term_two_minus parameter_term_smul)
open CharTwo.Extension.Rigidity Polynomial

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
  [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

section RankOne

omit [Algebra.FiniteType K A] in
private theorem conjugate_vector {a b : F.P} (x : F.Parameter a) (y : F.Parameter b)
    (g : G.Point K) (k : K) (hconj : ∀ t : K, g * x.u t * g⁻¹ = y.u (k * t)) :
    localAd g x.vector = k • y.vector := by
  apply Subtype.ext
  apply Dual.ext
  intro f
  rw [localAd, Hom.tangent_apply, Parameter.vector_apply]
  change (x.path.eval ((conjugate g⁻¹).pull f)).coeff 1 = k * y.vector.val.lin f
  have he : x.path.eval ((conjugate g⁻¹).pull f) = (y.path.eval f).comp (C k * X) := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval, eval_comp, eval_mul, eval_C, eval_X,
      ← Point.specializeAt_eval, x.path_at, y.path_at, localAd_pull, hconj t]
  rw [he, Arc.coeff_one_comp_mul, Parameter.vector_apply]

omit [Algebra.FiniteType K A] in
private theorem conjugate_term {a b : F.P} (x : F.Parameter a) (y : F.Parameter b)
    (g : G.Point K) (k : K) (hconj : ∀ t : K, g * x.u t * g⁻¹ = y.u (k * t))
    (v : G.lie) (n : ℕ) :
    localAd g (x.term v n) = k ^ n • y.term (localAd g v) n := by
  apply Subtype.ext
  apply Dual.ext
  intro f
  change (x.term v n).val.lin ((conjugate g⁻¹).pull f) =
    k ^ n * (y.term (localAd g v) n).val.lin f
  rw [x.term_apply, y.term_apply, ← Arc.coeff_comp_mul]
  apply congrArg (fun p : K[X] => p.coeff n)
  apply Polynomial.funext
  intro t
  rw [eval_comp, eval_mul, eval_C, eval_X, x.series_eval, y.series_eval]
  change (localAd g (localAd (x.u t) v)).val.lin f =
    (localAd (y.u (k * t)) (localAd g v)).val.lin f
  rw [← localAd_mul, ← localAd_mul, ← hconj t, inv_mul_cancel_right]

omit [Algebra.FiniteType K A] in
private theorem rootVec_congr (p : d.RootGroups) {a b : F.P} (ha : a ∈ d.signedRoots)
    (hb : b ∈ d.signedRoots) (e : a = b) : rootVec p a ha = rootVec p b hb := by
  subst b
  rfl

/-- The rank-one second divided power recovers the root vector itself
from its opposite. This does not require a nonzero coroot tangent. -/
private theorem opposite_term (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble) {a : F.P} (ha : a ∈ d.signedRoots) :
    ∃ x : F.Parameter (-a), x.vector = rootVec p a ha ∧
      x.term (rootVec p (-a) (d.signed_neg ha)) 2 = rootVec p a ha := by
  rcases (d.mem_signedRoots a).mp ha with hp | hn
  · refine ⟨(p.root a hp).minus, (rootVec_of_pos p hp).symm, ?_⟩
    rw [rootVec_of_pos p hp, rootVec_of_neg p h hp]
    exact (root_plus_term_two_minus h.support hd (h.rank ht) (p.root a hp) hp).2
  · have he : rootVec p a ha = (p.root (-a) hn).plus.vector :=
      (rootVec_congr p ha (d.signed_neg (d.signed_neg ha)) (neg_neg a).symm).trans
        (rootVec_of_neg p h hn)
    refine ⟨(p.root (-a) hn).plus, he.symm, ?_⟩
    rw [he, rootVec_of_pos p hn]
    exact (root_plus_term_two_minus h.support hd (h.rank ht) (p.root (-a) hn) hn).1

/-- Involutive representatives preserve the pairing between opposite
parameter vectors. The proof uses the second divided power, so it also
works if the characteristic divides a coroot in the cocharacter lattice. -/
theorem opposite_scales (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {a b : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    {g : G.Point K} {w : Module.End ℤ F.P} (hg : g * g = 1)
    (hw : F.Implements g w) (hab : w (-a) = b) {k l : K}
    (hk : localAd g (rootVec p a ha) = k • rootVec p (-b) (d.signed_neg hb))
    (hl : localAd g (rootVec p b hb) = l • rootVec p (-a) (d.signed_neg ha)) :
    k = l := by
  obtain ⟨x,hx,hx2⟩ := opposite_term p h ht hd ha
  obtain ⟨y,hy,hy2⟩ := opposite_term p h ht hd (d.signed_neg hb)
  have hy' : y.term (rootVec p b hb) 2 = rootVec p (-b) (d.signed_neg hb) := by
    rwa [rootVec_congr p _ hb (neg_neg b)] at hy2
  let x' := Parameter.conjBy x g w hw hg (hab.trans (neg_neg b).symm)
  have hyne : y.vector ≠ 0 := by rw [hy]; exact rootVec_ne p h _
  obtain ⟨t,ht'⟩ := Parameter.unique_up_to_scale h.support hd (h.rank ht)
    (d.signed_neg (d.signed_neg hb)) x' y hyne
  have hconj : ∀ s : K, g * x.u s * g⁻¹ = y.u (t * s) := by
    intro s
    rw [inv_eq_of_mul_eq_one_right hg]
    exact ht' s
  have he := conjugate_vector x y g t hconj
  rw [hx, hy, hk] at he
  have hkt : k = t := smul_left_injective K (rootVec_ne p h _) he
  subst t
  have h2 := conjugate_term x y g k hconj (localAd g (rootVec p b hb)) 2
  rw [← localAd_mul, hg, localAd_one, hy', hl, parameter_term_smul, hx2,
    map_smul, hk, smul_smul] at h2
  have hkk : l * k = k ^ 2 := smul_left_injective K (rootVec_ne p h _) h2
  have hkn : k ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hk
    exact ((localAdEquiv g).map_ne_zero_iff.mpr (rootVec_ne p h ha)) hk
  rw [pow_two] at hkk
  exact (mul_right_cancel₀ hkn hkk).symm

omit [Algebra.FiniteType K A] in
/-- Rank-one parameters presenting the reflection in either orientation. -/
private theorem reflection_data (p : d.RootGroups) (h : p.RootSpaces)
    {c : F.P} (hc : c ∈ d.signedRoots) :
    ∃ (g : G.Point K) (x : F.Parameter (-c)) (r : F.P) (y : F.Parameter r),
      r = c ∧ x.vector = rootVec p c hc ∧ g * g = 1 ∧
      F.Implements g (signedReflection d c) ∧ g = x.u 1 * y.u 1 * x.u 1 := by
  rcases (d.mem_signedRoots c).mp hc with hp | hn
  · let z := p.root c hp
    refine ⟨z.n, z.minus, c, z.plus, rfl, (rootVec_of_pos p hp).symm, Root.n_sq z, ?_, ?_⟩
    · rw [signedReflection_eq_rootReflection d hp]
      exact z.implements
    · exact (Root.q_one z).symm.trans (Root.q_symm z hp 1)
  · let z := p.root (-c) hn
    have he : rootVec p c hc = z.plus.vector :=
      (rootVec_congr p hc (d.signed_neg (d.signed_neg hc)) (neg_neg c).symm).trans
        (rootVec_of_neg p h hn)
    refine ⟨z.n, z.plus, - -c, z.minus, neg_neg c, he.symm, Root.n_sq z, ?_, z.representative⟩
    rw [signedReflection_eq_rootReflection_neg h.support.signed hn]
    exact z.implements

end RankOne

section Perpendicular

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem perp_pair (hs : d.Signed) {a b c : F.P}
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots) (hc : c ∈ d.signedRoots)
    (hsum : a + b + c = 0) (hp : Lattice.pair a (signedCoroot d b) = 0) :
    Lattice.pair c (signedCoroot d a) = -2 ∧ Lattice.pair a (signedCoroot d c) = -1 := by
  have hba := (pair_zero_iff_signed hs ha hb).mp hp
  have hca : Lattice.pair c (signedCoroot d a) = -2 := by
    have hh := congrArg (fun x => Lattice.pair x (signedCoroot d a)) hsum
    rw [add_pair, add_pair, pair_signedCoroot_self hs ha, hba, zero_pair] at hh
    omega
  have hcb : Lattice.pair c (signedCoroot d b) = -2 := by
    have hh := congrArg (fun x => Lattice.pair x (signedCoroot d b)) hsum
    rw [add_pair, add_pair, pair_signedCoroot_self hs hb, hp, zero_pair] at hh
    omega
  have hap : Lattice.pair a (signedCoroot d c) < 0 := by
    have hca' := metric_pair_signed hs ha c
    have hac' := metric_pair_signed hs hc a
    rw [hca, d.metric_symm c a] at hca'
    nlinarith [signedRoot_metric_pos ha, signedRoot_metric_pos hc]
  have hbp : Lattice.pair b (signedCoroot d c) < 0 := by
    have hcb' := metric_pair_signed hs hb c
    have hbc' := metric_pair_signed hs hc b
    rw [hcb, d.metric_symm c b] at hcb'
    nlinarith [signedRoot_metric_pos hb, signedRoot_metric_pos hc]
  have hh := congrArg (fun x => Lattice.pair x (signedCoroot d c)) hsum
  rw [add_pair, add_pair, pair_signedCoroot_self hs hc, zero_pair] at hh
  exact ⟨hca, by omega⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem outside (h : d.RootSupport) (hd : d.NoDouble) {a u : F.P}
    (ha : a ∈ d.signedRoots) {v : G.lie} (hv : F.T.Weight u v)
    (hp : Lattice.pair u (signedCoroot d a) < -3 ∨ 3 < Lattice.pair u (signedCoroot d a)) :
    v = 0 := by
  by_contra hn
  have hu : u ≠ 0 := by
    intro he
    rw [he, zero_pair] at hp
    omega
  have hr := (d.mem_signedRoots u).mpr (h _ hu _ hn hv)
  have := abs_pair_le_three h.signed hd hr ha
  omega

/-- In a perpendicular triangle, the long-root reflection acts on a
short-root vector by the bracket with the long-root vector. -/
private theorem reflect_short (p : d.RootGroups) (h : p.RootSpaces) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0)
    (hp : Lattice.pair a (signedCoroot d b) = 0)
    {g : G.Point K} (x : F.Parameter (-c)) (y : F.Parameter c)
    (hx : x.vector = rootVec p c hc) (hw : F.Implements g (signedReflection d c))
    (hg : g = x.u 1 * y.u 1 * x.u 1) :
    localAd g (rootVec p a ha) = bracketCoeff p h a c • rootVec p (-b) (d.signed_neg hb) := by
  have hs := h.support.signed
  have hba := (pair_zero_iff_signed hs ha hb).mp hp
  obtain ⟨hca, hac⟩ := perp_pair hs ha hb hc hsum hp
  obtain ⟨hcb, hbc⟩ := perp_pair hs hb ha hc (by rwa [add_comm b a]) hba
  have hxhi (n : ℕ) (hn : 1 < n) : x.term (rootVec p a ha) n = 0 := by
    apply outside h.support hd hb (x.term_weight (rootVec_weight p ha) n)
    rw [add_pair, smul_pair, neg_pair, neg_pair, hp, hcb]
    omega
  have hyfix : localAd (y.u 1) (rootVec p a ha) = rootVec p a ha := by
    apply y.fixed_of_terms
    intro n hn
    apply outside h.support hd ha (y.term_weight (rootVec_weight p ha) n)
    rw [add_pair, smul_pair, neg_pair, pair_signedCoroot_self hs ha, hca]
    omega
  have hfix : localAd g (localAd (x.u 1) (rootVec p a ha)) =
      localAd (x.u 1) (rootVec p a ha) := by
    rw [← localAd_mul, hg, mul_assoc, ← x.add, CharTwo.add_self_eq_zero, x.zero, mul_one,
      localAd_mul, hyfix]
  have he : a + c = -b := eq_neg_of_add_eq_zero_left (by rwa [add_right_comm])
  have hm : a + c ∈ d.signedRoots := by rw [he]; exact d.signed_neg hb
  have hxact : localAd (x.u 1) (rootVec p a ha) =
      rootVec p a ha + bracketCoeff p h a c • rootVec p (-b) (d.signed_neg hb) := by
    rw [parameter_expansion_exact x _ 1 hxhi 1, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, one_smul, pow_one, one_smul, x.term_zero, x.term_one, hx,
      ad_rootVec_eq_bracketCoeff p h ha hc hm, rootVec_congr p hm (d.signed_neg hb) he]
  have hwa := hw.adjoint (rootVec_weight p ha)
  have hwb := hw.adjoint (rootVec_weight p (d.signed_neg hb))
  have hr : signedReflection d c (-a) = b := by
    rw [signedReflection_apply, neg_pair, hac, neg_neg, one_smul, ← neg_add', he, neg_neg]
  rw [hr] at hwa
  have hr' : signedReflection d c b = -a := by rw [← hr, signedReflection_involutive hs hc]
  rw [neg_neg, hr'] at hwb
  have hne : b ≠ -a := by
    intro he'
    rw [he', neg_pair, pair_signedCoroot_self hs ha] at hba
    omega
  have hwp := rootVec_weight p (d.signed_neg hb)
  rw [neg_neg] at hwp
  have heq := congrArg (d.weightProj b) hfix
  rw [hxact, map_add, map_smul, map_add, map_add, map_smul, map_smul,
    d.weightProj_same hwa, d.weightProj_other hne hwb, d.weightProj_other hne (rootVec_weight p ha),
    d.weightProj_same hwp, smul_zero, add_zero, zero_add] at heq
  exact heq

/-- In a perpendicular root triangle, the two surviving coefficients
coincide for arbitrary rank-one parameter data. -/
theorem bracket_perp (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0)
    (hp : Lattice.pair a (signedCoroot d b) = 0) :
    bracketCoeff p h a b = 0 ∧ bracketCoeff p h b c = bracketCoeff p h c a ∧
      bracketCoeff p h b c ≠ 0 := by
  have hab : a + b = -c := eq_neg_of_add_eq_zero_left hsum
  have habs : a + b ∈ d.signedRoots := by rw [hab]; exact d.signed_neg hc
  refine ⟨bracketCoeff_eq_zero_of_perp_sum_mem p h hd ha hb habs hp, ?_⟩
  obtain ⟨g, x, r, y, hr0, hx, hg, hw, hrep⟩ := reflection_data p h hc
  subst r
  have hba := (pair_zero_iff_signed h.support.signed ha hb).mp hp
  have h1 := reflect_short p h hd ha hb hc hsum hp x y hx hw hrep
  have h2 := reflect_short p h hd hb ha hc (by rwa [add_comm b a]) hba x y hx hw hrep
  have hac := (perp_pair h.support.signed ha hb hc hsum hp).2
  have he : a + c = -b := eq_neg_of_add_eq_zero_left (by rwa [add_right_comm])
  have hr : signedReflection d c (-a) = b := by
    rw [signedReflection_apply, neg_pair, hac, neg_neg, one_smul, ← neg_add', he, neg_neg]
  constructor
  · rw [bracketCoeff_symm p h c a]
    exact (opposite_scales p h ht hd ha hb hg hw hr h1 h2).symm
  · intro h0
    rw [h0, zero_smul] at h2
    exact ((localAdEquiv g).map_ne_zero_iff.mpr (rootVec_ne p h hb)) h2

end Perpendicular

section Odd

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem odd_of_not_perp (hs : d.Signed) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0)
    (hab : Lattice.pair a (signedCoroot d b) ≠ 0)
    (hbc : Lattice.pair b (signedCoroot d c) ≠ 0) :
    Odd (Lattice.pair a (signedCoroot d b)) := by
  have hcb := mt (pair_zero_iff_signed hs hc hb).mp hbc
  have h1 := abs_pair_le_three hs hd ha hb
  have h2 := abs_pair_le_three hs hd hc hb
  have h3 := congrArg (fun u => Lattice.pair u (signedCoroot d b)) hsum
  rw [add_pair, add_pair, pair_signedCoroot_self hs hb, zero_pair] at h3
  exact ⟨(Lattice.pair a (signedCoroot d b)) / 2, by omega⟩

private theorem nested (p : d.RootGroups) (h : p.RootSpaces)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (heq : b + c = -a) :
    G.model.ad (rootVec p a ha) (G.model.ad (rootVec p b hb) (rootVec p c hc)) =
      bracketCoeff p h b c • signedCorootTangent p a ha := by
  have hsum : b + c ∈ d.signedRoots := heq.symm ▸ d.signed_neg ha
  rw [ad_rootVec_eq_bracketCoeff p h hb hc hsum, map_smul,
    rootVec_congr p hsum (d.signed_neg ha) heq, ad_rootVec_neg p h ha]

private theorem rotate_of_odd (p : d.RootGroups) (h : p.RootSpaces)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0)
    (hba : Odd (Lattice.pair b (signedCoroot d a)))
    (hbc : Odd (Lattice.pair b (signedCoroot d c))) :
    bracketCoeff p h a b = bracketCoeff p h b c := by
  have hab : a + b = -c := eq_neg_of_add_eq_zero_left hsum
  have hbc' : b + c = -a := eq_neg_of_add_eq_zero_right (by rwa [← add_assoc])
  have hac : a + c = -b := eq_neg_of_add_eq_zero_left (by rwa [add_right_comm])
  have hjac := G.model.ad_ad (rootVec p a ha) (rootVec p b hb) (rootVec p c hc)
  rw [G.model.ad_symm (G.model.ad _ _), nested p h ha hb hc hbc',
    nested p h hc ha hb hab, nested p h hb ha hc hac] at hjac
  have hact := congrArg (G.model.ad (rootVec p b hb)) hjac
  have cast_odd {r : F.P} (ho : Odd (Lattice.pair b (signedCoroot d r))) :
      (Lattice.pair (-b) (signedCoroot d r) : K) = 1 := by
    obtain ⟨t,ht⟩ := ho
    rw [neg_pair, ht, Int.cast_neg, CharTwo.neg_eq]
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  rw [map_add, map_smul, map_smul, map_smul,
    G.model.ad_symm _ (signedCorootTangent p a ha),
    G.model.ad_symm _ (signedCorootTangent p c hc),
    G.model.ad_symm _ (signedCorootTangent p b hb),
    ad_signedCorootTangent p h.support.signed ha (rootVec_weight p hb),
    ad_signedCorootTangent p h.support.signed hc (rootVec_weight p hb),
    ad_signedCorootTangent p h.support.signed hb (rootVec_weight p hb),
    cast_odd hba, cast_odd hbc, one_smul, neg_pair, pair_signedCoroot_self h.support.signed hb,
    Int.cast_neg, Int.cast_ofNat, CharTwo.two_eq_zero, neg_zero, zero_smul, smul_zero, add_zero] at hact
  exact (smul_left_injective K (rootVec_ne p h hb) hact).symm

/-- Equality of the cyclic coefficients in every nonperpendicular
triangle. The common value can vanish for short roots in type G₂. -/
theorem bracket_not_perp (p : d.RootGroups) (h : p.RootSpaces) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0)
    (hab : Lattice.pair a (signedCoroot d b) ≠ 0)
    (hbc : Lattice.pair b (signedCoroot d c) ≠ 0)
    (hca : Lattice.pair c (signedCoroot d a) ≠ 0) :
    bracketCoeff p h a b = bracketCoeff p h b c ∧
      bracketCoeff p h b c = bracketCoeff p h c a := by
  have hs := h.support.signed
  have hba := mt (pair_zero_iff_signed hs hb ha).mp hab
  have hcb := mt (pair_zero_iff_signed hs hc hb).mp hbc
  have hac := mt (pair_zero_iff_signed hs ha hc).mp hca
  have hsum' : b + c + a = 0 := by rwa [add_comm _ a, ← add_assoc]
  refine ⟨rotate_of_odd p h ha hb hc hsum ?_ ?_, rotate_of_odd p h hb hc ha hsum' ?_ ?_⟩
  · exact odd_of_not_perp hs hd hb ha hc (by rwa [add_comm b a]) hba hac
  · exact odd_of_not_perp hs hd hb hc ha hsum' hbc hca
  · exact odd_of_not_perp hs hd hc hb ha (by rwa [add_comm c b]) hcb hba
  · exact odd_of_not_perp hs hd hc ha hb (by rwa [add_assoc, add_comm c]) hca hab

end Odd

end
end CharTwo.AstraSprint.ZeroTriangles
