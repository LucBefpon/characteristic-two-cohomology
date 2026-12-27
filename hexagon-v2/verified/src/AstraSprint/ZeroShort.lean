import AstraSprint.ZeroRestriction
import AstraSprint.ZeroLengths

/-!
# Extending the coefficients supported on short roots of length ratio two

Short coefficients define an additive function on the full signed Levi
after extension by zero on its other roots. We extend the simple values
by zero. Reflection descent proves the resulting additive function still
vanishes on the complementary subsystem.
-/
namespace CharTwo.AstraSprint.Parabolic
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Extension2C.ParabolicNonzeroWeights
open CharTwo.Extension2C.ParabolicWeylLift
open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {S : Finset F.P}

open CharTwo.Lattice CharTwo.AstraSprint.ZeroRoots CharTwo.AstraSprint.ZeroLengths
open CharTwo.AstraSprint.ZeroTriangles
open CharTwo.Extension.FixedVectorOrbit (no_three_lengths_chain)

variable [CharP K 2] [IsAlgClosed K] {p : d.RootGroups}

omit [CharP K 2] [IsAlgClosed K] in
private theorem in_signed {a : F.P} (ha : a ∈ d.roots) : a ∈ d.signedRoots :=
  (d.mem_signedRoots a).mpr (Or.inl ha)

omit [CharP K 2] in
private theorem positive_simple_pair (hs : d.RootSupport) {x : F.P} (hx : x ∈ d.roots) :
    ∃ a ∈ simpleRoots d.roots, 0 < Lattice.pair x (d.coroot a) := by
  by_contra! hno
  have hdom := (hs.positive.dominant_simple (-x)).mpr fun a ha => by
    rw [neg_pair]
    exact neg_nonneg.mpr (hno a ha)
  have hh := hdom x hx
  rw [neg_pair, (d.reflection x hx).1] at hh
  omega

private theorem reflect_preserves (h : p.RootSpaces) (hd : d.NoDouble)
    {k : F.P → K} (hk : RootAdditive d.signedRoots k)
    (hv : ∀ a ∈ simpleRoots d.roots, a ∈ T d → k a = 0)
    {a x : F.P} (ha : a ∈ simpleRoots d.roots) (hx : x ∈ d.roots) (ht : x ∈ T d)
    (hne : a ≠ x) (hp : 0 < Lattice.pair x (d.coroot a)) :
    k x = k (d.rootReflection a x) := by
  have har := (mem_simpleRoots.mp ha).1
  have has := in_signed har
  have hxs := in_signed hx
  have hsub := h.support.subsystem.simple_difference ha hx hne hp
  have hsub' := in_signed hsub
  have hr := in_signed (h.support.simple_reflects hd ha hx hne)
  have h1 := hk.2 hsub' has (show x - a + a ∈ d.signedRoots by rwa [sub_add_cancel])
  rw [sub_add_cancel] at h1
  have hbound := abs_pair_le_three h.support.signed hd hxs has
  rw [signedCoroot_of_mem_roots d har] at hbound
  have hk0 (ho : Odd (Lattice.pair x (d.coroot a))) : k a = 0 := by
    refine hv _ ha (mem_T.mpr ⟨has, fun hs => ?_⟩)
    have he := even_T_short h hd ht has hs
    rw [signedCoroot_of_mem_roots d har] at he
    exact (Int.not_odd_iff_even.mpr he) ho
  rw [d.reflection_apply] at hr ⊢
  rcases (show Lattice.pair x (d.coroot a) = 1 ∨ Lattice.pair x (d.coroot a) = 2 ∨
      Lattice.pair x (d.coroot a) = 3 by omega) with hq | hq | hq
  · rw [hq, one_smul, h1, hk0 (by rw [hq]; decide), add_zero]
  · rw [hq, two_zsmul, ← sub_sub] at hr ⊢
    have h2 := hk.2 hr has (show x - a - a + a ∈ d.signedRoots by rwa [sub_add_cancel])
    rw [sub_add_cancel] at h2
    rw [h1, h2, add_assoc, twice K, add_zero]
  · have hka := hk0 (by rw [hq]; decide)
    have hmid := signedReflection_mem_signedRoots h.support.signed has hsub'
    rw [signedReflection_apply, signedCoroot_of_mem_roots d har, sub_pair, hq,
      (d.reflection a har).1, show (3:ℤ) - 2 = 1 by decide, one_smul] at hmid
    have h3 : (3:ℤ) • a = a+a+a := by rw [show (3:ℤ) = 2+1 from rfl, add_smul, two_zsmul, one_smul]
    rw [hq, h3, ← sub_sub, ← sub_sub] at hr ⊢
    have h2 := hk.2 hmid has (show x - a - a + a ∈ d.signedRoots by rwa [sub_add_cancel])
    have h₃ := hk.2 hr has (show x - a - a - a + a ∈ d.signedRoots by rwa [sub_add_cancel])
    rw [sub_add_cancel] at h2 h₃
    rw [h1, h2, h₃, hka, add_zero, add_zero, add_zero]

theorem vanish_T (h : p.RootSpaces) (hd : d.NoDouble)
    {k : F.P → K} (hk : RootAdditive d.signedRoots k)
    (hv : ∀ a ∈ simpleRoots d.roots, a ∈ T d → k a = 0) :
    ∀ a ∈ T d, k a = 0 := by
  have pos (n : ℕ) (x : F.P) (hx : x ∈ d.roots) (ht : x ∈ T d)
      (hn : d.height x ≤ n) : k x = 0 := by
    induction n generalizing x with
    | zero => have := h.support.positive x hx; omega
    | succ n ih =>
      by_cases hsimple : x ∈ simpleRoots d.roots
      · exact hv x hsimple ht
      obtain ⟨a, ha, hp⟩ := positive_simple_pair h.support hx
      have har := (mem_simpleRoots.mp ha).1
      have hne : a ≠ x := fun he => hsimple (he ▸ ha)
      have ht' := T_reflect h.support.signed (in_signed har) ht
      rw [signedReflection_eq_rootReflection d har] at ht'
      rw [reflect_preserves h hd hk hv ha hx ht hne hp]
      apply ih _ (h.support.simple_reflects hd ha hx hne) ht'
      have hlt := mul_pos hp (h.support.positive a har)
      rw [d.reflection_apply, height, sub_pair, Lattice.smul_pair]
      unfold height at hlt hn
      omega
  intro a ha
  have hs := (mem_T.mp ha).1
  rcases (d.mem_signedRoots _).mp hs with hp | hn
  · exact pos (d.height a).toNat _ hp ha (by omega)
  · rw [← hk.1 hs]
    exact pos (d.height (-a)).toNat _ hn (T_neg ha) (by omega)

open Classical in
def shortPart (d : F.Data) (v : F.P → K) (a : F.P) : K :=
  if Short₂ d a then v a else 0

private theorem extend_additive_zero_on_T (h : p.RootSpaces) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    {v : F.P → K} (hv : RootAdditive (leviRoots d J) (shortPart d v)) :
    ∃ k : F.P → K, RootAdditive d.signedRoots k ∧ (∀ a ∈ T d, k a = 0) ∧
      ∀ a ∈ leviRoots d J, k a = shortPart d v a := by
  classical
  obtain ⟨k, hk, he⟩ := extend_simple h.support (Finset.Subset.refl _) (shortPart d v)
  refine ⟨k, hk, vanish_T h hd hk ?_, ?_⟩
  · intro a ha ht
    rw [he a ha, shortPart, ite_eq_right (mem_T.mp ht).2]
  · have hsub := leviRoots_subset_signedRoots d J
    have hm {a : F.P} (ha : a ∈ subsystem d J) : a ∈ leviRoots d J :=
      (mem_leviRoots d).mpr (Or.inl ha)
    have pos (n : ℕ) (x : F.P) (hx : x ∈ subsystem d J) (hn : d.height x ≤ n) :
        k x = shortPart d v x := by
      induction n generalizing x with
      | zero => have := h.support.positive _ (subsystem_subset d J hx); omega
      | succ n ih =>
        by_cases hs : ∀ a ∈ subsystem d J, ∀ b ∈ subsystem d J, a + b ≠ x
        · apply he x
          apply hJ
          rw [← (subsystem_is_subsystem h.support hJ).2]
          exact mem_simpleRoots.mpr ⟨hx, hs⟩
        push Not at hs
        obtain ⟨a, ha, b, hb, rfl⟩ := hs
        have := h.support.positive _ (subsystem_subset d J ha)
        have := h.support.positive _ (subsystem_subset d J hb)
        rw [d.height_add] at hn
        rw [hk.2 (hsub (hm ha)) (hsub (hm hb)) (hsub (hm hx)),
          hv.2 (hm ha) (hm hb) (hm hx), ih a ha (by omega), ih b hb (by omega)]
    intro a ha
    rcases (mem_leviRoots d).mp ha with hp | hn
    · exact pos (d.height a).toNat a hp (by omega)
    · rw [← hk.1 (hsub ha), ← hv.1 ha]
      exact pos (d.height (-a)).toNat _ hn (by omega)

variable [Algebra.FiniteType K A]

/-- Extract the short summand of a solution on a signed root set. -/
theorem short_additive (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hd : d.NoDouble) (hS : IsClosedRootSet d S) (hn : SymmetricRoots S)
    {v : F.P → K} (he : EvenOn S v) (hv : Triangle p h S v) :
    RootAdditive S (shortPart d v) := by
  classical
  have hem : EvenOn S (shortPart d v) := by
    intro a ha
    simp only [shortPart, short_neg, he ha]
  have perp {a b c : F.P} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hs : a+b+c=0)
      (hp : Lattice.pair a (signedCoroot d b) = 0) :
      shortPart d v a + shortPart d v b + shortPart d v c = 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := bracket_perp p h ht hd (hS.subset ha) (hS.subset hb)
      (hS.subset hc) hs hp
    obtain ⟨hsa, hsb, htc⟩ := perp_types h hd (hS.subset ha) (hS.subset hb)
      (hS.subset hc) hs hp
    have hh := hv ha hb hc hs
    rw [h₁, mul_zero, add_zero, ← h₂, ← add_mul] at hh
    simp only [shortPart, ite_eq_left hsa, ite_eq_left hsb, ite_eq_right (mem_T.mp htc).2,
      add_zero, (mul_eq_zero.mp hh).resolve_right h₃]
  have tri {a b c : F.P} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hs : a+b+c=0) :
      shortPart d v a + shortPart d v b + shortPart d v c = 0 := by
    by_cases hab : Lattice.pair a (signedCoroot d b) = 0
    · exact perp ha hb hc hs hab
    by_cases hbc : Lattice.pair b (signedCoroot d c) = 0
    · rw [add_assoc, add_comm]
      exact perp hb hc ha (by rwa [add_comm _ a, ← add_assoc]) hbc
    by_cases hca : Lattice.pair c (signedCoroot d a) = 0
    · rw [add_comm _ (shortPart d v c), ← add_assoc]
      exact perp hc ha hb (by rwa [add_assoc, add_comm c]) hca
    have ha' := hS.subset ha
    have hb' := hS.subset hb
    have hc' := hS.subset hc
    rcases not_perp_types h hd ha' hb' hc' hs hab hbc hca with ⟨sa,sb,sc⟩ | ⟨ta,tb,tc⟩
    · obtain ⟨h₁,h₂⟩ := bracket_not_perp p h hd ha' hb' hc' hs hab hbc hca
      have hne := short_ne h hd ha' hb' hc' hs hab hbc hca sa
      have hh := hv ha hb hc hs
      rw [← h₂, ← h₁, ← add_mul, ← add_mul] at hh
      simp only [shortPart, ite_eq_left sa, ite_eq_left sb, ite_eq_left sc,
        (mul_eq_zero.mp hh).resolve_right hne]
    · simp only [shortPart, ite_eq_right (mem_T.mp ta).2, ite_eq_right (mem_T.mp tb).2,
        ite_eq_right (mem_T.mp tc).2, add_zero]
  refine ⟨hem, ?_⟩
  intro a b ha hb hab
  have hx := tri ha hb (hn hab) (add_neg_cancel _)
  rw [hem hab] at hx
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hx

/-- An additive function vanishing on T solves every triangle, including
perpendicular triples where one of the three brackets vanishes. -/
theorem triangle_of_short (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hd : d.NoDouble) {k : F.P → K} (hk : RootAdditive d.signedRoots k)
    (hz : ∀ a ∈ T d, k a = 0) : Triangle p h d.signedRoots k := by
  have add {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
      (hc : c ∈ d.signedRoots) (hs : a+b+c=0) : k a + k b = k c := by
    have he := eq_neg_of_add_eq_zero_left hs
    rw [← hk.2 ha hb (by rw [he]; exact d.signed_neg hc), he, hk.1 hc]
  have perp {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
      (hc : c ∈ d.signedRoots) (hs : a+b+c=0)
      (hp : Lattice.pair a (signedCoroot d b) = 0) :
      k a * bracketCoeff p h b c + k b * bracketCoeff p h c a + k c * bracketCoeff p h a b = 0 := by
    obtain ⟨h₁,h₂,_⟩ := bracket_perp p h ht hd ha hb hc hs hp
    have ht' := (perp_types h hd ha hb hc hs hp).2.2
    rw [h₁, mul_zero, add_zero, ← h₂, ← add_mul, add ha hb hc hs, hz c ht', zero_mul]
  intro a b c ha hb hc hs
  by_cases hab : Lattice.pair a (signedCoroot d b) = 0
  · exact perp ha hb hc hs hab
  by_cases hbc : Lattice.pair b (signedCoroot d c) = 0
  · rw [add_assoc, add_comm]
    exact perp hb hc ha (by rwa [add_comm _ a, ← add_assoc]) hbc
  by_cases hca : Lattice.pair c (signedCoroot d a) = 0
  · rw [add_comm _ (k c * _), ← add_assoc]
    exact perp hc ha hb (by rwa [add_assoc, add_comm c]) hca
  obtain ⟨h₁,h₂⟩ := bracket_not_perp p h hd ha hb hc hs hab hbc hca
  rw [← h₂, ← h₁, ← add_mul, add ha hb hc hs, twice K]

/-- Extend the short part from the actual Levi, for all isogeny types. -/
theorem extend_short (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) {v : F.P → K}
    (he : EvenOn (leviRoots d J) v) (hv : Triangle p h (leviRoots d J) v) :
    ∃ k : F.P → K, EvenOn d.signedRoots k ∧ Triangle p h d.signedRoots k ∧
      (∀ a ∈ T d, k a = 0) ∧ (∀ a ∈ leviRoots d J, Short₂ d a → k a = v a) := by
  obtain ⟨k, hk, hzero, heq⟩ := extend_additive_zero_on_T h hd hJ
    (short_additive h ht hd (leviRoots_isClosedRootSet h.support hd hJ) (levi_neg d J) he hv)
  refine ⟨k, hk.1, triangle_of_short h ht hd hk hzero, hzero, ?_⟩
  intro a ha hs
  rw [heq a ha, shortPart, ite_eq_left hs]

end
end CharTwo.AstraSprint.Parabolic

