import Extension2C.ParabolicWeylLift

/-!
# The weight-zero root relations for parabolic restriction

Two ingredients for the degree-two case of Hexagon v1, Proposition
`prop:parabolic`. Root-additive coefficients on a standard Levi extend using
the integral *root lattice*. This works even when that lattice is not a
direct summand of the character lattice. For simply laced systems, the three
bracket constants in a root triangle agree by the Jacobi identity, without
any choice of Chevalley normalization.
-/

namespace CharTwo.AstraSprint.ZeroRoots
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Extension2C.ParabolicNonzeroWeights

set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Every root triangle has the Cartan integer of type A₂. -/
def SimplyLaced (d : F.Data) : Prop :=
  ∀ ⦃u v : F.P⦄, u ∈ d.signedRoots → v ∈ d.signedRoots → u + v ∈ d.signedRoots →
    Lattice.pair u (signedCoroot d v) = -1

/-- The relevant additivity conditions in characteristic two, imposed only
on the indicated roots and their root sums. -/
def RootAdditive (S : Finset F.P) (k : F.P → K) : Prop :=
  (∀ ⦃a⦄, a ∈ S → k (-a) = k a) ∧
    ∀ ⦃a b⦄, a ∈ S → b ∈ S → a + b ∈ S → k (a + b) = k a + k b

section Integral
variable [Infinite K] [CharP K 2]

omit [CharP K 2] in
private theorem mem_simple_span (hs : d.RootSupport) {a : F.P} (ha : a ∈ d.signedRoots) :
    a ∈ spanRoots (simpleRoots d.roots) := by
  have pos (b : F.P) (hb : b ∈ d.roots) : b ∈ spanRoots (simpleRoots d.roots) := by
    have hcl : b ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
      rw [← hs.positive.simple_closure (Finset.Subset.refl _)]
      exact AddSubmonoid.subset_closure hb
    obtain ⟨f,hf⟩ := exists_nat_combo_of_mem_closure hcl
    rw [← hf]
    exact Submodule.sum_mem _ fun x hx =>
      Submodule.smul_mem _ (f x : ℤ) (Submodule.subset_span hx)
  rcases (d.mem_signedRoots a).mp ha with hp | hn
  · exact pos _ hp
  · simpa only [neg_neg] using Submodule.neg_mem _ (pos _ hn)

/-- Arbitrary simple-root values determine an additive function on the root
system. No division by the index of the root lattice is involved. -/
theorem extend_simple (hs : d.RootSupport) {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    (v : F.P → K) :
    ∃ k : F.P → K, RootAdditive d.signedRoots k ∧ ∀ a ∈ J, k a = v a := by
  classical
  let Δ := simpleRoots d.roots
  let coord (x : F.P) : F.P → ℤ :=
    if hx : x ∈ spanRoots Δ then (exists_int_combo_of_mem_span hx).choose else 0
  have repr (x : F.P) (hx : x ∈ d.signedRoots) : ∑ a ∈ Δ, coord x a • a = x := by
    have hm : x ∈ spanRoots Δ := mem_simple_span hs hx
    dsimp only [coord]
    rw [dite_eq_left hm]
    exact (exists_int_combo_of_mem_span hm).choose_spec
  let k (x : F.P) : K := ∑ a ∈ Δ, coord x a • v a
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    have hrepr : ∑ t ∈ Δ, coord (-a) t • t = ∑ t ∈ Δ, (-coord a t) • t := by
      simp only [neg_smul, Finset.sum_neg_distrib, repr _ (d.signed_neg ha), repr _ ha]
    have hcoord := simpleRoots_coords_unique hs (f := coord (-a)) (g := fun t => -coord a t) hrepr
    apply Finset.sum_congr rfl
    intro t ht
    rw [hcoord t ht, neg_smul, CharTwo.neg_eq]
  · intro a b ha hb hab
    have hrepr : ∑ t ∈ Δ, coord (a + b) t • t =
        ∑ t ∈ Δ, (coord a t + coord b t) • t := by
      simp only [add_smul, Finset.sum_add_distrib, repr _ hab, repr _ ha, repr _ hb]
    have hcoord := simpleRoots_coords_unique hs (f := coord (a + b))
      (g := fun t => coord a t + coord b t) hrepr
    dsimp only [k]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht => by rw [hcoord t ht, add_smul]
  · intro a ha
    have has := hJ ha
    have har : a ∈ d.signedRoots :=
      (d.mem_signedRoots _).mpr (Or.inl (mem_simpleRoots.mp has).1)
    let e (t : F.P) : ℤ := if t = a then 1 else 0
    have hrepr : ∑ t ∈ Δ, coord a t • t = ∑ t ∈ Δ, e t • t := by
      rw [repr a har, Finset.sum_eq_single_of_mem a has]
      · simp [e]
      · intro t _ ht
        simp [e, ht]
    have hcoord := simpleRoots_coords_unique hs (f := coord a) (g := e) hrepr
    dsimp only [k]
    rw [Finset.sum_eq_single_of_mem a has]
    · rw [hcoord a has]
      simp [e]
    · intro t ht hne
      rw [hcoord t ht]
      simp [e, hne]

/-- Extension from the full signed Levi subsystem. Agreement on positive
roots follows by induction on height inside the subsystem. -/
theorem extend_levi (hs : d.RootSupport) {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    {v : F.P → K} (hv : RootAdditive (leviRoots d J) v) :
    ∃ k : F.P → K, RootAdditive d.signedRoots k ∧ ∀ a ∈ leviRoots d J, k a = v a := by
  obtain ⟨k, hk, hkv⟩ := extend_simple hs hJ v
  have hsub := leviRoots_subset_signedRoots d J
  have hmem {a : F.P} (ha : a ∈ subsystem d J) : a ∈ leviRoots d J :=
    (mem_leviRoots d).mpr (Or.inl ha)
  have aux (n : ℕ) (x : F.P) (hx : x ∈ subsystem d J) (hn : d.height x ≤ n) : k x = v x := by
    induction n generalizing x with
    | zero => have := hs.positive _ (subsystem_subset d J hx); omega
    | succ n ih =>
      by_cases hd : ∀ b ∈ subsystem d J, ∀ c ∈ subsystem d J, b + c ≠ x
      · apply hkv
        rw [← (subsystem_is_subsystem hs hJ).2]
        exact mem_simpleRoots.mpr ⟨hx, hd⟩
      push Not at hd
      obtain ⟨b, hb, c, hc, rfl⟩ := hd
      have := hs.positive _ (subsystem_subset d J hb)
      have := hs.positive _ (subsystem_subset d J hc)
      rw [d.height_add] at hn
      rw [hk.2 (hsub (hmem hb)) (hsub (hmem hc)) (hsub (hmem hx)),
        hv.2 (hmem hb) (hmem hc) (hmem hx), ih b hb (by omega), ih c hc (by omega)]
  refine ⟨k, hk, fun a ha => ?_⟩
  rcases (mem_leviRoots d).mp ha with hp | hn
  · exact aux (d.height a).toNat _ hp (by omega)
  · rw [← hk.1 (hsub ha), ← hv.1 ha]
    exact aux (d.height (-a)).toNat _ hn (by omega)

end Integral

section Brackets
variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

/-- A sum in a simply laced subsystem is always a nonvanishing bracket
for the corresponding root vectors. -/
theorem bracket_ne (p : d.RootGroups) (h : p.RootSpaces) (sl : SimplyLaced d)
    {a b : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hab : a + b ∈ d.signedRoots) : bracketCoeff p h a b ≠ 0 := by
  have hpair := sl ha hb hab
  refine bracketCoeff_ne_zero_of_sub_not_mem_and_odd p h ha hb hab ?_ ?_ ?_
  · intro hsub
    rw [sub_eq_add_neg] at hsub
    have hneg := sl ha (d.signed_neg hb) hsub
    rw [signedCoroot_neg h.support.signed hb, pair_neg] at hneg
    omega
  · rintro rfl
    rw [pair_signedCoroot_self h.support.signed ha] at hpair
    omega
  · exact ⟨-1, by omega⟩

private theorem nested_bracket (p : d.RootGroups) (h : p.RootSpaces)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (heq : b + c = -a) :
    G.model.ad (rootVec p a ha) (G.model.ad (rootVec p b hb) (rootVec p c hc)) =
      bracketCoeff p h b c • signedCorootTangent p a ha := by
  have hsum : b + c ∈ d.signedRoots := heq.symm ▸ d.signed_neg ha
  have hh : rootVec p (b + c) hsum = rootVec p (-a) (d.signed_neg ha) := by
    generalize b + c = r at hsum heq ⊢
    subst r
    rfl
  rw [ad_rootVec_eq_bracketCoeff p h hb hc hsum, map_smul, hh, ad_rootVec_neg p h ha]

private theorem bracket_rotate (p : d.RootGroups) (h : p.RootSpaces) (sl : SimplyLaced d)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0) :
    bracketCoeff p h a b = bracketCoeff p h b c := by
  have hab : a + b = -c := eq_neg_of_add_eq_zero_left hsum
  have hbc : b + c = -a := eq_neg_of_add_eq_zero_right (by rwa [← add_assoc])
  have hac : a + c = -b := eq_neg_of_add_eq_zero_left (by rwa [add_right_comm])
  have hjac := G.model.ad_ad (rootVec p a ha) (rootVec p b hb) (rootVec p c hc)
  rw [G.model.ad_symm (G.model.ad _ _), nested_bracket p h ha hb hc hbc,
    nested_bracket p h hc ha hb hab, nested_bracket p h hb ha hc hac] at hjac
  have hact := congrArg (G.model.ad (rootVec p b hb)) hjac
  have hpba : Lattice.pair (-b) (signedCoroot d a) = 1 := by
    rw [neg_pair, sl hb ha (by rw [add_comm, hab]; exact d.signed_neg hc)]
    decide
  have hpbc : Lattice.pair (-b) (signedCoroot d c) = 1 := by
    rw [neg_pair, sl hb hc (by rw [hbc]; exact d.signed_neg ha)]
    decide
  rw [map_add, map_smul, map_smul, map_smul,
    G.model.ad_symm _ (signedCorootTangent p a ha),
    G.model.ad_symm _ (signedCorootTangent p c hc),
    G.model.ad_symm _ (signedCorootTangent p b hb),
    ad_signedCorootTangent p h.support.signed ha (rootVec_weight p hb),
    ad_signedCorootTangent p h.support.signed hc (rootVec_weight p hb),
    ad_signedCorootTangent p h.support.signed hb (rootVec_weight p hb), hpba, hpbc, Int.cast_one, one_smul,
    neg_pair, pair_signedCoroot_self h.support.signed hb, Int.cast_neg, Int.cast_ofNat,
    CharTwo.two_eq_zero, neg_zero, zero_smul, smul_zero, add_zero] at hact
  exact (smul_left_injective K (rootVec_ne p h hb) hact).symm

/-- The coefficients of a signed root triangle are equal and nonzero.
Acting on the middle root in Jacobi kills its own coroot term, while both
other terms act by the same nonzero scalar. -/
theorem bracket_triple (p : d.RootGroups) (h : p.RootSpaces) (sl : SimplyLaced d)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0) :
    bracketCoeff p h a b ≠ 0 ∧ bracketCoeff p h a b = bracketCoeff p h b c ∧
      bracketCoeff p h b c = bracketCoeff p h c a := by
  have hab : a + b = -c := eq_neg_of_add_eq_zero_left hsum
  exact ⟨bracket_ne p h sl ha hb (by rw [hab]; exact d.signed_neg hc),
    bracket_rotate p h sl ha hb hc hsum,
    bracket_rotate p h sl hb hc ha (by rwa [add_comm _ a, ← add_assoc])⟩

end Brackets

end
end CharTwo.AstraSprint.ZeroRoots

