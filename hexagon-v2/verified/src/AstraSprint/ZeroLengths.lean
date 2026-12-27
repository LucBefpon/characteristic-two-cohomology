import AstraSprint.ZeroTriangles
import AstraSprint.ZeroNormal

/-!
# Splitting off the short roots of ratio two

The predicate `Short₂` only uses the signed root set and its metric. The
complement `T` includes the roots in simply laced components and type G₂.
-/

namespace CharTwo.AstraSprint.ZeroLengths
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Extension2C.ParabolicNonzeroWeights
open CharTwo.AstraSprint.ZeroTriangles CharTwo.AstraSprint.Parabolic
open CharTwo.Extension.FixedVectorOrbit (no_three_lengths_chain)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} [Infinite K]

/-- A root adjacent to a root of twice its squared length. -/
def Short₂ (d : F.Data) (a : F.P) : Prop :=
  ∃ y ∈ d.signedRoots, d.metric y y = 2 * d.metric a a ∧ d.metric y a ≠ 0

open Classical in
/-- Complementary root set, retaining both lengths in a G₂ component. -/
def T (d : F.Data) : Finset F.P :=
  d.signedRoots.filter fun a => ¬ Short₂ d a

theorem mem_T {a : F.P} : a ∈ T d ↔ a ∈ d.signedRoots ∧ ¬ Short₂ d a := by
  classical
  exact Finset.mem_filter

theorem short_neg {a : F.P} : Short₂ d (-a) ↔ Short₂ d a := by
  simp only [Short₂, d.metric_neg, metric_neg_right, neg_neg, neg_ne_zero]

theorem T_neg {a : F.P} (ha : a ∈ T d) : -a ∈ T d := by
  obtain ⟨ha,hn⟩ := mem_T.mp ha
  exact mem_T.mpr ⟨d.signed_neg ha, mt short_neg.mp hn⟩

theorem short_reflect (hs : d.Signed) {a : F.P} (ha : a ∈ d.signedRoots) {b : F.P}
    (hb : Short₂ d b) : Short₂ d (signedReflection d a b) := by
  obtain ⟨y,hy,he,hn⟩ := hb
  exact ⟨_, signedReflection_mem_signedRoots hs ha hy,
    by rwa [signedReflection_metric hs ha, signedReflection_metric hs ha],
    by rwa [signedReflection_metric hs ha]⟩

theorem T_reflect (hs : d.Signed) {a b : F.P} (ha : a ∈ d.signedRoots)
    (hb : b ∈ T d) : signedReflection d a b ∈ T d := by
  obtain ⟨hb, hn⟩ := mem_T.mp hb
  refine mem_T.mpr ⟨signedReflection_mem_signedRoots hs ha hb, fun he => hn ?_⟩
  simpa only [signedReflection_involutive hs ha] using short_reflect hs ha he

/-- Shortness propagates along nonorthogonal roots of the same length. -/
theorem short_same (hs : d.Signed) {a b : F.P} (ha : a ∈ d.signedRoots)
    (_hb : b ∈ d.signedRoots) (he : d.metric a a = d.metric b b) (hn : d.metric a b ≠ 0)
    (hx : Short₂ d a) : Short₂ d b := by
  obtain ⟨y,hy,hya,hyn⟩ := hx
  by_cases hyb : d.metric y b = 0
  · have hpair : Lattice.pair y (signedCoroot d a) ≠ 0 := by
      intro h0
      have := metric_pair_signed hs ha y
      rw [h0, zero_mul] at this
      omega
    refine ⟨_, signedReflection_mem_signedRoots hs ha hy, ?_, ?_⟩
    · rw [signedReflection_metric hs ha, hya, he]
    · rw [signedReflection_apply, d.metric_sub, d.metric_smul, hyb, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hpair hn)
  · exact ⟨y, hy, hya.trans (by rw [he]), hyb⟩

variable [CharP K 2] [IsAlgClosed K] {p : d.RootGroups}

/-- A doubled-length neighbour of a short root cannot itself be short. -/
theorem not_short_double (h : p.RootSpaces) (hd : d.NoDouble)
    {a b : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (he : d.metric b b = 2 * d.metric a a) (hn : d.metric b a ≠ 0) :
    ¬ Short₂ d b := by
  rintro ⟨y, hy, hey, hyn⟩
  have := signedRoot_metric_pos ha
  have := no_three_lengths_chain h hd hy hb ha hyn hn (by omega) (by omega)
  omega

/-- A nonorthogonal neighbour of a short root with an odd pairing against
its coroot has the same length. -/
theorem short_eq_of_odd (h : p.RootSpaces) (hd : d.NoDouble)
    {a b : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (ho : Odd (Lattice.pair b (signedCoroot d a))) (hx : Short₂ d a) :
    d.metric a a = d.metric b b ∧ Short₂ d b := by
  have hs := h.support.signed
  have hba := metric_pair_signed hs ha b
  have hab := metric_pair_signed hs hb a
  rw [d.metric_symm b a] at hba
  have hap := signedRoot_metric_pos ha
  have hn : d.metric a b ≠ 0 := by
    intro he
    rw [he, mul_zero] at hba
    have hzero := (mul_eq_zero.mp hba).resolve_right hap.ne'
    obtain ⟨_,_⟩ := ho
    omega
  suffices he : d.metric a a = d.metric b b from ⟨he, short_same hs ha hb he hn hx⟩
  obtain ⟨y,hy,hylen,hyn⟩ := hx
  by_contra hne
  have he := no_three_lengths_chain h hd hy ha hb hyn hn (by omega) (Ne.symm hne)
  have hlen : d.metric b b = 2 * d.metric a a := he.symm.trans hylen
  have hdiv : Lattice.pair b (signedCoroot d a) = 2 * Lattice.pair a (signedCoroot d b) := by
    apply mul_right_cancel₀ hap.ne'
    rw [hba, mul_assoc, mul_left_comm, ← hlen, hab]
  obtain ⟨_,_⟩ := ho
  omega

theorem short_of_odd (h : p.RootSpaces) (hd : d.NoDouble)
    {a b : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (ho : Odd (Lattice.pair b (signedCoroot d a))) (hx : Short₂ d a) : Short₂ d b :=
  (short_eq_of_odd h hd ha hb ho hx).2

/-- The pairing of a complementary root with a short coroot is even. -/
theorem even_T_short (h : p.RootSpaces) (hd : d.NoDouble)
    {a b : F.P} (ha : a ∈ T d) (hb : b ∈ d.signedRoots)
    (hs : Short₂ d b) : Even (Lattice.pair a (signedCoroot d b)) := by
  obtain ⟨har, han⟩ := mem_T.mp ha
  exact (Int.not_odd_iff_even).mp fun ho => han (short_of_odd h hd hb har ho hs)

variable [Algebra.FiniteType K A]

/-- A perpendicular root triangle consists of two short roots and one
complementary root. -/
theorem perp_types (h : p.RootSpaces) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0)
    (hp : Lattice.pair a (signedCoroot d b) = 0) :
    Short₂ d a ∧ Short₂ d b ∧ c ∈ T d := by
  have he : a + b = -c := eq_neg_of_add_eq_zero_left hsum
  have hec : c = -(a + b) := eq_neg_of_add_eq_zero_right hsum
  have hh := (bracketCoeff_ne_zero_of_perp_sum_mem p h hd ha hb
    (by rw [he]; exact d.signed_neg hc) hp).2.1
  have hz : d.metric a b = 0 := by
    have hm := metric_pair_signed h.support.signed hb a
    rw [hp, zero_mul] at hm
    omega
  have hap := signedRoot_metric_pos ha
  have hlen : d.metric c c = 2 * d.metric a a := by
    rw [hec, d.metric_neg, metric_neg_right, neg_neg, d.index_metric_add, metric_add_right,
      metric_add_right, d.metric_symm b a, hz]
    omega
  have hca : d.metric c a ≠ 0 := by
    rw [hec, d.metric_neg, d.index_metric_add, d.metric_symm b a, hz]
    omega
  have hcb : d.metric c b ≠ 0 := by
    rw [hec, d.metric_neg, d.index_metric_add, hz]
    omega
  exact ⟨⟨c,hc,hlen,hca⟩, ⟨c,hc,by rw [hlen, hh],hcb⟩,
    mem_T.mpr ⟨hc, not_short_double h hd ha hc hlen hca⟩⟩

omit [Algebra.FiniteType K A] in
theorem not_perp_types (h : p.RootSpaces) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0)
    (hab : Lattice.pair a (signedCoroot d b) ≠ 0)
    (hbc : Lattice.pair b (signedCoroot d c) ≠ 0)
    (hca : Lattice.pair c (signedCoroot d a) ≠ 0) :
    (Short₂ d a ∧ Short₂ d b ∧ Short₂ d c) ∨ (a ∈ T d ∧ b ∈ T d ∧ c ∈ T d) := by
  have hs := h.support.signed
  have h1 := short_of_odd h hd hb ha (odd_of_not_perp hs hd ha hb hc hsum hab hbc)
  have h2 := short_of_odd h hd hc hb (odd_of_not_perp hs hd hb hc ha
    (by rwa [add_comm _ a, ← add_assoc]) hbc hca)
  have h3 := short_of_odd h hd ha hc (odd_of_not_perp hs hd hc ha hb
    (by rwa [add_assoc, add_comm c]) hca hab)
  by_cases hx : Short₂ d a
  · exact Or.inl ⟨hx, h2 (h3 hx), h3 hx⟩
  · exact Or.inr ⟨mem_T.mpr ⟨ha,hx⟩, mem_T.mpr ⟨hb, mt h1 hx⟩,
      mem_T.mpr ⟨hc, mt (fun z => h1 (h2 z)) hx⟩⟩

/-- The coefficient in a nonperpendicular triangle of short roots never
vanishes. Otherwise the difference would have three times the common
squared length, incompatible with the doubled length. -/
theorem short_ne (h : p.RootSpaces) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0)
    (hab : Lattice.pair a (signedCoroot d b) ≠ 0)
    (hbc : Lattice.pair b (signedCoroot d c) ≠ 0)
    (hca : Lattice.pair c (signedCoroot d a) ≠ 0)
    (hx : Short₂ d a) : bracketCoeff p h a b ≠ 0 := by
  have hs := h.support.signed
  have ho := odd_of_not_perp hs hd ha hb hc hsum hab hbc
  have hac := mt (pair_zero_iff_signed hs ha hc).mp hca
  have hba := mt (pair_zero_iff_signed hs hb ha).mp hab
  have ho' := odd_of_not_perp hs hd hb ha hc (by rwa [add_comm b a]) hba hac
  have hba' := (short_eq_of_odd h hd ha hb ho' hx).1
  have hac' := (short_eq_of_odd h hd ha hc
    (odd_of_not_perp hs hd hc ha hb (by rwa [add_assoc, add_comm c]) hca hab) hx).1
  have he : a + b = -c := eq_neg_of_add_eq_zero_left hsum
  have hmet : 2 * d.metric a b = -d.metric a a := by
    have hh := congrArg (fun t => d.metric t t) he
    rw [d.metric_neg, metric_neg_right, neg_neg, d.index_metric_add, metric_add_right,
      metric_add_right, d.metric_symm b a] at hh
    omega
  have hap := signedRoot_metric_pos ha
  refine bracketCoeff_ne_zero_of_sub_not_mem_and_odd p h ha hb
    (by rw [he]; exact d.signed_neg hc) ?_ ?_ ho
  · intro hsub
    have hlen : d.metric (a - b) (a - b) = 3 * d.metric a a := by
      rw [d.metric_sub, metric_sub_right, metric_sub_right, d.metric_symm b a]
      omega
    have hnn : d.metric a (a - b) ≠ 0 := by rw [metric_sub_right]; omega
    obtain ⟨y,hy,hylen,hyn⟩ := hx
    have := no_three_lengths_chain h hd hy ha hsub hyn hnn (by omega) (by omega)
    omega
  · intro e
    rw [← e] at hmet
    omega

theorem T_not_perp (h : p.RootSpaces) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ T d) (hb : b ∈ d.signedRoots)
    (hc : c ∈ d.signedRoots) (hsum : a + b + c = 0) :
    Lattice.pair a (signedCoroot d b) ≠ 0 :=
  fun hp => (mem_T.mp ha).2 (perp_types h hd (mem_T.mp ha).1 hb hc hsum hp).1

theorem T_closed (h : p.RootSpaces) (hd : d.NoDouble) : IsClosedRootSet d (T d) := by
  refine ⟨fun _ hx => (mem_T.mp hx).1, ?_⟩
  intro a ha b hb hab
  have har := (mem_T.mp ha).1
  have hbr := (mem_T.mp hb).1
  have hc := d.signed_neg hab
  have hs := add_neg_cancel (a+b)
  have h1 := T_not_perp h hd ha hbr hc hs
  have h2 := T_not_perp h hd hb hc har (by rw [add_comm _ a, ← add_assoc]; exact hs)
  have h3 := mt (pair_zero_iff_signed h.support.signed hc har).mp
    (T_not_perp h hd ha hc hbr (by rwa [add_right_comm]))
  rcases not_perp_types h hd har hbr hc hs h1 h2 h3 with hx | hx
  · exact ((mem_T.mp ha).2 hx.1).elim
  · simpa only [neg_neg] using T_neg hx.2.2

end
end CharTwo.AstraSprint.ZeroLengths
