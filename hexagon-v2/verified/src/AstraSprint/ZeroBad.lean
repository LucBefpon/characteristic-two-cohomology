import AstraSprint.ZeroLengths

/-!
# Isolation of triangles with vanishing brackets

If all three cyclic bracket coefficients vanish in the complementary
subsystem, all differences are roots. The resulting short-root triangle
spans its entire component. We prove the isolation directly using integral
Cartan pairings, without invoking a classification of root systems.
-/

namespace CharTwo.AstraSprint.ZeroBad
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Extension2C.ParabolicNonzeroWeights
open CharTwo.AstraSprint.ZeroTriangles CharTwo.AstraSprint.Parabolic
open CharTwo.AstraSprint.ZeroLengths

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
  [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {p : d.RootGroups}

/-- A short A₂ triangle with a root difference, entirely inside a Levi. -/
def Bad (d : F.Data) (J : Finset F.P) (a b : F.P) : Prop :=
  a ∈ leviRoots d J ∧ b ∈ leviRoots d J ∧ a + b ∈ d.signedRoots ∧ a - b ∈ d.signedRoots ∧
  Lattice.pair a (signedCoroot d b) = -1 ∧ Lattice.pair b (signedCoroot d a) = -1

/-- The union of the components cut out by these planes. -/
def Isolated (d : F.Data) (J : Finset F.P) (x : F.P) : Prop :=
  ∃ a b, Bad d J a b ∧ (d.metric x a ≠ 0 ∨ d.metric x b ≠ 0)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem isolated_neg {J : Finset F.P} {x : F.P} :
    Isolated d J (-x) ↔ Isolated d J x := by
  simp only [Isolated, d.metric_neg, neg_ne_zero]

private theorem small_pair (r s : ℤ) (hr : -3 ≤ r ∧ r ≤ 3) (hs : -3 ≤ s ∧ s ≤ 3)
    (ht : -3 ≤ r + s ∧ r + s ≤ 3) (hd : 3 ∣ r - s) (hn : r ≠ 0 ∨ s ≠ 0) :
    (r ≠ 0 ∧ 3 * |r| ≤ r^2 + r*s + s^2) ∨
    (s ≠ 0 ∧ 3 * |s| ≤ r^2 + r*s + s^2) := by
  obtain ⟨hr1,hr2⟩ := hr
  obtain ⟨hs1,hs2⟩ := hs
  interval_cases r <;> interval_cases s <;> norm_num at *

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem norm_bound (hs : d.Signed) {x y : F.P}
    (hx : x ∈ d.signedRoots) (hy : y ∈ d.signedRoots)
    (hn : Lattice.pair x (signedCoroot d y) ≠ 0) :
    d.metric x x ≤ |Lattice.pair x (signedCoroot d y)| * d.metric y y := by
  have hm := metric_pair_signed hs hy x
  rw [d.metric_symm x y, ← metric_pair_signed hs hx] at hm
  have he := congrArg abs hm
  rw [abs_mul, abs_mul, abs_of_pos (signedRoot_metric_pos hx),
    abs_of_pos (signedRoot_metric_pos hy)] at he
  rw [he]
  exact le_mul_of_one_le_left (signedRoot_metric_pos hx).le
    (Int.one_le_abs (mt (pair_zero_iff_signed hs hy hx).mp hn))

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Every signed root meeting this plane nonorthogonally lies in it.
The integral Cartan coordinates give the orthogonal projection multiplied
by three. The squared length bound forces equality with this projection. -/
theorem in_plane (hs : d.Signed) (hd : d.NoDouble)
    {J : Finset F.P} {a b x : F.P} (hbad : Bad d J a b)
    (hx : x ∈ d.signedRoots) (hn : d.metric x a ≠ 0 ∨ d.metric x b ≠ 0) :
    ∃ u v : ℤ, (3 : ℤ) • x = u • a + v • b := by
  obtain ⟨haJ,hbJ,hplus,hminus,hab,hba⟩ := hbad
  have ha := leviRoots_subset_signedRoots d J haJ
  have hb := leviRoots_subset_signedRoots d J hbJ
  have hap := signedRoot_metric_pos ha
  have hma := metric_pair_signed hs ha b
  have hmb := metric_pair_signed hs hb a
  rw [hba, d.metric_symm b a] at hma
  rw [hab] at hmb
  have hlen : d.metric b b = d.metric a a := by omega
  have hdot : 2 * d.metric a b = -d.metric a a := by omega
  have hpluslen : d.metric (a+b) (a+b) = d.metric a a := by
    rw [d.index_metric_add, metric_add_right, metric_add_right, d.metric_symm b a]
    omega
  have hminuslen : d.metric (a-b) (a-b) = 3 * d.metric a a := by
    rw [d.metric_sub, metric_sub_right, metric_sub_right, d.metric_symm b a]
    omega
  set r := Lattice.pair x (signedCoroot d a)
  set s := Lattice.pair x (signedCoroot d b)
  have hxa : r * d.metric a a = 2 * d.metric x a := metric_pair_signed hs ha x
  have hxb : s * d.metric a a = 2 * d.metric x b := by
    rw [← hlen]
    exact metric_pair_signed hs hb x
  have hsum : r + s = Lattice.pair x (signedCoroot d (a + b)) := by
    apply mul_right_cancel₀ hap.ne'
    have hh := metric_pair_signed hs hplus x
    rw [hpluslen, metric_add_right] at hh
    rw [add_mul, hxa, hxb, hh, mul_add]
  have hdiv : 3 ∣ r - s := by
    refine ⟨Lattice.pair x (signedCoroot d (a - b)), ?_⟩
    apply mul_right_cancel₀ hap.ne'
    have hh := metric_pair_signed hs hminus x
    rw [hminuslen, metric_sub_right] at hh
    rw [sub_mul, hxa, hxb, mul_assoc, mul_left_comm, hh, mul_sub]
  have hne : r ≠ 0 ∨ s ≠ 0 := by
    by_contra! he
    rw [he.1, zero_mul] at hxa
    rw [he.2, zero_mul] at hxb
    omega
  have hineq : 3 * d.metric x x ≤ (r^2 + r*s + s^2) * d.metric a a := by
    have hsmall := small_pair r s (abs_pair_le_three hs hd hx ha)
      (abs_pair_le_three hs hd hx hb) (hsum.symm ▸ abs_pair_le_three hs hd hx hplus) hdiv hne
    rcases hsmall with ⟨hr,hl⟩ | ⟨hs',hl⟩
    · have hbnd : d.metric x x ≤ |r| * d.metric a a := norm_bound hs hx ha hr
      exact (mul_le_mul_of_nonneg_left hbnd (by decide : (0:ℤ) ≤ 3)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl hap.le)
    · have hbnd : d.metric x x ≤ |s| * d.metric b b := norm_bound hs hx hb hs'
      rw [hlen] at hbnd
      exact (mul_le_mul_of_nonneg_left hbnd (by decide : (0:ℤ) ≤ 3)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl hap.le)
  let u := 2*r+s
  let v := r+2*s
  refine ⟨u,v,?_⟩
  let z : F.P := (3 : ℤ) • x - (u • a + v • b)
  have hz : 2 * d.metric z z =
      18 * d.metric x x - 6 * ((r^2 + r*s + s^2) * d.metric a a) := by
    dsimp only [z]
    simp only [d.metric_sub, metric_sub_right, d.metric_smul, metric_smul_right,
      d.index_metric_add, metric_add_right, d.metric_symm a x, d.metric_symm b x,
      d.metric_symm b a, hlen]
    dsimp only [u,v]
    linear_combination (6 * (2*r+s)) * hxa + (6 * (r+2*s)) * hxb +
      (2 * (2*r+s) * (r+2*s)) * hdot
  have hz0 : d.metric z z = 0 := by
    have := d.metric_nonneg z
    omega
  exact sub_eq_zero.mp ((metric_eq_zero_iff d z).mp hz0)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem isolated_levi (hs : d.RootSupport) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    {x : F.P} (hx : x ∈ d.signedRoots) (hi : Isolated d J x) : x ∈ leviRoots d J := by
  obtain ⟨a,b,hh,hn⟩ := hi
  obtain ⟨u,v,he⟩ := in_plane hs.signed hd hh hx hn
  have ha := (mem_leviRoots_iff_pair_eq_zero hs hd hJ
    (leviRoots_subset_signedRoots d J hh.1)).mp hh.1
  have hb := (mem_leviRoots_iff_pair_eq_zero hs hd hJ
    (leviRoots_subset_signedRoots d J hh.2.1)).mp hh.2.1
  have hco := congrArg (fun t => Lattice.pair t (leviCochar d J)) he
  rw [smul_pair, add_pair, smul_pair, smul_pair, ha, hb, mul_zero, mul_zero] at hco
  exact (mem_leviRoots_iff_pair_eq_zero hs hd hJ hx).mpr (by omega)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem isolated_adjacent (hs : d.Signed) (hd : d.NoDouble)
    {J : Finset F.P} {x y : F.P} (hx : x ∈ d.signedRoots)
    (hi : Isolated d J x) (hn : d.metric x y ≠ 0) : Isolated d J y := by
  obtain ⟨a,b,hh,hxy⟩ := hi
  obtain ⟨u,v,he⟩ := in_plane hs hd hh hx hxy
  refine ⟨a,b,hh,?_⟩
  by_contra! hz
  have hm := congrArg (fun t => d.metric t y) he
  rw [d.metric_smul, d.index_metric_add, d.metric_smul, d.metric_smul,
      d.metric_symm a y, d.metric_symm b y, hz.1, hz.2, mul_zero, mul_zero] at hm
  omega

private theorem difference_of_zero (h : p.RootSpaces) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ T d) (hb : b ∈ T d) (hc : c ∈ T d)
    (hsum : a + b + c = 0) (hz : bracketCoeff p h a b = 0) :
    a - b ∈ d.signedRoots := by
  have har := (mem_T.mp ha).1
  have hbr := (mem_T.mp hb).1
  have hcr := (mem_T.mp hc).1
  have hsum' : b + c + a = 0 := by rwa [add_comm _ a, ← add_assoc]
  have ho := odd_of_not_perp h.support.signed hd har hbr hcr hsum
    (T_not_perp h hd ha hbr hcr hsum) (T_not_perp h hd hb hcr har hsum')
  have hm : a + b ∈ d.signedRoots := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact d.signed_neg hcr
  have hne : a ≠ b := by
    rintro rfl
    exact noDouble_signed h.support.signed hd har (by rw [two_zsmul]; exact hm)
  by_contra hnot
  exact bracketCoeff_ne_zero_of_sub_not_mem_and_odd p h har hbr hm hnot hne ho hz

private theorem pair_of_zero (h : p.RootSpaces) (hd : d.NoDouble)
    {a b c : F.P} (ha : a ∈ T d) (hb : b ∈ T d) (hc : c ∈ T d)
    (hsum : a + b + c = 0) (hz : bracketCoeff p h a b = 0)
    (hz' : bracketCoeff p h c b = 0) :
    Lattice.pair a (signedCoroot d b) = -1 := by
  have har := (mem_T.mp ha).1
  have hbr := (mem_T.mp hb).1
  have hcr := (mem_T.mp hc).1
  have hsum' : b + c + a = 0 := by rwa [add_comm _ a, ← add_assoc]
  have h₁ := difference_of_zero h hd ha hb hc hsum hz
  have h₂ := difference_of_zero h hd hc hb ha (by rwa [add_comm c b]) hz'
  have hpair := abs_pair_le_three h.support.signed hd h₁ hbr
  have hpair' := abs_pair_le_three h.support.signed hd h₂ hbr
  have hsum0 := congrArg (fun t => Lattice.pair t (signedCoroot d b)) hsum
  rw [sub_pair, pair_signedCoroot_self h.support.signed hbr] at hpair hpair'
  rw [add_pair, add_pair, pair_signedCoroot_self h.support.signed hbr, zero_pair] at hsum0
  omega

/-- Any triangle in the Levi on which the bracket constants vanish lies
in the isolated part. -/
theorem bad_of_zero (h : p.RootSpaces) (hd : d.NoDouble)
    {J : Finset F.P} {a b c : F.P}
    (ha : a ∈ T d) (hb : b ∈ T d) (hc : c ∈ T d)
    (haJ : a ∈ leviRoots d J) (hbJ : b ∈ leviRoots d J)
    (hsum : a + b + c = 0) (hz : bracketCoeff p h a b = 0) : Bad d J a b := by
  have har := (mem_T.mp ha).1
  have hbr := (mem_T.mp hb).1
  have hcr := (mem_T.mp hc).1
  have hsum' : b + c + a = 0 := by rwa [add_comm _ a, ← add_assoc]
  have hsum'' : c + a + b = 0 := by rwa [add_assoc, add_comm c]
  obtain ⟨h1,h2⟩ := bracket_not_perp p h hd har hbr hcr hsum
    (T_not_perp h hd ha hbr hcr hsum) (T_not_perp h hd hb hcr har hsum')
    (T_not_perp h hd hc har hbr hsum'')
  have hbc0 : bracketCoeff p h b c = 0 := h1.symm.trans hz
  have hca0 : bracketCoeff p h c a = 0 := h2.symm.trans hbc0
  have hm : a + b ∈ d.signedRoots := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact d.signed_neg hcr
  exact ⟨haJ, hbJ, hm, difference_of_zero h hd ha hb hc hsum hz,
    pair_of_zero h hd ha hb hc hsum hz (by rwa [bracketCoeff_symm p h c b]),
    pair_of_zero h hd hb ha hc (by rwa [add_comm b a])
      (by rwa [bracketCoeff_symm p h b a]) hca0⟩

theorem isolated_of_zero (h : p.RootSpaces) (hd : d.NoDouble)
    {J : Finset F.P} {a b c : F.P}
    (ha : a ∈ T d) (hb : b ∈ T d) (hc : c ∈ T d)
    (haJ : a ∈ leviRoots d J) (hbJ : b ∈ leviRoots d J)
    (hsum : a + b + c = 0) (hz : bracketCoeff p h a b = 0) : Isolated d J a :=
  ⟨_,_,bad_of_zero h hd ha hb hc haJ hbJ hsum hz,
    Or.inl (signedRoot_metric_pos (mem_T.mp ha).1).ne'⟩

end
end CharTwo.AstraSprint.ZeroBad
