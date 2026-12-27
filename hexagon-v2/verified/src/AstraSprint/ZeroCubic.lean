import AstraSprint.ZeroNormal

/-!
# Cubic obstruction to extending a degree-two class

Each pair contributes twice, once for each possible undifferentiated
factor. Toral terms cancel. The remaining coefficient at a triple of
roots is the cyclic sum of the three corresponding structure constants,
weighted by the coefficients of the opposite pairs. This calculation
uses the actual root vectors, with no normalization of brackets.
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

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

private def tailQ (p : d.RootGroups) (h : p.RootSpaces) (S : Finset F.P) (r : F.P) :
    subQ (K := K) F S :=
  ∑ e ∈ mixedPairs S r, C (pairBracket p h e) * pairProd F S e

private def summand (p : d.RootGroups) (h : p.RootSpaces) (k : F.P → K) (a : ↥S) :
    subQ (K := K) F S :=
  k a.val • (X (Sum.inr a) * tailQ p h S (-a.val))

private theorem d_opposite_pair (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hS : IsClosedRootSet d S) {k : F.P → K} (hk : EvenOn S k) (a b : ↥S)
    (he : s(a,b) ∈ mixedPairs S 0) :
    (subD p h ht hS).d (pairValue k s(a,b) • pairProd F S s(a,b)) =
      summand p h k a + summand p h k b := by
  have hb : b.val = -a.val := eq_neg_of_add_eq_zero_right (mem_mixedPairs.mp he).2
  have ha : a.val = -b.val := eq_neg_of_add_eq_zero_left (mem_mixedPairs.mp he).2
  have htor : toralLin (K := K) F S b.val = toralLin F S a.val := by
    unfold toralLin
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb, Lattice.neg_pair, Int.cast_neg, CharTwo.neg_eq]
  have hder (x : ↥S) : (subD p h ht hS).d (X (Sum.inr x)) =
      toralLin F S x.val * X (Sum.inr x) + tailQ p h S x.val :=
    subD_cVar p h ht hS x.property
  have hv : k b.val = k a.val := by rw [hb, hk a.property]
  have hsm (t : K) (x : subQ (K := K) F S) :
      (subD p h ht hS).d (t • x) = t • (subD p h ht hS).d x :=
    map_smul (subD p h ht hS).d.toLinearMap t x
  rw [hsm, pairValue_mk hk he, pairProd_mk, Differential.product, hder, hder, htor,
    summand, summand, hv, ← smul_add, ← hb, ← ha]
  congr 1
  rw [mul_add, mul_add, add_add_add_comm, mul_left_comm _ (toralLin F S a.val),
    mul_left_comm _ (toralLin F S a.val), mul_comm (X (Sum.inr b)) (X (Sum.inr a)),
    twice K, zero_add]

/-- Sum the two orientations of each opposite pair without dividing by two. -/
private theorem d_oppositeQ (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hS : IsClosedRootSet d S) (hn : SymmetricRoots S) {k : F.P → K} (hk : EvenOn S k) :
    (subD p h ht hS).d (oppositeQ S k) = ∑ a : ↥S, summand p h k a := by
  classical
  let f (a : ↥S) := summand p h k a
  have hsum (e : Sym2 ↥S) (he : e ∈ mixedPairs S 0) :
      (subD p h ht hS).d (pairValue k e • pairProd F S e) =
      ∑ a : ↥S, if a ∈ e then f a else 0 := by
    induction e using Sym2.ind with
    | _ a b =>
      rw [d_opposite_pair p h ht hS hk a b he, ← Finset.sum_filter]
      have heq : (Finset.univ.filter fun x : ↥S => x ∈ s(a,b)) = {a,b} := by
        ext x
        simp [Sym2.mem_iff]
      rw [heq, Finset.sum_pair (mem_mixedPairs.mp he).1]
  rw [oppositeQ, map_sum, Finset.sum_congr rfl hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem _ (opp_pair hS hn a), ite_eq_left (Sym2.mem_mk_left _ _)]
  · intro e he hne
    refine ite_eq_right (fun hmem => hne ?_)
    induction e using Sym2.ind with
    | _ x y =>
      have hxy := (mem_mixedPairs.mp he).2
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · rw [show y = opp hn a from Subtype.ext (eq_neg_of_add_eq_zero_right hxy)]
      · rw [show x = opp hn a from Subtype.ext (eq_neg_of_add_eq_zero_left hxy), Sym2.eq_swap]

private theorem coeff_summand (p : d.RootGroups) (h : p.RootSpaces) (k : F.P → K)
    (a : ↥S) (m : SubIndex F S →₀ ℕ) :
    (summand p h k a).coeff m =
      ∑ e ∈ mixedPairs S (-a.val),
        if Finsupp.single (Sum.inr a) 1 + pairMonomial S e = m
        then k a.val * pairBracket p h e else 0 := by
  classical
  rw [summand, tailQ, Finset.mul_sum, Finset.smul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_left_comm, MvPolynomial.coeff_C_mul,
    pairProd_eq_monomial, show (X (Sum.inr a) : subQ (K := K) F S) =
      MvPolynomial.monomial (Finsupp.single (Sum.inr a) 1) 1 from rfl,
    monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private theorem coeff_summand_at (p : d.RootGroups) (h : p.RootSpaces) (k : F.P → K)
    {a b c : ↥S} (hbc : b ≠ c) (hsum : b.val + c.val = -a.val) :
    (summand p h k a).coeff (Finsupp.single (Sum.inr a) 1 + pairMonomial S s(b,c)) =
      k a.val * bracketCoeff p h b.val c.val := by
  rw [coeff_summand, Finset.sum_eq_single_of_mem _ (mem_mixedPairs.mpr ⟨hbc, hsum⟩)]
  · rw [ite_eq_left rfl, pairBracket_mk]
  · intro e _ hne
    exact ite_eq_right (fun he => hne (pairMonomial_injective S (add_left_cancel he)))

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
private theorem distinct (hs : d.Signed) (hd : d.NoDouble) (hS : IsClosedRootSet d S)
    {a b c : ↥S} (hsum : a.val + b.val = -c.val) : a ≠ b := by
  rintro rfl
  exact noDouble_signed hs hd (hS.subset a.property)
    (by rw [two_zsmul, hsum]; exact d.signed_neg (hS.subset c.property))

/-- Only the three undifferentiated root factors contribute at a given triangle. -/
theorem triangle_coeff (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hd : d.NoDouble) (hS : IsClosedRootSet d S) (hn : SymmetricRoots S)
    {k : F.P → K} (hk : EvenOn S k)
    (a b c : ↥S) (hsum : a.val + b.val + c.val = 0) :
    ((subD p h ht hS).d (oppositeQ S k)).coeff
        (Finsupp.single (Sum.inr a) 1 + pairMonomial S s(b,c)) =
      k a.val * bracketCoeff p h b.val c.val + k b.val * bracketCoeff p h c.val a.val +
        k c.val * bracketCoeff p h a.val b.val := by
  classical
  have hx := eq_neg_of_add_eq_zero_left hsum
  have hy := eq_neg_of_add_eq_zero_right ((add_assoc a.val b.val c.val).symm.trans hsum)
  have hz : c.val + a.val = -b.val :=
    eq_neg_of_add_eq_zero_right (by rw [← add_assoc, add_comm _ a.val, ← add_assoc]; exact hsum)
  have hab := distinct h.support.signed hd hS (a := a) (b := b) (c := c) hx
  have hbc := distinct h.support.signed hd hS (a := b) (b := c) (c := a) hy
  have hca := distinct h.support.signed hd hS (a := c) (b := a) (c := b) hz
  let m := Finsupp.single (Sum.inr a) 1 + pairMonomial (F := F) S s(b,c)
  have hm₂ : m = Finsupp.single (Sum.inr b) 1 + pairMonomial S s(c,a) := by
    rw [pairMonomial_mk]; dsimp only [m, pairMonomial_mk]; ac_rfl
  have hm₃ : m = Finsupp.single (Sum.inr c) 1 + pairMonomial S s(a,b) := by
    rw [pairMonomial_mk]; dsimp only [m, pairMonomial_mk]; ac_rfl
  rw [d_oppositeQ p h ht hS hn hk, MvPolynomial.coeff_sum]
  let g (x : ↥S) := (summand p h k x).coeff m
  have heq : ∑ x : ↥S, g x = ∑ x ∈ ({a,b,c} : Finset ↥S), g x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx' => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    dsimp only [g]
    rw [coeff_summand]
    refine Finset.sum_eq_zero fun e _ => ite_eq_right ?_
    intro he
    have he' := congrArg (fun f => f (Sum.inr x)) he
    simp [m, Ne.symm hx'.1, Ne.symm hx'.2.1, Ne.symm hx'.2.2] at he'
  have ha : g a = _ := coeff_summand_at p h k (a := a) hbc hy
  have hb : g b = k b.val * bracketCoeff p h c.val a.val := by
    dsimp only [g]; rw [hm₂]; exact coeff_summand_at p h k hca hz
  have hc : g c = k c.val * bracketCoeff p h a.val b.val := by
    dsimp only [g]; rw [hm₃]; exact coeff_summand_at p h k hab hx
  change ∑ x : ↥S, g x = _
  rw [heq, Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_pair hbc, ha, hb, hc, add_assoc]

/-- The opposite-pair cochain is closed exactly when its coefficients
satisfy the triangle equations. This holds in every root type. -/
theorem cycle_iff_triangle (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    (hS : IsClosedRootSet d S) (hn : SymmetricRoots S) {k : F.P → K} (hk : EvenOn S k) :
    (subD p h ht hS).d (oppositeQ S k) = 0 ↔ Triangle p h S k := by
  constructor
  · intro hzero a b c ha hb hc hsum
    rw [← triangle_coeff p h ht hd hS hn hk ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ hsum, hzero]
    rfl
  · intro htri
    apply MvPolynomial.ext
    intro m
    change _ = (0 : K)
    by_contra hne
    have hsum := hne
    rw [d_oppositeQ p h ht hS hn hk, MvPolynomial.coeff_sum] at hsum
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    rw [coeff_summand] at ha
    obtain ⟨e, he, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    induction e using Sym2.ind with
    | _ b c =>
      have hm : Finsupp.single (Sum.inr a) 1 + pairMonomial S s(b,c) = m := by
        by_contra hn'
        exact he' (ite_eq_right hn')
      have hsum' : a.val + b.val + c.val = 0 := by
        rw [add_assoc, (mem_mixedPairs.mp he).2, add_neg_cancel]
      apply hne
      rw [← hm, triangle_coeff p h ht hd hS hn hk a b c hsum']
      exact htri a.property b.property c.property hsum'

end
end CharTwo.AstraSprint.Parabolic

