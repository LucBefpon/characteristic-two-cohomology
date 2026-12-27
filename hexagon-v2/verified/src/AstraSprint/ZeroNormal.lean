import Extension2C.ParabolicWeylLift

/-!
# A normal form for weight-zero two-cycles

We remove the toral restriction by a homogeneous coboundary. The remaining
polynomial is uniquely determined by its coefficients on opposite pairs.
This works for every negation-stable closed root set, including an empty one.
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

abbrev SymmetricRoots (S : Finset F.P) := ∀ ⦃a : F.P⦄, a ∈ S → -a ∈ S

abbrev EvenOn (S : Finset F.P) (k : F.P → K) := ∀ ⦃a⦄, a ∈ S → k (-a) = k a

def opp (hn : SymmetricRoots S) (a : ↥S) : ↥S := ⟨-a.val, hn a.property⟩

theorem opp_pair (hS : IsClosedRootSet d S) (hn : SymmetricRoots S) (a : ↥S) :
    s(a, opp hn a) ∈ mixedPairs S 0 := by
  refine mem_mixedPairs.mpr ⟨?_, add_neg_cancel _⟩
  intro he
  have hh : a.val = -a.val := congrArg Subtype.val he
  have h0 : (2 : ℤ) • a.val = (2 : ℤ) • (0 : F.P) := by
    rw [two_zsmul, smul_zero, ← sub_neg_eq_add, ← hh, sub_self]
  exact d.signedRoot_ne ⟨_, hS.subset a.property⟩
    (smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0) h0)

private theorem pair_exists {ι : Type} (e : Sym2 ι) : ∃ a b, e = s(a, b) := by
  induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩

def pairValue (k : F.P → K) (e : Sym2 ↥S) : K :=
  k (pair_exists e).choose.val

theorem pairValue_mk {k : F.P → K} (hk : EvenOn S k) {a b : ↥S}
    (he : s(a, b) ∈ mixedPairs S 0) : pairValue k s(a, b) = k a.val := by
  have hb : b.val = -a.val := eq_neg_of_add_eq_zero_right (mem_mixedPairs.mp he).2
  unfold pairValue
  obtain ⟨c, hc⟩ := (pair_exists s(a, b)).choose_spec
  rcases Sym2.eq_iff.mp hc with h | h
  · rw [← h.1]
  · rw [← h.2, hb, hk a.property]

/-- The polynomial with prescribed (even) coefficients on unordered opposite pairs. -/
def oppositeQ (S : Finset F.P) (k : F.P → K) : subQ (K := K) F S :=
  ∑ e ∈ mixedPairs S 0, pairValue k e • pairProd F S e

theorem oppositeQ_mem (S : Finset F.P) (k : F.P → K) :
    oppositeQ S k ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S 0 := by
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [pairProd_mk]
    refine ⟨(isHomogeneous_X K _).mul (isHomogeneous_X K _), ?_⟩
    rw [← (mem_mixedPairs.mp he).2]
    exact weightPart_mul (cVar_mem_weightPart S a.property) (cVar_mem_weightPart S b.property)

theorem oppositeQ_coeff {k : F.P → K} (hk : EvenOn S k) {a b : ↥S}
    (he : s(a, b) ∈ mixedPairs S 0) :
    (oppositeQ S k).coeff (pairMonomial S s(a, b)) = k a.val := by
  classical
  rw [oppositeQ, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem _ he]
  · rw [MvPolynomial.coeff_smul, pairProd_eq_monomial, MvPolynomial.coeff_monomial,
      ite_eq_left rfl, smul_eq_mul, mul_one, pairValue_mk hk he]
  · intro e _ hne
    rw [MvPolynomial.coeff_smul, pairProd_eq_monomial, MvPolynomial.coeff_monomial,
      ite_eq_right (fun h => hne (pairMonomial_injective S h)), smul_zero]

theorem res_empty_oppositeQ (S : Finset F.P) (k : F.P → K) :
    resQ F (Finset.empty_subset S) (oppositeQ S k) = 0 := by
  rw [oppositeQ, map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [map_smul, pairProd_mk, map_mul, resQ_cVar_not_mem _ a.property (Finset.notMem_empty _),
      zero_mul, smul_zero]

private theorem split_degree {ι : Type} (m : ι →₀ ℕ) (n : ℕ)
    (hm : Finsupp.degree m = n + 1) :
    ∃ i m', m = Finsupp.single i 1 + m' ∧ Finsupp.degree m' = n := by
  have h0 : m ≠ 0 := by intro h; rw [h, map_zero] at hm; omega
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
  have hle : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  obtain ⟨m', he⟩ := exists_add_of_le hle
  refine ⟨i, m', he, ?_⟩
  rw [he, map_add, Finsupp.degree_single] at hm
  omega

/-- No toral part and no opposite pair implies vanishing. -/
theorem zero_of_coeff (hS : IsClosedRootSet d S) {z : subQ (K := K) F S}
    (hz : z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S 0)
    (ht : resQ F (Finset.empty_subset S) z = 0)
    (hc : ∀ a b : ↥S, s(a, b) ∈ mixedPairs S 0 → z.coeff (pairMonomial S s(a, b)) = 0) :
    z = 0 := by
  have he : inclQ F (Finset.empty_subset S) (resQ F (Finset.empty_subset S) z) = z := by
    conv_lhs => rw [z.as_sum, map_sum, map_sum]
    conv_rhs => rw [z.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hn := MvPolynomial.mem_support_iff.mp hm
    have hw := hz.2 m hn
    have hd : Finsupp.degree m = 1 + 1 := by rw [Finsupp.degree_eq_weight_one]; exact hz.1 hn
    obtain ⟨i, m', rfl, h'⟩ := split_degree m 1 hd
    obtain ⟨j, u, rfl, hu⟩ := split_degree m' 0 h'
    rw [Finsupp.degree_eq_zero_iff] at hu
    subst u
    rw [add_zero, monomialWeight_add] at hw
    rw [add_zero] at hn ⊢
    cases i <;> cases j
    case inl.inl i j =>
      have hmon (x : K) :
          MvPolynomial.monomial (Finsupp.single (Sum.inl i : SubIndex F S) 1 +
            Finsupp.single (Sum.inl j) 1) x = x • (hVar F S i * hVar F S j) := by
        rw [MvPolynomial.smul_eq_C_mul]
        change _ = C x * (MvPolynomial.monomial _ 1 * MvPolynomial.monomial _ 1)
        rw [monomial_mul_monomial, C_mul_monomial, mul_one, mul_one]
      rw [hmon, map_smul, map_mul, resQ_hVar, resQ_hVar, map_smul, map_mul,
        inclQ_hVar, inclQ_hVar]
    case inl.inr i a =>
      rw [monomialWeight_single_inl, monomialWeight_single_inr, Nat.cast_one, one_smul, zero_add] at hw
      exact (d.signedRoot_ne ⟨_, hS.subset a.property⟩ hw).elim
    case inr.inl a i =>
      rw [monomialWeight_single_inr, monomialWeight_single_inl, Nat.cast_one, one_smul, add_zero] at hw
      exact (d.signedRoot_ne ⟨_, hS.subset a.property⟩ hw).elim
    case inr.inr a b =>
      rw [monomialWeight_single_inr, monomialWeight_single_inr, Nat.cast_one, one_smul, one_smul] at hw
      have hab : a ≠ b := by
        rintro rfl
        have h0 : (2 : ℤ) • a.val = (2 : ℤ) • (0 : F.P) := by rw [two_zsmul, smul_zero, hw]
        exact d.signedRoot_ne ⟨_, hS.subset a.property⟩
          (smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0) h0)
      exact (hn (hc a b (mem_mixedPairs.mpr ⟨hab, hw⟩))).elim
  rwa [ht, map_zero, eq_comm] at he

theorem oppositeQ_ext (hS : IsClosedRootSet d S) {k : F.P → K} (hk : EvenOn S k)
    {z : subQ (K := K) F S}
    (hz : z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S 0)
    (ht : resQ F (Finset.empty_subset S) z = 0)
    (hc : ∀ a b : ↥S, s(a, b) ∈ mixedPairs S 0 → z.coeff (pairMonomial S s(a, b)) = k a.val) :
    z = oppositeQ S k := by
  apply sub_eq_zero.mp
  refine zero_of_coeff hS (Submodule.sub_mem _ hz (oppositeQ_mem S k)) ?_ ?_
  · rw [map_sub, ht, res_empty_oppositeQ, sub_self]
  · intro a b he
    rw [MvPolynomial.coeff_sub, hc a b he, oppositeQ_coeff hk he, sub_self]

theorem oppositeQ_restrict (hS : IsClosedRootSet d S) {k v : F.P → K}
    (hk : EvenOn d.signedRoots k) (hv : EvenOn S v) (heq : ∀ a ∈ S, k a = v a) :
    resQ F hS.subset (oppositeQ d.signedRoots k) = oppositeQ S v := by
  have hmem := oppositeQ_mem d.signedRoots k
  refine oppositeQ_ext hS hv ⟨resQ_homogeneous hS.subset hmem.1,
    resQ_weightPart hS.subset hmem.2⟩ ?_ ?_
  · rw [resQ_comp, res_empty_oppositeQ]
  · intro a b he
    rw [coeff_resQ_pairMonomial hS.subset]
    exact (oppositeQ_coeff hk (a := ⟨a.val, hS.subset a.property⟩)
      (b := ⟨b.val, hS.subset b.property⟩) (embedPair_mem_mixedPairs hS.subset he)).trans
      (heq _ a.property)

/-- Read off the coefficient at the pair indexed by a root. -/
def readPair (hn : SymmetricRoots S) (z : subQ (K := K) F S) (a : F.P) : K :=
  if ha : a ∈ S then z.coeff (pairMonomial S s(⟨a, ha⟩, opp hn ⟨a, ha⟩)) else 0

theorem readPair_even (hn : SymmetricRoots S) (z : subQ (K := K) F S) :
    EvenOn S (readPair hn z) := by
  intro a ha
  rw [readPair, readPair, dite_eq_left ha, dite_eq_left (hn ha)]
  have hd : opp hn ⟨-a, hn ha⟩ = ⟨a, ha⟩ := Subtype.ext (neg_neg _)
  rw [hd, Sym2.eq_swap]; rfl

theorem eq_oppositeQ (hS : IsClosedRootSet d S) (hn : SymmetricRoots S)
    {z : subQ (K := K) F S}
    (hz : z ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S 0)
    (ht : resQ F (Finset.empty_subset S) z = 0) :
    z = oppositeQ S (readPair hn z) := by
  refine oppositeQ_ext hS (readPair_even hn z) hz ht ?_
  intro a b he
  have hb : b = opp hn a := Subtype.ext (eq_neg_of_add_eq_zero_right (mem_mixedPairs.mp he).2)
  rw [readPair, dite_eq_left a.property, hb]

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

/-- The scalar equations imposed by the cubics on root triangles. -/
def Triangle (p : d.RootGroups) (h : p.RootSpaces) (S : Finset F.P) (k : F.P → K) :=
  ∀ ⦃a b c : F.P⦄, a ∈ S → b ∈ S → c ∈ S → a + b + c = 0 →
    k a * bracketCoeff p h b c + k b * bracketCoeff p h c a + k c * bracketCoeff p h a b = 0

/-- Every weight-zero degree-two class has a representative supported on
opposite root pairs. Here the toral primitive is projected to degree one
before lifting, so no inhomogeneous term enters the representative. -/
theorem normal_form (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hS : IsClosedRootSet d S) (hn : SymmetricRoots S)
    {y : (subD p h ht hS).H} (hy : y ∈ Hqw p h ht hS 2 0) :
    ∃ (k : F.P → K) (_ : EvenOn S k)
      (hc : (subD p h ht hS).d (oppositeQ S k) = 0),
      (subD p h ht hS).cls ⟨oppositeQ S k, hc⟩ = y := by
  let E : IsClosedRootSet d ∅ := ⟨Finset.empty_subset _, fun _ ha => (Finset.notMem_empty _ ha).elim⟩
  let i := Finset.empty_subset S
  obtain ⟨z, hz, rfl⟩ := (subD p h ht hS).mem_piece.mp hy
  have hm := resH_maps_Hqw p h ht E hS i 2 0 hy
  rw [Hqw_empty_two_zero_eq_bot p h ht, Submodule.mem_bot] at hm
  change (subD p h ht E).cls ⟨resQ F i z.val, _⟩ = 0 at hm
  obtain ⟨w, hw⟩ := (subD p h ht E).cls_eq_zero_iff.mp hm
  change (subD p h ht E).d w = resQ F i z.val at hw
  have hprim : (subD p h ht E).d (homProj 1 w) = resQ F i z.val := by
    rw [← subD_homProj, hw, homProj_eq_self (resQ_homogeneous i hz.1)]
  have hw0 : homProj 1 w ∈ weightPart F ∅ 0 := by
    intro m _
    exact Finset.sum_eq_zero fun a _ => (Finset.notMem_empty _ a.property).elim
  let u := inclQ F i (homProj 1 w)
  let f := z.val - (subD p h ht hS).d u
  have hf : f ∈ homogeneousSubmodule (SubIndex F S) K 2 ⊓ weightPart F S 0 :=
    Submodule.sub_mem _ hz
      ⟨subD_homogeneous p h ht hS (inclQ_homogeneous i (homProj_mem 1 w)),
       subD_weightPart p h ht hS (inclQ_weightPart i hw0)⟩
  have hft : resQ F i f = 0 := by
    rw [show f = z.val - (subD p h ht hS).d (inclQ F i (homProj 1 w)) from rfl,
      map_sub, ← resQ_d p h ht E hS i, resQ_inclQ, hprim, sub_self]
  have he := eq_oppositeQ hS hn hf hft
  have hc : (subD p h ht hS).d (oppositeQ S (readPair hn f)) = 0 := by
    rw [← he]
    dsimp only [f]
    rw [map_sub, Differential.d_cycle, Differential.sq, sub_self]
  refine ⟨readPair hn f, readPair_even hn f, hc, Eq.symm ?_⟩
  rw [Differential.cls_eq_iff]
  refine ⟨u, ?_⟩
  change _ = z.val - oppositeQ S (readPair hn f)
  rw [← he, show f = z.val - (subD p h ht hS).d u from rfl, sub_sub_cancel]

end
end CharTwo.AstraSprint.Parabolic

