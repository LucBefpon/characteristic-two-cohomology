import AstraSprint.SL4ConcreteFrame
import AstraSprint.SL4ShortRoots
import AstraSprint.SL4Numerator
import CharTwo.FlagComparison

/-!
Unconditional Lie algebra isomorphism `G.lie ≃ psl₄(K)` and unconditional
Hilbert series / degree theorem for every simply connected reductive group `G`
of type `G₂` in characteristic two.

The frame relations follow directly from `ad(e)² = 0`, the Jacobi identity,
and the short-root triangle `ShortRoots.ofG2` without Chevalley sign
normalization or square-root extraction.
-/
namespace CharTwo.AstraSprint.SL4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.DegreeTable CharTwo.G2SL4 CharTwo.Extension.WeylInvolutions
open CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Extension2C.ParabolicNonzeroWeights
open CharTwo.Extension2C.PoincareAlgebra CharTwo.Extension2C.PoincareOrbits

section Helpers

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

private theorem bracket_eq_ad (x y : G.lie) :
    (restrictedLieOfGroup G).bracket x y = G.model.ad x y :=
  Subtype.ext ((restrictedLieOfGroup_bracket_val G x y).trans (G.model_ad x y).symm)

private theorem ad_self (x : G.lie) : G.model.ad x x = 0 := by
  apply G.model.inj
  rw [G.model.incl_ad, map_zero, CharTwo.twice K]

omit [Algebra.FiniteType K A] in
private theorem rootVec_congr [Infinite K] (p : d.RootGroups) {a b : F.P}
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots) (e : a = b) :
    rootVec p a ha = rootVec p b hb := by
  subst e; rfl

omit [Algebra.FiniteType K A] in
private theorem signedCorootTangent_mem [Infinite K] (p : d.RootGroups)
    {a : F.P} (ha : a ∈ d.signedRoots) :
    signedCorootTangent p a ha ∈ subgroupLie F.T.τ.range := by
  unfold signedCorootTangent
  split_ifs with hap
  · exact (p.root a hap).coroot_mem
  · exact (p.root (-a) ((d.mem_signedRoots a).mp ha |>.resolve_left hap)).coroot_mem

omit [Algebra.FiniteType K A] in
private theorem dChar_signedCorootTangent [Infinite K] (p : d.RootGroups) (hs : d.Signed)
    {a : F.P} (ha : a ∈ d.signedRoots) (b : F.P) :
    F.T.dChar b (signedCorootTangent p a ha) = (Lattice.pair b (signedCoroot d a) : K) := by
  unfold signedCorootTangent
  by_cases hap : a ∈ d.roots
  · rw [dite_eq_left hap, signedCoroot_of_mem_roots d hap]
    exact (p.root a hap).coroot_pair b
  · rw [dite_eq_right hap]
    have hna : -a ∈ d.roots := (d.mem_signedRoots a).mp ha |>.resolve_left hap
    have hcast : (Lattice.pair b (signedCoroot d a) : K) = (Lattice.pair b (d.coroot (-a)) : K) := by
      rw [signedCoroot_of_neg_mem_roots hs hna, pair_neg, Int.cast_neg, CharTwo.neg_eq]
    rw [hcast]
    exact (p.root (-a) hna).coroot_pair b

private theorem ee_of_shortRoots [Infinite K] (p : d.RootGroups) (h : p.RootSpaces)
    (D : ShortRoots d) (i j : I) :
    G.model.ad (rootVec p (D.a i) (D.mem i)) (rootVec p (D.a j) (D.mem j)) = 0 := by
  by_cases hij : i = j
  · subst hij
    exact ad_self _
  · have hr : D.a j - D.a i ∈ d.signedRoots := D.diff j i (Ne.symm hij)
    have hu : D.a i ∈ d.signedRoots := D.mem i
    have hadd_eq : (D.a j - D.a i) + D.a i = D.a j := sub_add_cancel (D.a j) (D.a i)
    have hru : (D.a j - D.a i) + D.a i ∈ d.signedRoots := hadd_eq.symm ▸ D.mem j
    have hav := D.avoid i j i hij hij
    have hsub : (D.a j - D.a i) - D.a i ∉ d.signedRoots := by
      intro hm
      have hneg := d.signed_neg hm
      have heq : -((D.a j - D.a i) - D.a i) = D.a i - D.a j + D.a i := by abel
      rw [heq] at hneg
      exact hav.2 hneg
    have hne : D.a j - D.a i ≠ D.a i := by
      intro he
      apply hav.1
      have : D.a i - D.a j + D.a i = D.a i - (D.a j - D.a i) := by abel
      rw [this, he, sub_self]
    have hodd : Odd (Lattice.pair (D.a j - D.a i) (signedCoroot d (D.a i))) := by
      rw [Lattice.sub_pair, D.pair j i (Ne.symm hij), pair_signedCoroot_self h.support.signed hu]
      exact ⟨-2, by omega⟩
    have hbr : bracketCoeff p h (D.a j - D.a i) (D.a i) ≠ 0 :=
      bracketCoeff_ne_zero_of_sub_not_mem_and_odd p h hr hu hru hsub hne hodd
    have had := ad_rootVec_eq_bracketCoeff p h hr hu hru
    rw [rootVec_congr p hru (D.mem j) hadd_eq, G.model.ad_symm] at had
    have hsq0 : G.model.squareMap (rootVec p (D.a i) hu) = 0 := by
      rw [G.model_rsq]
      exact rootVec_rsq p h hu
    have h2 : G.model.ad (rootVec p (D.a i) hu)
        (G.model.ad (rootVec p (D.a i) hu) (rootVec p (D.a j - D.a i) hr)) = 0 :=
      G.model.ad_sq _ hsq0 _
    rw [had, map_smul] at h2
    exact (smul_eq_zero.mp h2).resolve_left hbr

private theorem xe_of_shortRoots [Infinite K] (p : d.RootGroups) (h : p.RootSpaces)
    (D : ShortRoots d) (i j k : I) :
    G.model.ad
        (G.model.ad (rootVec p (D.a i) (D.mem i))
          (rootVec p (-D.a j) (d.signed_neg (D.mem j))))
        (rootVec p (D.a k) (D.mem k)) =
      (if j = k then rootVec p (D.a i) (D.mem i) else 0) +
      (if i = j then rootVec p (D.a k) (D.mem k) else 0) := by
  have hs := h.support.signed
  by_cases hij : i = j
  · subst hij
    rw [ad_rootVec_neg p h (D.mem i),
      ad_signedCorootTangent p hs (D.mem i) (rootVec_weight p (D.mem k))]
    by_cases hik : i = k
    · subst hik
      rw [Lattice.neg_pair, pair_signedCoroot_self hs (D.mem i),
        Int.cast_neg, Int.cast_ofNat, CharTwo.two_eq_zero, neg_zero, zero_smul,
        ite_eq_left rfl, CharTwo.twice K]
    · rw [Lattice.neg_pair, D.pair k i (Ne.symm hik), neg_neg, Int.cast_one, one_smul,
        ite_eq_right hik, ite_eq_left rfl, zero_add]
  · by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, ite_eq_right hij, add_zero]
      have hjac := G.model.ad_ad (rootVec p (D.a i) (D.mem i))
        (rootVec p (-D.a j) (d.signed_neg (D.mem j))) (rootVec p (D.a j) (D.mem j))
      rw [ee_of_shortRoots p h D i j, map_zero, add_zero,
        G.model.ad_symm (rootVec p (-D.a j) _), ad_rootVec_neg p h (D.mem j),
        G.model.ad_symm (rootVec p (D.a i) _),
        ad_signedCorootTangent p hs (D.mem j) (rootVec_weight p (D.mem i)),
        Lattice.neg_pair, D.pair i j hij, neg_neg, Int.cast_one, one_smul] at hjac
      exact hjac.symm
    · rw [ite_eq_right hjk, ite_eq_right hij, add_zero]
      by_contra hnz
      have hw : F.T.Weight (-(D.a i - D.a j + D.a k))
          (G.model.ad
            (G.model.ad (rootVec p (D.a i) (D.mem i))
              (rootVec p (-D.a j) (d.signed_neg (D.mem j))))
            (rootVec p (D.a k) (D.mem k))) := by
        have h1 := ((rootVec_weight p (D.mem i)).ad
          (rootVec_weight p (d.signed_neg (D.mem j)))).ad (rootVec_weight p (D.mem k))
        have heq : -D.a i + -(-D.a j) + -D.a k = -(D.a i - D.a j + D.a k) := by abel
        rwa [heq] at h1
      obtain ⟨h0, hnot⟩ := D.avoid i j k hij (Ne.symm hjk)
      have hm := (d.mem_signedRoots _).mpr (h.support _ (neg_ne_zero.mpr h0) _ hnz hw)
      exact hnot (by simpa only [neg_neg] using d.signed_neg hm)

end Helpers

section G2Construction

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The short-root presentation frame on `G.lie` for any reductive group of type `G₂`. -/
def g2Frame (red : G.Reductive) (ht : HasType d typeG2)
    (p : d.RootGroups) (h : p.RootSpaces) : Frame (restrictedLieOfGroup G) where
  e i := rootVec p ((ShortRoots.ofG2 red ht).a i) ((ShortRoots.ofG2 red ht).mem i)
  f i := rootVec p (-(ShortRoots.ofG2 red ht).a i) (d.signed_neg ((ShortRoots.ofG2 red ht).mem i))
  ee i j := by
    rw [bracket_eq_ad]
    exact ee_of_shortRoots p h (ShortRoots.ofG2 red ht) i j
  ff i j := by
    rw [bracket_eq_ad]
    exact ee_of_shortRoots p h ((ShortRoots.ofG2 red ht).opposite h.support.signed) i j
  xe i j k := by
    simp only [bracket_eq_ad]
    exact xe_of_shortRoots p h (ShortRoots.ofG2 red ht) i j k
  xf i j k := by
    simp only [bracket_eq_ad]
    let D := ShortRoots.ofG2 red ht
    have hcongr : rootVec p (- -D.a i) (d.signed_neg (d.signed_neg (D.mem i))) =
        rootVec p (D.a i) (D.mem i) :=
      rootVec_congr p _ (D.mem i) (neg_neg (D.a i))
    have hxe := xe_of_shortRoots p h (D.opposite h.support.signed) j i k
    change G.model.ad
        (G.model.ad (rootVec p (-D.a j) (d.signed_neg (D.mem j)))
          (rootVec p (- -D.a i) (d.signed_neg (d.signed_neg (D.mem i)))))
        (rootVec p (-D.a k) (d.signed_neg (D.mem k))) =
      (if i = k then rootVec p (-D.a j) (d.signed_neg (D.mem j)) else 0) +
      (if j = i then rootVec p (-D.a k) (d.signed_neg (D.mem k)) else 0) at hxe
    rw [hcongr, G.model.ad_symm (rootVec p (-D.a j) _)] at hxe
    simpa only [eq_comm (a := j) (b := i)] using hxe
  diag := by
    simp only [bracket_eq_ad]
    let D := ShortRoots.ofG2 red ht
    rw [ad_rootVec_neg p h (D.mem 2), ad_rootVec_neg p h (D.mem 0), ad_rootVec_neg p h (D.mem 1)]
    have hdual : ShortRoots.dual 2 = -(ShortRoots.dual 0 + ShortRoots.dual 1) := by
      funext k; fin_cases k <;> decide
    have hcor : signedCoroot d (D.a 2) =
        -(signedCoroot d (D.a 0) + signedCoroot d (D.a 1)) := by
      change signedCoroot d (ht.rootMap (ShortRoots.v 2)) =
        -(signedCoroot d (ht.rootMap (ShortRoots.v 0)) +
          signedCoroot d (ht.rootMap (ShortRoots.v 1)))
      rw [ShortRoots.signed_coroot red ht 2, ShortRoots.signed_coroot red ht 0,
        ShortRoots.signed_coroot red ht 1, hdual, map_neg, map_add]
    apply sub_eq_zero.mp
    apply F.T.dChar_detect ((subgroupLie _).sub_mem (signedCorootTangent_mem p (D.mem 2))
      ((subgroupLie _).add_mem (signedCorootTangent_mem p (D.mem 0))
        (signedCorootTangent_mem p (D.mem 1))))
    intro b
    rw [map_sub, map_add,
      dChar_signedCorootTangent p h.support.signed (D.mem 2) b,
      dChar_signedCorootTangent p h.support.signed (D.mem 0) b,
      dChar_signedCorootTangent p h.support.signed (D.mem 1) b,
      hcor, pair_neg, Lattice.pair_add, Int.cast_neg, Int.cast_add,
      CharTwo.neg_eq, sub_self]

theorem g2Frame_total (red : G.Reductive) (ht : HasType d typeG2) (sc : SimplyConnected ht)
    (p : d.RootGroups) (h : p.RootSpaces) (ht_sc : F.T.SelfCentralizing) :
    (g2Frame red ht p h).Total := by
  intro S he hf hx
  let D := ShortRoots.ofG2 red ht
  let H (i : I) : G.lie := signedCorootTangent p (D.a i) (D.mem i)
  have hH_mem (i : I) : H i ∈ S := by
    have hxi := hx i i
    change (restrictedLieOfGroup G).bracket
      (rootVec p (D.a i) (D.mem i)) (rootVec p (-D.a i) (d.signed_neg (D.mem i))) ∈ S at hxi
    rwa [bracket_eq_ad, ad_rootVec_neg p h (D.mem i)] at hxi
  have hH_toral (i : I) : H i ∈ subgroupLie F.T.τ.range := signedCorootTangent_mem p (D.mem i)
  have hH_pair (k : Fin 2) (i : I) :
      F.T.dChar (sc.omega k) (H i) = (ShortRoots.dual i k : K) := by
    rw [dChar_signedCorootTangent p h.support.signed (D.mem i)]
    change (Lattice.pair (sc.omega k) (signedCoroot d (ht.rootMap (ShortRoots.v i))) : K) = _
    rw [ShortRoots.signed_coroot red ht i, ht.pair_any_corootMap, Finset.sum_eq_single k]
    · rw [sc.pair_omega k k, ite_eq_left rfl, one_mul]
    · intro j _ hjk
      rw [sc.pair_omega k j, ite_eq_right hjk.symm, zero_mul]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have htoral_le : subgroupLie F.T.τ.range ≤ S := by
    intro v hv
    let x₀ : K := F.T.dChar (sc.omega 0) v
    let x₁ : K := F.T.dChar (sc.omega 1) v
    let w : G.lie := (x₀ + x₁) • H 0 + x₁ • H 1
    have hw_toral : w ∈ subgroupLie F.T.τ.range :=
      (subgroupLie _).add_mem ((subgroupLie _).smul_mem _ (hH_toral 0))
        ((subgroupLie _).smul_mem _ (hH_toral 1))
    have hw_S : w ∈ S :=
      S.add_mem (S.smul_mem _ (hH_mem 0)) (S.smul_mem _ (hH_mem 1))
    have hdiff_toral : v - w ∈ subgroupLie F.T.τ.range := (subgroupLie _).sub_mem hv hw_toral
    have h0 : F.T.dChar (sc.omega 0) (v - w) = 0 := by
      rw [map_sub, map_add, map_smul, map_smul, hH_pair 0 0, hH_pair 0 1]
      have hd00 : ShortRoots.dual 0 0 = 1 := rfl
      have hd10 : ShortRoots.dual 1 0 = 1 := rfl
      rw [hd00, hd10, Int.cast_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        add_assoc, CharTwo.twice K, add_zero, sub_self]
    have h1 : F.T.dChar (sc.omega 1) (v - w) = 0 := by
      rw [map_sub, map_add, map_smul, map_smul, hH_pair 1 0, hH_pair 1 1]
      have hd01 : ShortRoots.dual 0 1 = 0 := rfl
      have hd11 : ShortRoots.dual 1 1 = 3 := rfl
      have h3 : ((3 : ℤ) : K) = 1 := by
        rw [show (3 : ℤ) = (2 : ℤ) + 1 by decide, Int.cast_add, Int.cast_ofNat, Int.cast_one,
          CharTwo.two_eq_zero, zero_add]
      rw [hd01, hd11, Int.cast_zero, h3, smul_eq_mul, smul_eq_mul, mul_zero, mul_one,
        zero_add, sub_self]
    have hvw : v - w = 0 := by
      apply F.T.dChar_detect hdiff_toral
      intro a
      change F.T.differentialAt (v - w) hdiff_toral a = 0
      have ha : a ∈ Submodule.span ℤ (Set.range sc.omega) := by rw [sc.span_omega]; trivial
      induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        fin_cases k
        · exact h0
        · exact h1
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul n x _ hx => rw [map_zsmul, hx, smul_zero]
    rwa [sub_eq_zero.mp hvw]
  have hroot_mem : ∀ (r : F.P) (hr : r ∈ d.signedRoots), rootVec p r hr ∈ S := by
    intro r hr
    rcases D.cover r hr with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact he i
    · exact hf i
    · have hw : F.T.Weight (-(D.a i - D.a j))
          (G.model.ad (rootVec p (D.a i) (D.mem i))
            (rootVec p (-D.a j) (d.signed_neg (D.mem j)))) := by
        have h1 := (rootVec_weight p (D.mem i)).ad (rootVec_weight p (d.signed_neg (D.mem j)))
        have heq : -D.a i + -(-D.a j) = -(D.a i - D.a j) := by abel
        rwa [heq] at h1
      obtain ⟨c, hc, _⟩ := rootVec_unique_scalar p h hr hw
      have hne0 : G.model.ad (rootVec p (D.a i) (D.mem i))
          (rootVec p (-D.a j) (d.signed_neg (D.mem j))) ≠ 0 := by
        intro h0
        have hxe := xe_of_shortRoots p h D i j j
        rw [h0, G.model.ad_symm 0, map_zero, ite_eq_left rfl, ite_eq_right hij, add_zero] at hxe
        exact rootVec_ne p h (D.mem i) hxe.symm
      have hc0 : c ≠ 0 := fun h0 => hne0 (by rw [hc, h0, zero_smul])
      have hxij : G.model.ad (rootVec p (D.a i) (D.mem i))
          (rootVec p (-D.a j) (d.signed_neg (D.mem j))) ∈ S := by
        have hv := hx i j
        change (restrictedLieOfGroup G).bracket _ _ ∈ S at hv
        rwa [bracket_eq_ad] at hv
      have hsm : c⁻¹ • (c • rootVec p (D.a i - D.a j) hr) ∈ S := by
        rw [← hc]
        exact S.smul_mem c⁻¹ hxij
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
  rw [eq_top_iff, ← subLie_signedRoots_eq_top p h ht_sc, subLie, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  cases k with
  | inl m => exact htoral_le (toralVec_mem F m)
  | inr r => exact hroot_mem r.val r.property

theorem g2_finrank (red : G.Reductive) (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    Module.finrank K G.lie = 14 := by
  obtain ⟨rank, _⟩ := root_structure K G red F d
  have hrank : F.rank = 2 := by
    have h1 := sc.weightEquiv.finrank_eq
    change Module.finrank ℤ (Fin F.rank → ℤ) = Module.finrank ℤ (Fin 2 → ℤ) at h1
    simpa only [Module.finrank_fin_fun] using h1
  rw [rank.dimension, hrank, ht.N_eq red, typeG2_N]

/-- Unconditional Lie algebra isomorphism `G.lie ≃ psl₄(K)` for any simply connected
reductive group `G` of type `G₂` over an algebraically closed field of characteristic two. -/
def lieIsoPsl4_of_G2 (red : G.Reductive) (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    LieIsoPsl4 G :=
  let ⟨rank, hd⟩ := root_structure K G red F d
  letI : IsDomain A := red.domain
  let p : d.RootGroups := rank.rootGroups hd
  let h : p.RootSpaces := rank.spaces hd
  Concrete.toPsl4 K G (g2Frame red ht p h) (g2Frame_total red ht sc p h rank.central)
    (g2_finrank red ht sc)

/-- Unconditional Hilbert series, explicit numerator, and cone degree for every
abstract simply connected reductive group of type `G₂` in characteristic two. -/
theorem explicit_G2 (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    hilbSeries G.internalGrading = hilbSeries (G2SL4.SL4.group K).internalGrading ∧
    (1 - seriesT ^ 2) ^ 8 * hilbSeries G.internalGrading =
      ofPoly (numerator.map (Nat.castRingHom ℤ)) ∧
    HasConeDegree (coneGradingReg G) 8 14 :=
  explicit_G2_of_iso K G red ht sc (lieIsoPsl4_of_G2 red ht sc)

end G2Construction

end
end CharTwo.AstraSprint.SL4
