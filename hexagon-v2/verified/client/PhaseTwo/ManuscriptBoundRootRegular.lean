import PhaseTwo.ManuscriptBoundRootProjection

/-! # Corollary 10.3, regular elements for the adjoint representation -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

variable [Algebra.FiniteType K A] [Infinite K] (T : G.Torus r)
  {v w : G.lie} {a : Lattice r} {t : TorusPoints K r}

/- Use the adjoint decomposition and finite basis in arbitrary
characteristic in the regular-element test of SymbolTorusRegular. -/

omit [Infinite K] in
def lie_basis (G : AffineGroup K A) : Module.Basis (Fin (Module.finrank K G.lie)) K G.lie := by
  let := finiteLie G
  exact Module.finBasis K G.lie

theorem ad_split : T.testWeights.Split G.localAction := by
  classical
  intro x
  obtain ⟨S,v,hv,he⟩ := ad_expansion T x
  refine ⟨S,fun i => if i ∈ S then v i else 0,fun i => ?_,fun i hi => ite_eq_right hi,?_⟩
  · dsimp only
    split
    · next hi => exact T.test_eig_iff.mpr (hv i hi).1
    · exact Submodule.zero_mem _
  exact (Finset.sum_congr rfl (fun i hi => ite_eq_left hi)).trans he

open Classical in
def adSupport : Finset (Lattice r) :=
  Finset.univ.biUnion (fun i => (ad_split T).support ((lie_basis G) i))

theorem weight_mem (hw : T.Weight a v) (hn : v ≠ 0) : a ∈ (adSupport T) := by
  classical
  by_contra ha
  apply hn
  have he : (ad_split T).proj a v = v := (ad_split T).proj_same (T.test_eig_iff.mpr hw)
  rw [← he,← (lie_basis G).sum_repr v,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hz : (ad_split T).proj a ((lie_basis G) i) = 0 :=
    (ad_split T).zero_outside (fun hh => ha (Finset.mem_biUnion.mpr ⟨i,hi,hh⟩))
  rw [map_smul,hz,smul_zero]

theorem regular_test : ∃ b : A, (∃ t, (T.τ t).eval b ≠ 0) ∧
    ∀ t, (T.τ t).eval b ≠ 0 → T.RegularAd t := by
  classical
  let := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (T.τ.range : Set (G.Point K))
  let _ : I.IsPrime := T.connected_points.prime
  choose c hc using T.character_regular
  let S := (adSupport T).erase 0
  let b := ∏ i ∈ S, (c i - 1)
  refine ⟨b,?_,?_⟩
  · by_contra! h
    have hb : b ∈ I := by
      rintro _ ⟨u,rfl⟩
      exact h u
    obtain ⟨i,hi,he⟩ := Ideal.IsPrime.prod_mem_iff.mp hb
    obtain ⟨u,hu⟩ := Lattice.separate (K := K) (Finset.mem_erase.mp hi).1
    have hz := he (T.τ u) ⟨u,rfl⟩
    rw [map_sub,map_one,hc,sub_eq_zero] at hz
    exact hu (Units.ext (by rw [hz,character_zero,Units.val_one]))
  intro t ht a v hw hn ha he
  apply ht
  rw [show b = _ from rfl,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha,weight_mem T hw hn⟩)
    (by rw [map_sub,map_one,hc,he,sub_self])

theorem regular_fixed (h : T.RegularAd t) (hv : localAd (T.τ t) v = v) : T.Weight 0 v := by
  intro u
  rw [character_zero,Units.val_one,one_smul,← (ad_split T).sum_proj v,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hw : T.Weight a ((ad_split T).proj a v) := T.test_eig_iff.mp ((ad_split T).weight_proj _ _)
  by_cases hn : (ad_split T).proj a v = 0
  · rw [hn,map_zero]
  have ha : a = 0 := by
    by_contra ha
    apply h a _ hw hn ha
    have he := (ad_split T).torus_proj (t := T.τ t) ⟨t,rfl⟩ a v
    change (ad_split T).proj a (localAd (T.τ t) v) = T.χ a (T.τ t) • _ at he
    rw [hv,T.χ_apply] at he
    exact smul_left_injective K hn (he.symm.trans (one_smul K _).symm)
  rw [hw,ha,character_zero,Units.val_one,one_smul]

theorem ad_delta_zero (hw : w ∈ subgroupLie T.τ.range)
    (he : -v + w + localAd (T.τ t) v = 0) : w = 0 := by
  let P := (ad_split T).proj 0
  have hw' : P w = w := (ad_split T).proj_same
    (T.test_eig_iff.mpr (T.tangent_weight_zero hw))
  have hh := (ad_split T).torus_proj (t := T.τ t) ⟨t,rfl⟩ 0 v
  change P (localAd (T.τ t) v) = T.χ 0 (T.τ t) • P v at hh
  rw [T.χ_apply,character_zero,Units.val_one,one_smul] at hh
  have hz := congrArg P he
  rw [map_add,map_add,map_neg,hw',hh,map_zero,add_comm (-P v),add_assoc,neg_add_cancel,add_zero]
    at hz
  exact hz

end
end PhaseTwo.ManuscriptBound
