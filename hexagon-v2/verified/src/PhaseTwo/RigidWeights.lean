import PhaseTwo.RigidLift
import CharTwo.VertexOrbitRankRows
import CharTwo.LocalLeviTangent
import AstraSprint.Grading

/-!
# Choosing a negative weight lift, and killing its bracket with the cascade

The lift to Lie G need not be unique. A toral projection argument removes all
weights outside Γ and all weights of the wrong cascade degree. Taking the
bracket with X removes the ambiguity of the lift. This bracket is fixed by the
reduced stabilizer, so the fixed-vector theorem forces it to vanish.
-/

namespace PhaseTwo.Rigid

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open CharTwo.Extension.Splitting CharTwo.Extension.RootWeights
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {red : G.Reductive}
    {w v : G.lie} {r : d.CascadeParameters} {hx : G.rsq r.X = 0}
    {D : G.FirstExt →ₗ[K] G.FirstExt} {m : ℕ}

/-- The allowed weights for a lift of a derivation raising the degree by m. -/
def Supported (d : F.Data) (m : ℕ) (v : G.lie) : Prop :=
  ∀ μ, d.weightProj μ v ≠ 0 → μ ∈ d.Γ ∧ d.degree μ = -(m : ℤ)

theorem Supported.scales (h : Supported d m v) (z : Kˣ) :
    localAd (F.T.τ (cocharacter d.η z))⁻¹ v = (z : K)^m • v := by
  rw [← d.adSplit.sum_proj v, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  change localAd _ (d.weightProj μ v) = _ • d.weightProj μ v
  by_cases hz : d.weightProj μ v = 0
  · rw [hz, map_zero, smul_zero]
  rw [← map_inv, d.weightProj_weight μ v, character_inv, character_pair,
    show Lattice.pair μ d.η = -(m : ℤ) from (h μ hz).2, zpow_neg, inv_inv,
    zpow_natCast, Units.val_pow_eq_pow_val]

theorem Supported.negative (red : G.Reductive) (hm : 0 < m) (h : Supported d m v)
    {μ : F.P} (hμ : d.weightProj μ v ≠ 0) :
    μ ∈ d.signedRoots ∧ μ ∈ d.Γ ∧ d.degree μ ≤ -2 := by
  obtain ⟨hg,he⟩ := h μ hμ
  have hz : μ ≠ 0 := by
    intro h0
    rw [h0,d.degree_zero] at he
    omega
  have hs : μ ∈ d.signedRoots :=
    (d.mem_signedRoots μ).mpr ((d.index_geometry red).1 μ hz _ hμ (d.weightProj_weight μ v))
  obtain ⟨k,hk⟩ := negatedRoots_degree_even d red
    ((mem_negatedRoots_iff_mem_Γ d).mpr ⟨hs,hg⟩)
  exact ⟨hs,hg,by omega⟩

theorem torus_restriction (red : G.Reductive) (r : d.CascadeParameters)
    {μ : F.P} (hμ : μ ∉ d.Γ) :
    ∃ t : TorusPoints K F.rank, localAd (F.T.τ t) r.X = r.X ∧ character μ t ≠ 1 := by
  obtain ⟨e,hw⟩ := d.orbit_expansion red
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) (show μ + d.w₀ μ ≠ 0 from hμ)
  obtain ⟨_,_,hs⟩ := d.longest
  obtain ⟨u,_,hu⟩ := hs t
  refine ⟨t*u,?_,fun h => ht ?_⟩
  · rw [CascadeParameters.X,map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hb : β.val + d.w₀ β.val = 0 := e.root_gamma hw _ β.property
    rw [(r.negative red β).2,character_neg,character_mul,← hu,← character_add,hb,
      character_zero,inv_one,Units.val_one,one_smul]
  · rw [character_add,hu,← character_mul,h,character_zero]

omit [CharP K 2] in
theorem separate_degrees {a : ℤ} (h : a ≠ -(m : ℤ)) :
    ∃ z : Kˣ, (z^a)⁻¹ ≠ z^m := by
  by_contra! he
  have hv : -a - (m : ℤ) = 0 := by
    apply powers_separate (K := K)
    intro z
    rw [zpow_sub,zpow_neg,zpow_natCast,he,mul_inv_cancel]
  omega

variable {n : G.Point K} {hn : n^2 = 1} (o : d.OrbitOnExt red n hn r.X hx)

include o in
theorem separating_torus
    (hdegree : ∀ q x, x ∈ G.FirstExtq q → D x ∈ G.FirstExtq (q + m))
    {μ : F.P} (hμ : ¬(μ ∈ d.Γ ∧ d.degree μ = -(m : ℤ))) :
    ∃ (t : TorusPoints K F.rank) (c : K), c ≠ (character μ t : K) ∧
      ∀ w : G.lie, Lifts red hx D w → ∀ x,
        Cartier.field G (localAd (F.T.τ t) w) (atX red hx x) = c • atX red hx (D x) := by
  by_cases hg : μ ∈ d.Γ
  · obtain ⟨z,hz⟩ := separate_degrees (K := K) (show d.degree μ ≠ -(m : ℤ) from
      fun h => hμ ⟨hg,h⟩)
    refine ⟨(cocharacter d.η z)⁻¹,(z : K)^m,?_,fun w hw x => ?_⟩
    · intro he
      apply hz
      rw [character_inv,character_pair] at he
      exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact he.symm)
    · rw [map_inv]
      exact Lifts.scales o hw hdegree z x
  · obtain ⟨t,ht,hc⟩ := torus_restriction red r hg
    exact ⟨t,1,fun h => hc (Units.ext h.symm),fun w hw x => by
      rw [one_smul]; exact hw.stabilizer ht x⟩

include o in
theorem supported_lift (hv : Lifts red hx D v)
    (hdegree : ∀ q x, x ∈ G.FirstExtq q → D x ∈ G.FirstExtq (q + m)) :
    ∃ w : G.lie, Lifts red hx D w ∧ Supported d m w := by
  classical
  let P (μ : F.P) := μ ∈ d.Γ ∧ d.degree μ = -(m : ℤ)
  have aux (s : Finset F.P) : ∃ w : G.lie, Lifts red hx D w ∧
      ∀ μ, d.weightProj μ w ≠ 0 → d.weightProj μ v ≠ 0 ∧ (μ ∈ s → P μ) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨v,hv,fun _ h => ⟨h,fun h' => (Finset.notMem_empty _ h').elim⟩⟩
    | @insert μ s _ ih =>
      obtain ⟨w,hw,he⟩ := ih
      by_cases hp : P μ
      · refine ⟨w,hw,fun ν hν => ⟨(he ν hν).1,fun h => ?_⟩⟩
        rcases Finset.mem_insert.mp h with rfl | h
        · exact hp
        · exact (he ν hν).2 h
      obtain ⟨t,c,hc,ht⟩ := separating_torus o hdegree hp
      let b := (character μ t : K)
      let w' := (c-b)⁻¹ • (localAd (F.T.τ t) w - b • w)
      have hw' : Lifts red hx D w' := by
        intro x
        unfold w'
        rw [map_smul,map_sub,map_smul,LinearMap.smul_apply,LinearMap.sub_apply,
          LinearMap.smul_apply,ht w hw,hw x,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr hc)]
      have hproj (ν : F.P) : d.weightProj ν w' =
          (c-b)⁻¹ • ((character ν t : K) • d.weightProj ν w - b • d.weightProj ν w) := by
        unfold w'
        rw [map_smul,map_sub,map_smul,d.weightProj_torus,d.weightProj_weight ν w]
      refine ⟨w',hw',fun ν hν => ?_⟩
      have hne : d.weightProj ν w ≠ 0 := by
        intro h
        exact hν (by rw [hproj,h,smul_zero,smul_zero,sub_zero,smul_zero])
      refine ⟨(he ν hne).1,fun h => ?_⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact (hν (by rw [hproj]; unfold b; rw [sub_self,smul_zero])).elim
      · exact (he ν hne).2 h
  obtain ⟨w,hw,he⟩ := aux (d.adSplit.support v)
  refine ⟨w,hw,fun μ hμ => (he μ hμ).2 ?_⟩
  by_contra hn
  apply (he μ hμ).1
  rw [← d.adSplit.sum_proj v, map_sum]
  refine Finset.sum_eq_zero fun ν hν => ?_
  exact d.weightProj_other (fun h => hn (h ▸ hν)) (d.weightProj_weight ν v)

include o in
theorem bracket_zero (hv : Lifts red hx D v) (hm : 0 < m) (hs : Supported d m v) :
    G.model.ad r.X v = 0 := by
  obtain ⟨a,b,_,he⟩ := AstraSprint.Grading.affine_eta red r (Lifts.bracket_fixed o hv)
  apply Subtype.ext
  apply Dual.ext
  intro t
  let l := G.jetCovector t
  have hp : X^(2+m) * C (l (G.model.ad r.X v)) = C (l a) + X^2 * C (l b) := by
    apply poly_units_ext
    intro z
    have hz := congrArg l (he z)
    rw [← AffineGroup.localAd_ad,(r.formulas red).scale,hs.scales,
      G.model.ad_symm, map_smul, G.model.ad_symm, map_smul, map_smul, map_smul,
      smul_eq_mul,smul_eq_mul,
      map_add,map_smul,smul_eq_mul,← mul_assoc,← pow_add] at hz
    simp only [eval_mul,eval_X,eval_C,eval_pow,eval_add]
    exact hz
  have ht := congrArg (fun p : K[X] => p.coeff (2+m)) hp
  change l (G.model.ad r.X v) = 0
  simpa only [coeff_mul_C,coeff_X_pow,coeff_add,coeff_C,ite_true,
    ite_eq_right (show 2+m ≠ 0 by omega),ite_eq_right (show 2+m ≠ 2 by omega),
    one_mul,zero_mul,add_zero] using ht

end
end PhaseTwo.Rigid
