import CharTwo.LocalTorusContraction

/-!
# Closed subgroups from cocharacter contractions

Diagonal weights in the coordinate ring give explicit equations for
the contracted subgroup. Its product with the torus is closed and
connected, and the products from opposite cocharacters meet exactly
in the torus.
-/
namespace CharTwo.AffineGroup.Torus
open Polynomial CharTwo.Lattice
open scoped Pointwise
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r) {η : Lattice r} {x : G.Point K}

theorem flow_weight {i : Lattice r} {a : A} (ha : a ∈ T.testWeights.eig G.diagonal i)
    (η : Lattice r) (z : Kˣ) (x : G.Point K) :
    (T.flow η z x).eval a - G.ε a =
      (↑((z ^ Lattice.pair i η)⁻¹) : K) * (x.eval a - G.ε a) := by
  have hh (y : G.Point K) : (T.flow η z y).eval a =
      (↑((z ^ Lattice.pair i η)⁻¹) : K) * y.eval a := by
    have he := T.test_eig_iff.mp ha (cocharacter η z)⁻¹
    rw [map_inv,G.diagonal_apply,character_inv,character_pair] at he
    rw [flow,Hom.point_eval,he,map_smul,smul_eq_mul]
  have he := hh 1
  rw [map_one,Point.one_eval,Algebra.algebraMap_self_apply] at he
  rw [mul_sub,← he,hh]

theorem rising_test :
    x ∈ T.rising η ↔ ∀ (i : Lattice r) (a : A), a ∈ T.testWeights.eig G.diagonal i →
      0 ≤ Lattice.pair i η → x.eval a = G.ε a := by
  constructor
  · intro h i a ha hn
    obtain ⟨p,hp,he⟩ := (show T.Collapses η x from h) a
    apply sub_eq_zero.mp
    apply poly_nonpositive (p - C (G.ε a)) _ hn (by rw [eval_sub,eval_C,hp,sub_self])
    intro z
    rw [eval_sub,eval_C,he,T.flow_weight ha,zpow_zero,Units.val_one,one_mul,← mul_assoc,
      ← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
  intro h
  have ex (i : Lattice r) (a : A) (ha : a ∈ T.testWeights.eig G.diagonal i) :
      ∃ p : K[X], p.eval 0 = G.ε a ∧ ∀ z : Kˣ, p.eval (z : K) = (T.flow η z x).eval a := by
    rcases le_or_gt 0 (Lattice.pair i η) with hi|hi
    · refine ⟨C (G.ε a),eval_C,fun z => ?_⟩
      have he := T.flow_weight ha η z x
      rw [h i a ha hi,sub_self,mul_zero] at he
      rw [eval_C,sub_eq_zero.mp he]
    refine ⟨X^(-Lattice.pair i η).toNat * C (x.eval a - G.ε a) + C (G.ε a),?_,fun z => ?_⟩
    · rw [eval_add,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul,zero_add,eval_C]
    · rw [eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_C,← Units.val_pow_eq_pow_val,
        ← zpow_natCast,Int.toNat_of_nonneg (by omega : -Lattice.pair i η ≥ 0),
        zpow_neg,← T.flow_weight ha,sub_add_cancel]
  intro a
  let s := T.diagonal_split
  choose p hp he using fun i => ex i _ (s.weight_proj i a)
  refine ⟨∑ i ∈ s.support a, p i,?_,fun z => ?_⟩
  · rw [eval_finsetSum]
    exact (Finset.sum_congr rfl fun i _ => hp i).trans (by rw [← map_sum,s.sum_proj])
  · rw [eval_finsetSum]
    exact (Finset.sum_congr rfl fun i _ => he i z).trans (by rw [← map_sum,s.sum_proj])

theorem rising_closed (η : Lattice r) : G.Closed (T.rising η : Set (G.Point K)) := by
  apply closed_of_test
  intro x hx
  refine T.rising_test.mpr fun i a ha hi => sub_eq_zero.mp ?_
  have h := hx (a - algebraMap K A (G.ε a)) (fun y hy => by
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,T.rising_test.mp hy i a ha hi,
      sub_self])
  rwa [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply] at h

def half (η : Lattice r) : Subgroup (G.Point K) := T.τ.range ⊔ T.rising η

omit [Infinite K] in
theorem torus_half (η : Lattice r) : T.τ.range ≤ T.half η := le_sup_left
omit [Infinite K] in
theorem rising_half (η : Lattice r) : T.rising η ≤ T.half η := le_sup_right

omit [Infinite K] in
theorem half_mem : x ∈ T.half η ↔ ∃ t ∈ T.τ.range, ∃ u ∈ T.rising η, t*u = x := by
  change x ∈ ((T.τ.range ⊔ T.rising η : Subgroup (G.Point K)) : Set (G.Point K)) ↔ _
  rw [(T.rising_normal η).product]
  rfl

theorem half_connected (η : Lattice r) : G.Connected (T.half η : Set (G.Point K)) :=
  Hull.connected_sup T.connected_points (T.rising_connected η)

omit [Infinite K] in
theorem half_closed [IsAlgClosed K] [Algebra.FiniteType K A] (η : Lattice r) :
    G.Closed (T.half η : Set (G.Point K)) :=
  (T.rising_normal η).closed_sup T.closed T.connected_points (T.rising_closed η)
    (T.rising_connected η)

omit [Infinite K] in
theorem half_limit (h : x ∈ T.half η) :
    ∃ t ∈ T.τ.range, ∀ a : A, ∃ p : K[X], p.eval 0 = t.eval a ∧
      ∀ z : Kˣ, p.eval (z : K) = (T.flow η z x).eval a := by
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp h
  refine ⟨t,ht,fun a => ?_⟩
  obtain ⟨p,hp,he⟩ := (show T.Collapses η u from hu) (G.regularL t⁻¹ a)
  refine ⟨p,?_,fun z => ?_⟩
  · rw [hp,← G.regular_one,G.regular_left,inv_inv,mul_one,G.regular_apply]
  · rw [he,← G.regular_apply,G.regular_left,inv_inv,map_mul,T.flow_fixed _ _ ht,G.regular_apply]

theorem half_intersection (η : Lattice r) : T.half η ⊓ T.half (-η) = T.τ.range := by
  refine le_antisymm (fun x hx => ?_) (le_inf (T.torus_half η) (T.torus_half (-η)))
  obtain ⟨t,ht,he⟩ := T.half_limit hx.1
  obtain ⟨_,_,hf⟩ := T.half_limit hx.2
  have hh : x = t := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    obtain ⟨p,hp,ep⟩ := he a
    obtain ⟨q,_,eq⟩ := hf a
    have hn : p.natDegree = 0 := by
      by_cases hz : p = 0
      · rw [hz,natDegree_zero]
      have hd := poly_reciprocal_degree (m := 0) (q := q) hz (fun z => by
        rw [ep,eq,T.flow_reverse,zpow_zero,Units.val_one,one_mul])
      omega
    have ha := ep 1
    rw [T.flow_one] at ha
    rw [← ha,← hp,eq_C_of_natDegree_eq_zero hn,eval_C,eval_C]
  rwa [hh]

end
end CharTwo.AffineGroup.Torus
