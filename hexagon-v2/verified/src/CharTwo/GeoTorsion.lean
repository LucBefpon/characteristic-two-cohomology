import CharTwo.SymbolTorusRegular

/-!
# Odd torsion separates the integral torus characters

This works over every algebraically closed field in characteristic
two. It also detects the weight of a derivation, using only the
torus decomposition of the Lie algebra.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}

open Polynomial CharTwo.Lattice
variable {r : ℕ}

abbrev OddPoint (K : Type) [Field K] (r : ℕ) :=
  {t : TorusPoints K r // ∃ n : ℕ, Odd n ∧ t^n = 1}

theorem character_pow (a : Lattice r) (t : TorusPoints K r) (n : ℕ) :
    character a (t^n) = (character a t)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,character_one]
  | succ n ih => rw [pow_succ,pow_succ,character_mul,ih]

theorem OddPoint.order (t : OddPoint K r) (a : Lattice r) :
    ∃ n : ℕ, Odd n ∧ (character a t.val : K)^n = 1 := by
  obtain ⟨n,ho,h⟩ := t.property
  exact ⟨n,ho,by rw [← Units.val_pow_eq_pow_val,← character_pow,h,character_one,Units.val_one]⟩

variable [IsAlgClosed K] [CharP K 2]

theorem cube : ∃ z : K, z^3 = 1 ∧ z ≠ 1 := by
  have hd : ((X : K[X])^2 + X + 1).degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n := 0)
    have he : ((X : K[X])^2 + X).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
      rw [natDegree_X,natDegree_X_pow];decide
    rw [natDegree_add_eq_left_of_natDegree_lt,he]
    · decide
    rw [natDegree_one,he];decide
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hd
  rw [IsRoot.def,eval_add,eval_add,eval_pow,eval_X,eval_one] at hz
  refine ⟨z,sub_eq_zero.mp ?_,fun he => ?_⟩
  · calc
      _ = (z^2 + z + 1) * (z - 1) := by ring
      _ = 0 := by rw [hz,zero_mul]
  rw [he,one_pow,CharTwo.add_self_eq_zero,zero_add] at hz
  exact one_ne_zero hz

omit [IsAlgClosed K] in
theorem odd_order {x : K} {n : ℕ} (hn : n ≠ 0) (h : x^n = 1) :
    ∃ m : ℕ, Odd m ∧ x^m = 1 := by
  obtain ⟨k,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  refine ⟨m,ho,iterateFrobenius_inj K 2 k ?_⟩
  change (x^m)^(2^k : ℕ) = (1 : K)^(2^k : ℕ)
  rw [← pow_mul,mul_comm,h,one_pow]

theorem odd_powers (n : ℤ) (hn : n ≠ 0) :
    ∃ x : Kˣ, (∃ m : ℕ, Odd m ∧ x^m = 1) ∧ x^n ≠ 1 := by
  obtain ⟨z,hz,h1⟩ := cube (K := K)
  have hp : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z hp
  have ht : w^(n.natAbs*3) = 1 := by rw [pow_mul,hw,hz]
  obtain ⟨m,ho,hm⟩ := odd_order (Nat.mul_ne_zero hp.ne' (by decide)) ht
  have h0 : w ≠ 0 := fun h => zero_ne_one (by rwa [h,zero_pow ho.pos.ne'] at hm)
  let x := Units.mk0 w h0
  refine ⟨x,⟨m,ho,Units.ext (by rw [Units.val_pow_eq_pow_val];exact hm)⟩,fun he => ?_⟩
  have h : x^n.natAbs = 1 := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases le_total 0 n with h|h
    · rw [abs_of_nonneg h,he]
    rw [abs_of_nonpos h,zpow_neg,he,inv_one]
  have h' := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val,Units.val_one] at h'
  exact h1 (hw.symm.trans h')

theorem odd_separate {a b : Lattice r} (h : a ≠ b) :
    ∃ t : OddPoint K r, character a t.val ≠ character b t.val := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨x,⟨m,ho,hm⟩,he⟩ := odd_powers (K := K) _ (sub_ne_zero.mpr hi)
  let t : TorusPoints K r := fun j => if i = j then x else 1
  have ht : t^m = 1 := by
    funext j
    rw [Pi.pow_apply]
    dsimp only [t,Pi.one_apply]
    split <;> simp only [hm,one_pow]
  refine ⟨⟨t,m,ho,ht⟩,fun hh => he ?_⟩
  change character a t = character b t at hh
  rw [show t = _ from rfl,character_coord,character_coord] at hh
  rw [zpow_sub,hh,mul_inv_cancel]

theorem weight_of_odd [Algebra.FiniteType K A] {T : G.Torus r} {a : Lattice r} {v : G.lie}
    (h : ∀ t : OddPoint K r, localAd (T.τ t.val) v = (character a t.val : K) • v) :
    T.Weight a v := by
  have ht (b : Lattice r) : T.ad_split.proj b v ∈ T.testWeights.eig G.localAction a := by
    by_cases he : b = a
    · subst b
      exact T.ad_split.weight_proj _ _
    obtain ⟨t,hu⟩ := odd_separate (K := K) he
    have hp := T.ad_split.torus_proj (t := T.τ t.val) ⟨_,rfl⟩ b v
    change T.ad_split.proj b (localAd (T.τ t.val) v) = T.χ b (T.τ t.val) • T.ad_split.proj b v at hp
    rw [h,map_smul,T.χ_apply] at hp
    have hz : T.ad_split.proj b v = 0 := by
      by_contra hn
      exact hu (Units.ext (smul_left_injective K hn hp.symm))
    rw [hz]
    exact Submodule.zero_mem _
  apply (T.test_eig_iff (π := G.localAction) (i := a) (x := v)).mp
  rw [← T.ad_split.sum_proj v]
  exact Submodule.sum_mem _ fun b _ => ht b

end
end CharTwo.Geometric
