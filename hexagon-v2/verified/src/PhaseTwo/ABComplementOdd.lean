import PhaseTwo.ABComplementFixed

/-! # Odd cyclic tests for finitely many integer weights -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}


variable (K) [CharP K 2] [IsAlgClosed K]

theorem odd_root {d : ℕ} (hd : d ≠ 0) : ∃ z : Kˣ, z ≠ 1 ∧ z^(2*d+1) = 1 := by
  let n := 2*d+1
  let p := ∑ i ∈ Finset.range n, (X : K[X])^i
  have he : p*(X-C 1) = X^n-C 1 := by rw [map_one]; exact geom_sum_mul _ _
  have hp : p.degree ≠ 0 := by
    intro h
    have hn := natDegree_mul_le (p := p) (q := X-C 1)
    have h0 : p.natDegree ≤ 0 := natDegree_le_iff_degree_le.mpr (by rw [h]; exact le_rfl)
    rw [he,natDegree_X_sub_C,natDegree_X_pow_sub_C] at hn
    unfold n at hn
    omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p hp
  change p.eval z = 0 at hz
  have hq := congrArg (eval z) he
  rw [eval_mul,hz,zero_mul,eval_sub,eval_pow,eval_X,eval_C] at hq
  have hz1 := sub_eq_zero.mp hq.symm
  have nz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (show n ≠ 0 by unfold n; omega)] at hz1
    exact zero_ne_one hz1
  refine ⟨Units.mk0 z nz,?_,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz1)⟩
  intro h1
  have h : z = 1 := congrArg Units.val h1
  rw [h] at hz
  have eq1 : p.eval 1 = 1 := by
    simp only [p,eval_finsetSum,eval_pow,eval_X,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,n,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K 2,zero_mul,zero_add,
      Nat.cast_one]
  exact one_ne_zero (eq1.symm.trans hz)

/-- A single finite-order element of the multiplicative group detects each
nontrivial character in a given finite set. -/
theorem odd_test (E : Finset ℤ) :
    ∃ (n : ℕ) (z : Kˣ), Odd n ∧ z^n = 1 ∧ ∀ d ∈ E, d ≠ 0 → z^d ≠ 1 := by
  let F := E.erase 0
  let D := ∏ d ∈ F, d.natAbs
  have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d h =>
    Int.natAbs_ne_zero.mpr (Finset.mem_erase.mp h).1
  obtain ⟨z,hz,h⟩ := odd_root K hd
  refine ⟨2*D+1,z,⟨D,rfl⟩,h,?_⟩
  intro d hE hne he
  have hpow : z^d.natAbs = 1 := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases le_total 0 d with hs|hs
    · rw [abs_of_nonneg hs,he]
    · rw [abs_of_nonpos hs,zpow_neg,he,inv_one]
  have hD : z^D = 1 := by
    have hh : d.natAbs ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne,hE⟩)
    obtain ⟨q,hq⟩ := hh
    rw [hq,pow_mul,hpow,one_pow]
  rw [pow_succ,mul_comm 2 D,pow_mul,hD,one_pow,one_mul] at h
  exact hz h

end
end PhaseTwo.ABComplement
