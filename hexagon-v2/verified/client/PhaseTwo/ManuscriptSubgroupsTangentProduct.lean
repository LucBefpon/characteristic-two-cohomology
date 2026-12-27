import PhaseTwo.ManuscriptSubgroupsTangentOrder

/-! # Corollary 10.3, products and differences of lifts -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets PhaseTwo.ManuscriptBound
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] {n : ℕ}

namespace Jet

theorem bump_mul (n : ℕ) (a : K) (x : Trunc K (n+1)) :
    bump K n a * x = bump K n (origin K K (Nat.succ_pos n) x * a) := by
  apply read_ext (K := K)
  intro i hi
  rw [read_mul hi,read_bump hi]
  by_cases h : i = n
  · subst i
    rw [ite_eq_left rfl,Finset.sum_eq_single_of_mem (n,0) (Finset.mem_antidiagonal.mpr (add_zero n))]
    · rw [read_bump hi,ite_eq_left rfl,read_origin (Nat.succ_pos n),mul_comm]
    intro j hj hne
    have he := Finset.mem_antidiagonal.mp hj
    have hn : j.1 ≠ n := by
      intro h
      exact hne (Prod.ext h (by dsimp;omega))
    rw [read_bump (by omega : j.1 < n+1),ite_eq_right hn,zero_mul]
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro j hj
  have he := Finset.mem_antidiagonal.mp hj
  rw [read_bump (by omega : j.1 < n+1),ite_eq_right (by omega : j.1 ≠ n),zero_mul]

theorem bumped_mul (hn : 0 < n) (x y : Trunc K (n+1)) (a b : K) :
    (x + bump K n a) * (y + bump K n b) =
      x*y + bump K n (origin K K (Nat.succ_pos n) x * b + origin K K (Nat.succ_pos n) y * a) := by
  rw [add_mul,mul_add,mul_add,mul_comm x (bump K n b),bump_mul,bump_mul,bump_mul,
    origin_bump hn,zero_mul,map_zero,add_zero,map_add,add_assoc]

theorem changed {x y : Trunc K (n+1)} (h : truncate K n x = truncate K n y) :
    x + bump K n (read K K (n+1) n y - read K K (n+1) n x) = y := by
  apply read_ext (K := K)
  intro i hi
  rw [map_add,read_bump hi]
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h'|h'
  · rw [h',ite_eq_left rfl,add_sub_cancel]
  rw [ite_eq_right h'.ne,add_zero,← read_truncate h',← read_truncate h',h]

def change (d e : R →ₐ[K] Trunc K (n+1)) : R →ₗ[K] K :=
  (read K K (n+1) n).comp e.toLinearMap - (read K K (n+1) n).comp d.toLinearMap

theorem changes {d e : R →ₐ[K] Trunc K (n+1)}
    (h : (truncate K n).comp d = (truncate K n).comp e) (r : R) :
    d r + bump K n (change d e r) = e r := changed (DFunLike.congr_fun h r)

theorem leibniz {d e : R →ₐ[K] Trunc K (n+1)} (hn : 0 < n)
    (h : (truncate K n).comp d = (truncate K n).comp e) :
    LeibnizAt ((origin K K (Nat.succ_pos n)).comp d) (change d e) := by
  intro x y
  apply bump_injective n
  apply add_left_cancel (a := d (x*y))
  simp only [AlgHom.comp_apply]
  rw [changes h,map_mul,map_mul,← bumped_mul hn,changes h,changes h]

end Jet

end
end PhaseTwo.ManuscriptSubgroups
