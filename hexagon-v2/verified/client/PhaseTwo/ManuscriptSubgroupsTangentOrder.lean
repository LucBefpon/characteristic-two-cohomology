import PhaseTwo.ManuscriptSubgroups

/-! # Corollary 10.3, lifting points and their top coefficients -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets PhaseTwo.ManuscriptBound
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] {n : ℕ}

/-- Smoothness is needed only in the form of lifting jets through
a given point. -/
def SmoothAt (a : R →ₐ[K] K) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (d : R →ₐ[K] Trunc K n),
    (origin K K (by omega : 0 < n)).comp d = a →
      ∃ D : R →ₐ[K] Trunc K (n+1), (truncate K n).comp D = d

theorem SmoothAt.of_smooth (a : R →ₐ[K] K) {G : AffineGroup K R} (h : G.Smooth) :
    SmoothAt a := by
  intro n hn d _
  exact h _ (truncate_surjective _) (truncate_kernel (by omega : 0 < n)) d

namespace Jet
open Polynomial

def bump (K : Type) [Field K] (n : ℕ) : K →ₗ[K] Trunc K (n+1) :=
  (cut K (n+1)).toLinearMap.comp (monomial n)

theorem read_bump {i : ℕ} (hi : i < n+1) (a : K) :
    read K K (n+1) i (bump K n a) = if i = n then a else 0 := by
  rw [bump,LinearMap.comp_apply,AlgHom.toLinearMap_apply,read_cut hi,coeff_monomial]
  by_cases h : i = n
  · rw [h,Finsupp.single_eq_same,ite_eq_left rfl]
  rw [Finsupp.single_eq_of_ne h,ite_eq_right h]

theorem bump_injective (n : ℕ) : Function.Injective (bump K n) := by
  intro a b h
  have he := congrArg (read K K (n+1) n) h
  simpa only [read_bump (Nat.lt_succ_self n),ite_true] using he

theorem truncate_bump (n : ℕ) (a : K) : truncate K n (bump K n a) = 0 := by
  apply read_ext (K := K)
  intro i hi
  rw [read_truncate hi,read_bump (by omega : i < n+1),ite_eq_right hi.ne,map_zero]

theorem origin_bump (hn : 0 < n) (a : K) :
    origin K K (Nat.succ_pos n) (bump K n a) = 0 := by
  rw [← read_origin,read_bump (Nat.succ_pos n),ite_eq_right hn.ne]

end Jet

end
end PhaseTwo.ManuscriptSubgroups
