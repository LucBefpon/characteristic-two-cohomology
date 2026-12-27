import PhaseTwo.Parity
import Mathlib.RingTheory.Polynomial.Content

/-!
# A finite projective chart for a zero-cycle family
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Polynomial
variable [Algebra R A] [IsNoetherianRing R]

theorem stable_integral {v : A} {M : Submodule R A} (hm : M.FG) (ho : 1 ∈ M)
    (hv : ∀ a ∈ M, v*a ∈ M) : IsIntegral R v := by
  let U := Algebra.adjoin R ({v} : Set A)
  have hu : U.toSubmodule ≤ M := by
    intro a ha
    have ht : ∀ b ∈ M, a*b ∈ M := by
      change a ∈ Algebra.adjoin R ({v} : Set A) at ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact hv
      | algebraMap r => exact fun b hb => (Algebra.smul_def r b) ▸ M.smul_mem r hb
      | add x y _ _ hx hy =>
        intro b hb
        rw [add_mul]
        exact M.add_mem (hx b hb) (hy b hb)
      | mul x y _ _ hx hy =>
        intro b hb
        rw [mul_assoc]
        exact hx _ (hy b hb)
    simpa only [mul_one] using ht 1 ho
  let := Module.Finite.of_fg hm
  let : Module.Finite R U.toSubmodule :=
    Module.Finite.of_injective (Submodule.inclusion hu) (Submodule.inclusion_injective hu)
  exact IsIntegral.of_mem_of_fg U (Module.Finite.iff_fg.mp inferInstance) v
    (Algebra.subset_adjoin rfl)

/-- A divided difference gives an integral multiple of the inverse. This
works also when the family has nilpotents or more than one component. -/
theorem scaled_inverse {x : A} {p : R[X]} (h : aeval x p = 0) (c : R) :
    ∃ v : A, IsIntegral R v ∧ IsIntegral R (v*x) ∧
      v * (x - algebraMap R A c) = algebraMap R A (p.eval c) := by
  obtain ⟨q,hq⟩ := (show X - C c ∣ p - C (p.eval c) from X_sub_C_dvd_sub_C_eval)
  let v := -aeval x q
  have he : v * (x - algebraMap R A c) = algebraMap R A (p.eval c) := by
    have hp := congrArg (aeval x) hq
    rw [map_sub,map_mul,map_sub,aeval_X,aeval_C,aeval_C,h,zero_sub] at hp
    rw [← neg_inj, hp]
    unfold v
    ring
  have ht : v*x = algebraMap R A (p.eval c) + algebraMap R A c * v := by
    rw [← he]; ring
  let n := q.natDegree
  let M := Submodule.span R (↑((Finset.range (n+1)).image (fun i : ℕ => x^i)) : Set A)
  have hp (i : ℕ) (hi : i ≤ n) : x^i ∈ M :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
  have hv : v ∈ M := by
    apply M.neg_mem
    rw [q.as_sum_range,map_sum]
    apply M.sum_mem
    intro i hi
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,← Algebra.smul_def]
    exact M.smul_mem _ (hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hb (i : ℕ) (hi : i ≤ n) : v * x^i ∈ M := by
    induction i with
    | zero => rwa [pow_zero,mul_one]
    | succ i ih =>
      rw [pow_succ',← mul_assoc,ht,add_mul,mul_assoc _ v,← Algebra.smul_def,← Algebra.smul_def]
      exact M.add_mem (M.smul_mem _ (hp _ (by omega))) (M.smul_mem _ (ih (by omega)))
  have hn : IsIntegral R v := by
    apply stable_integral (M := M) (Submodule.fg_span (Finset.finite_toSet _)) (by simpa using hp 0 (Nat.zero_le _))
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    | zero => rw [mul_zero]; exact M.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact M.add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact M.smul_mem _ ha
  exact ⟨v,hn,by rw [ht]; exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul hn),he⟩

end
end PhaseTwo.ManuscriptChow
