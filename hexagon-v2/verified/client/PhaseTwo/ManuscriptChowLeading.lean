import PhaseTwo.ManuscriptChowSlicing

/-!
# Intersection multiplicities at regular and vertical components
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

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

open scoped ENat
variable (S : Submonoid R) {I : Ideal R} {f : R}

/-- Cancellation by the equation of one face, modulo I. -/
def RegularOn (f : R) (I : Ideal R) := ∀ x, f*x ∈ I → x ∈ I

theorem residual_regular (h : RegularOn f I) (n : ℕ) :
    residual (cut I (f^(n+1))) f = cut I (f^n) := by
  ext y
  change f*y ∈ cut I (f^(n+1)) ↔ _
  rw [mem_cut_iff,mem_cut_iff,pow_succ']
  refine exists_congr fun z => ?_
  rw [mul_assoc,← mul_sub]
  exact ⟨h _,I.mul_mem_left f⟩

theorem cut_collapse (I : Ideal R) (f : R) (n : ℕ) :
    cut (cut I (f^(n+1))) f = cut I f := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    simpa only [pow_one] using cut_pow_le I f 1 (n+1) (Nat.succ_le_succ (Nat.zero_le _))
  exact cut_le le_sup_left f

theorem thick_regular (h : RegularOn f I) {k : ℕ} (hk : mass S (cut I f) = k) :
    Slope (thick S f I) k := by
  have hh (n : ℕ) : thick S f I n = ((n*k : ℕ) : ℕ∞) := by
    unfold thick
    induction n with
    | zero =>
      have he : cut I (f^0) = ⊤ := by simp [cut]
      rw [he,mass_top,zero_mul,Nat.cast_zero]
    | succ n ih =>
      rw [mass_split S (cut I (f^(n+1))) f,residual_regular h,cut_collapse,ih,hk,
        Nat.succ_mul,Nat.cast_add]
  exact ⟨k,0,rfl,fun n => ⟨n*k,hh n,by simp⟩⟩

theorem thick_finite (h : mass S I ≠ ⊤) (f : R) : Slope (thick S f I) 0 := by
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp h
  refine ⟨0,k,by simp,fun n => ?_⟩
  have he : thick S f I n ≤ k := hk.symm ▸
    mass_anti S (show I ≤ cut I (f^n) from le_sup_left)
  obtain ⟨z,hz⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (he.trans_lt (ENat.natCast_lt_top _)))
  rw [← hz] at he
  exact ⟨z,hz.symm,by simpa using he,by simp⟩

end
end PhaseTwo.ManuscriptChow
