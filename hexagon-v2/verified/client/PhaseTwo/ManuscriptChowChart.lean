import PhaseTwo.ManuscriptChowPrimitive

/-!
# Projective coordinates integral over the parameter line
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
variable [Infinite F] [Algebra F[X] A] [Module.IsTorsionFree F[X] A]

variable {ι : Type} {s : ι → A}

structure Chart (s : ι → A) (T : Finset ι) (j : A) : Prop where
  integral : IsIntegral F[X] j
  sections : ∀ i ∈ T, IsIntegral F[X] (j * s i)
  span : ∃ r : F[X], RegularAtEnds r ∧ ∀ W : Submodule F[X] A, j ∈ W →
    (∀ i ∈ T, j * s i ∈ W) → algebraMap F[X] A r ∈ W

theorem chart (h : ∀ x : A, IsAlgebraic F[X] x) (s : ι → A) (T : Finset ι) :
    ∃ j : A, Chart (F := F) s T j := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1,isIntegral_one,fun _ h => (Finset.notMem_empty _ h).elim,
      1,⟨by rw [eval_one]; exact one_ne_zero,by rw [eval_one]; exact one_ne_zero⟩,
      fun W hj _ => (map_one (algebraMap F[X] A)).symm ▸ hj⟩
  | @insert i T _ ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨v,c,t,ht,hv,hx,he⟩ := step (h (j * s i))
    refine ⟨v*j,hv.mul hj.integral,?_,?_⟩
    · intro l hl
      rw [mul_assoc]
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact hx
      exact hv.mul (hj.sections l hl)
    obtain ⟨r,hr,hs⟩ := hj.span
    refine ⟨r*t,⟨by rw [eval_mul]; exact mul_ne_zero hr.1 ht.1,
      by rw [eval_mul]; exact mul_ne_zero hr.2 ht.2⟩,?_⟩
    intro W hw hW
    have h₁ : v * algebraMap F[X] A r ∈ W := by
      refine hs (W.comap (LinearMap.mulLeft F[X] v)) hw (fun l hl => ?_)
      change v * (j*s l) ∈ W
      rw [← mul_assoc]
      exact hW l (Finset.mem_insert_of_mem hl)
    have h₂ := W.smul_mem r (hW i (Finset.mem_insert_self _ _))
    have h₃ := W.smul_mem c h₁
    rw [Algebra.smul_def] at h₂ h₃
    rw [map_mul,← he,show algebraMap F[X] A r * (v * (j*s i - algebraMap F[X] A c)) =
      algebraMap F[X] A r * (v*j*s i) - algebraMap F[X] A c * (v * algebraMap F[X] A r) by ring]
    exact W.sub_mem h₂ h₃

end
end PhaseTwo.ManuscriptChow
