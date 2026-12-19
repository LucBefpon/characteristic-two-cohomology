import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Leading coefficients for arbitrary-rank free modules over a PID

For a submodule of the direct sum with a totally ordered basis, fix
a leading position. The possible coefficients at that position form
an ideal. Choose one element realizing its generator whenever this
ideal is nonzero. The resulting vectors are independent.
-/
namespace CharTwo.Family
noncomputable section
open Module Submodule.IsPrincipal
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {B M ι : Type*} [CommRing B] [AddCommGroup M] [Module B M]

namespace Leading
variable [LinearOrder ι] (f : M →ₗ[B] ι →₀ B)


def stage (i : ι) : Submodule B M where
  carrier := {x | ∀ j, i < j → f x j = 0}
  zero_mem' _ _ := by rw [map_zero,Finsupp.zero_apply]
  add_mem' hx hy j hj := by rw [map_add,Finsupp.add_apply,hx j hj,hy j hj,zero_add]
  smul_mem' a x hx j hj := by rw [map_smul,Finsupp.smul_apply,hx j hj,smul_zero]

def position (i : ι) : M →ₗ[B] B := (Finsupp.lapply i).comp f

def coefficients (i : ι) : Ideal B := (stage f i).map (position f i)

variable [IsPrincipalIdealRing B]

abbrev Pivot := {i // generator (coefficients f i) ≠ 0}

theorem obtain_pivot (i : Pivot f) :
    ∃ x ∈ stage f i.val, f x i.val = generator (coefficients f i.val) :=
  generator_mem (coefficients f i.val)

def vector (i : Pivot f) : M := (obtain_pivot f i).choose

theorem at_position (i : Pivot f) : f (vector f i) i.val = generator (coefficients f i.val) :=
  (obtain_pivot f i).choose_spec.2

theorem above (i : Pivot f) (j : ι) (h : i.val < j) : f (vector f i) j = 0 :=
  (obtain_pivot f i).choose_spec.1 j h

theorem independent [IsDomain B] : LinearIndependent B (vector f) := by
  classical
  apply linearIndependent_iff'.mpr
  intro t c he i hi
  by_contra hn
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image (t.filter fun j => c j ≠ 0) Subtype.val
    ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  have hc := (Finset.mem_filter.mp hp).2
  have he' := congrArg (position f p.val) he
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem p (Finset.mem_filter.mp hp).1] at he'
  · rw [map_smul,smul_eq_mul] at he'
    change c p * f (vector f p) p.val = 0 at he'
    rw [at_position] at he'
    exact (mul_ne_zero hc p.prop) he'
  · intro j hj hjp
    rw [map_smul]
    by_cases hz : c j = 0
    · rw [hz,zero_smul]
    have hlt : j.val < p.val := lt_of_le_of_ne
      (hmax j (Finset.mem_filter.mpr ⟨hj,hz⟩)) (fun h => hjp (Subtype.ext h))
    change c j • f (vector f j) p.val = 0
    rw [above f j p.val hlt,smul_zero]

end Leading
end
end CharTwo.Family
