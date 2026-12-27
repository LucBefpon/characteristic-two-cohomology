import PhaseTwo.GaloisCommutantProduct
import PhaseTwo.GaloisCommutantMinimal

/-! # Every element of a stabilizer field is realized at its geometric label -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable [FiniteDimensional K E]
open scoped Classical

def onOrbit (i : I) (x : s.field i) (j : I) : E :=
  if h : s.index i = s.index j then s.between h x.val else 0

theorem onOrbit_apply (i : I) (x : s.field i) (σ : E ≃ₐ[K] E) :
    s.onOrbit i x (s.move σ i) = σ x.val := by
  rw [onOrbit,dite_eq_left (s.index_move σ i).symm]
  exact s.field_equal (s.between_apply _) _

theorem onOrbit_mem (i : I) (x : s.field i) : s.onOrbit i x ∈ s.coefficients := by
  intro σ j
  by_cases hj : s.index j = s.index i
  · obtain ⟨τ,rfl⟩ := s.mem_orbit.mp (s.index_iff.mp hj)
    rw [← s.move_mul,s.onOrbit_apply,s.onOrbit_apply,AlgEquiv.mul_apply]
  have h : s.index i ≠ s.index (s.move σ j) := by rw [s.index_move]; exact (Ne.symm hj)
  rw [onOrbit,onOrbit,dite_eq_right h,dite_eq_right (Ne.symm hj),map_zero]

def atLabel (i : I) : s.coefficients →ₐ[K] s.field i where
  toFun c := s.labelValue c i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem atLabel_surjective (i : I) : Function.Surjective (s.atLabel i) := by
  intro x
  refine ⟨⟨s.onOrbit i x,s.onOrbit_mem i x⟩,Subtype.ext ?_⟩
  change s.onOrbit i x i = x.val
  have h := s.onOrbit_apply i x 1
  rwa [s.move_one,AlgEquiv.one_apply] at h

variable [IsGalois K E] {C : Subalgebra K (Module.End K R)} (hC : s.Commutant C)
include hC

def evaluation (i : I) : C →ₐ[K] s.field i :=
  (s.atLabel i).comp (s.commutantEquiv hC).toAlgHom

omit [FiniteDimensional K E] in
theorem evaluation_apply (i : I) (T : C) :
    (s.evaluation hC i T).val = (s.commutantEquiv hC T).val i := rfl

theorem evaluation_surjective (i : I) : Function.Surjective (s.evaluation hC i) :=
  (s.atLabel_surjective i).comp (s.commutantEquiv hC).surjective

omit [FiniteDimensional K E] in
theorem evaluation_pr (i : I) (T : C) :
    (s.pr i).comp (T.val.baseChange E) = (s.evaluation hC i T).val • s.pr i :=
  s.commutantEquiv_apply hC T i

end
end PhaseTwo.GaloisBlock.System
