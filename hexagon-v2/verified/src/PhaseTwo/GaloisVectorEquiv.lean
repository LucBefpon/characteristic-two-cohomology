import PhaseTwo.GaloisVectorTransport

/-! # A rational orbit piece as one summand over its label field -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
open GaloisAction
variable [FiniteDimensional K E] [IsGalois K E]

theorem orbitTrace_read (i : I) (x : s.piece (s.index i)) :
    s.orbitTrace i (s.readFixed i x.val) = (1:E) ⊗ₜ[K] x.val := by
  have hg : s.ground i x.val = x.val := by
    rw [← s.projection_index]
    exact (s.mem_piece _ _).mp x.property
  calc
    _ = s.block i ((1:E) ⊗ₜ[K] x.val) := by
      rw [orbitTrace,block,LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨σ,rfl⟩ := s.mem_orbit.mp hj
      rw [s.translate_move,s.readFixed_apply,s.move_ground]
    _ = _ := by rw [s.ground_tmul,hg]

/-- Projection to a single geometric label recovers a whole ground-field orbit piece.
The inverse sums the translates over distinct labels and takes the ground coefficient. -/
def fromTrace (i : I) (x : s.fixedSpace i) : R :=
  CharTwo.slice (GaloisProjection.coefficient K E) (s.orbitTrace i x)

theorem fromTrace_one (i : I) (x : s.fixedSpace i) :
    (1:E) ⊗ₜ[K] s.fromTrace i x = s.orbitTrace i x :=
  GaloisProjection.fixed_one _ (fun σ => by rw [GaloisProjection.tensor_permute,s.orbitTrace_fixed])

theorem fromTrace_mem (i : I) (x : s.fixedSpace i) : s.fromTrace i x ∈ s.piece (s.index i) := by
  rw [s.mem_piece,s.projection_index]
  apply GaloisProjection.one_injective E (K := K)
  change (1:E) ⊗ₜ[K] s.ground i (s.fromTrace i x) = (1:E) ⊗ₜ[K] s.fromTrace i x
  rw [← s.ground_tmul,s.fromTrace_one,s.orbitTrace_block]

def fixedEquiv (i : I) : s.piece (s.index i) ≃ₗ[K] s.fixedSpace i where
  toLinearMap := (s.readFixed i).comp (s.piece (s.index i)).subtype
  invFun x := ⟨s.fromTrace i x,s.fromTrace_mem i x⟩
  left_inv x := Subtype.ext (GaloisProjection.one_injective E (K := K)
    ((s.fromTrace_one i _).trans (s.orbitTrace_read i x)))
  right_inv x := Subtype.ext (by
    change s.pr i ((1:E) ⊗ₜ[K] s.fromTrace i x) = x.val
    rw [s.fromTrace_one,s.orbitTrace_pr])

theorem fixedEquiv_apply (i : I) (x : s.piece (s.index i)) :
    (s.fixedEquiv i x).val = s.pr i ((1:E) ⊗ₜ[K] x.val) := rfl

theorem fixedEquiv_symm_apply (i : I) (x : s.fixedSpace i) :
    (1:E) ⊗ₜ[K] ((s.fixedEquiv i).symm x).val = s.orbitTrace i x :=
  s.fromTrace_one i x

theorem fixedEquiv_projection (i : I) (x : R) :
    s.fixedEquiv i ⟨s.projection (s.index i) x,x,rfl⟩ = s.readFixed i x :=
  Subtype.ext (s.projection_read i x)

end System
end
end PhaseTwo.GaloisBlock
