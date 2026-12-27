import PhaseTwo.GroundSequenceSection

/-! # The rational splitting survives every algebra extension, including nonreduced ones -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A M N D : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {G : AffineGroup K A}
    {V : G.Representation M} {W : G.Representation N} {Z : G.Representation D}
    {j : M →ₗ[K] N} {f : N →ₗ[K] D}


theorem SplitExact.test_split (s : SplitExact V W Z j f) (R : Type) [CommRing R] [Algebra K R] :
    (s.retract.baseChange R).comp (j.baseChange R) = LinearMap.id ∧
    (f.baseChange R).comp (s.lift.baseChange R) = LinearMap.id ∧
    (s.retract.baseChange R).comp (s.lift.baseChange R) = 0 ∧
    (j.baseChange R).comp (s.retract.baseChange R) +
      (s.lift.baseChange R).comp (f.baseChange R) = LinearMap.id := by
  rw [← LinearMap.baseChange_comp,s.left,LinearMap.baseChange_id,
    ← LinearMap.baseChange_comp,s.right,LinearMap.baseChange_id,
    ← LinearMap.baseChange_comp,s.zero,LinearMap.baseChange_zero,
    ← LinearMap.baseChange_comp,← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_add,s.total,LinearMap.baseChange_id]
  exact ⟨rfl,rfl,rfl,rfl⟩
end
end PhaseTwo.GroundSequence
