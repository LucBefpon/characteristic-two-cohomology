import PhaseTwo.IsotypicAlong
import PhaseTwo.HeightKernelPieceScalar
import PhaseTwo.HeightKernelPair

/-! # A canonical equivariant comparison of each actual subquotient -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open HeightKernel HeightField FrobeniusAction
variable {K E A B C D : Type} [Field K] [Field E] [Algebra K E] [CharP K 2] [CharP E 2]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing D] [Algebra E D] {G : AffineGroup K A} {H : AffineGroup K B}
    {f : C →+* D}
variable [Algebra.FiniteType K B] (redH : H.Reductive)
    {U : H.frobeniusTwist.AlgebraAction C} {V : (H.extendField E).frobeniusTwist.AlgebraAction D}
    {P Q : Submodule K C} {P' Q' : Submodule E D} (h : Scalar.Extends K E f)
    (he : ∀ x, V.ρ (f x) = FrobeniusAction.change (G := H) redH.smooth h (U.ρ x))
    (hp : extendSpace h P = P') (hq : extendSpace h Q = Q')

include he hq in
theorem level_transport (a : Pair U.rep P Q) (b : Pair V.rep P' Q') (u : H.frobeniusTwist.Dual) (x : Q) :
    b.level.action ((baseIso (G := H) E redH.smooth).inv.dual (upperDual E u))
        (restrictSpace h Q Q' hq ((1:E) ⊗ₜ[K] x)) =
      restrictSpace h Q Q' hq ((1:E) ⊗ₜ[K] a.level.action u x) := by
  apply Subtype.ext
  rw [b.act_level,restrictSpace_tmul,restrictSpace_tmul,one_smul,one_smul,a.act_level]
  exact FrobeniusAction.upper_action redH.smooth h he u x.val

include he hp hq in
theorem piece_transport (hle : P ≤ Q) (a : Pair U.rep P Q) (b : Pair V.rep P' Q') :
    ∃ p : Change (baseIso (G := H) E redH.smooth) a.layer b.layer,
      ∀ (c : E) (x : Q), p.e (c ⊗ₜ[K] project P Q x) =
        project P' Q' (restrictSpace h Q Q' hq (c ⊗ₜ[K] x)) := by
  obtain ⟨e,heq⟩ := piece_scalar h hp hq hle
  refine ⟨⟨e,?_⟩,heq⟩
  intro u z
  obtain ⟨x,rfl⟩ := project_onto P Q z
  rw [heq,b.act_project,a.act_project,heq,level_transport redH h he hq a b u x]
end
end PhaseTwo.Isotypic
