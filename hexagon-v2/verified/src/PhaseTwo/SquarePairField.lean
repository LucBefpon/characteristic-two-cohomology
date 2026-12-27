import PhaseTwo.SquarePair
import CharTwo.DerivedBaseChange

/-! # Naturality of the two semilinear maps for arbitrary field extension -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem cone_field (x : G.FirstExt) :
    G.scalarCone L red.smooth (onCone red x) =
      onCone (red.extendField L) (G.scalarExt L x) :=
  (congrArg Subtype.val (red.scalarExt_eval L x)).symm

theorem group_field (x : G.FirstExt) :
    G.scalarI L (onGroup red x) = onGroup (red.extendField L) (G.scalarExt L x) := by
  change G.scalarI L (G.evalT (splitting red x)) =
    (G.extendField L).evalT (splitting (red.extendField L) (G.scalarExt L x))
  rw [splitting_scalar,G.scalarI_eval]

theorem fromCone_field (x : G.Cone) :
    G.scalarExt L (fromCone red x) = fromCone (red.extendField L) (G.scalarCone L red.smooth x) := by
  apply cone_injective (red.extendField L)
  rw [← cone_field red L,cone_lift,cone_lift,map_pow]

theorem fromGroup_field (x : G.Involutions) :
    G.scalarExt L (fromGroup red x) = fromGroup (red.extendField L) (G.scalarI L x) := by
  apply group_injective (red.extendField L)
  rw [← group_field red L,group_lift,group_lift,map_pow]

theorem forward_field (x : G.Involutions) :
    G.scalarCone L red.smooth (forward red x) = forward (red.extendField L) (G.scalarI L x) := by
  rw [forward_apply,forward_apply,cone_field,fromGroup_field]

theorem backward_field (x : G.Cone) :
    G.scalarI L (backward red x) = backward (red.extendField L) (G.scalarCone L red.smooth x) := by
  rw [backward_apply,backward_apply,group_field,fromCone_field]

end
end PhaseTwo.SquarePair
