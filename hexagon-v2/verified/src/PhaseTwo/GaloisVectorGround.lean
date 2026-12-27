import PhaseTwo.GaloisVectorPiece
import PhaseTwo.GaloisVectorCoaction
import PhaseTwo.GaloisVectorDown

/-! # Restriction of scalars identifies the rational orbit piece over the ground field -/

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
open Label CharTwo.AffineGroup HeightField TensorProduct.AlgebraTensorModule
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {i : I}
    (h : (HeightField.action E X).rep.Intertwines (HeightField.action E X).rep (s.pr i))
include h
variable [FiniteDimensional K E] [IsGalois K E]

theorem ground_induce :
    ∃ V : G.Representation (s.fixedSpace i),
      V.Intertwines (s.pieceRep h) (s.fixedEquiv i).symm.toLinearMap := by
  apply (s.pieceRep h).induce _ (s.fixedEquiv i).symm.injective
  intro u x
  exact (s.fixedEquiv i).symm.surjective _

/-- Restrict the label representation from its stabilizer field to K.
The coaction formula below identifies it independently of the chosen construction. -/
def groundRep : G.Representation (s.fixedSpace i) :=
  (s.ground_induce h).choose

theorem fixedEquiv_symm_intertwines :
    (s.groundRep h).Intertwines (s.pieceRep h) (s.fixedEquiv i).symm.toLinearMap :=
  (s.ground_induce h).choose_spec

theorem fixedEquiv_intertwines :
    (s.pieceRep h).Intertwines (s.groundRep h) (s.fixedEquiv i).toLinearMap := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  apply (s.fixedEquiv i).symm.injective
  change (s.fixedEquiv i).symm.toLinearMap ((s.groundRep h).action u (s.fixedEquiv i x)) =
    (s.fixedEquiv i).symm ((s.fixedEquiv i) ((s.pieceRep h).action u x))
  rw [← (Bar.FiniteGroup.intertwines_all _ _ _).mp (s.fixedEquiv_symm_intertwines h),
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem groundRep_action (u : G.Dual) (y : s.fixedSpace i) :
    (s.groundRep h).action u y = (s.fixedRep h).action (upperDual (s.field i) u) y := by
  obtain ⟨x,rfl⟩ := (s.fixedEquiv i).surjective y
  rw [s.fixedEquiv_action]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp (s.fixedEquiv_intertwines h) u x

theorem groundRep_coaction (y : s.fixedSpace i) :
    (s.groundRep h).coact y = cancelBaseChange K (s.field i) (s.field i) (s.fixedSpace i) A
      ((s.fixedRep h).coact y) :=
  (restrict_iff (s.field i) (s.fixedRep h) (s.groundRep h)).mpr (s.groundRep_action h) y

theorem fixedEquiv_test :
    (s.pieceRep h).TestMap (s.groundRep h) (s.fixedEquiv i).toLinearMap ∧
    (s.groundRep h).TestMap (s.pieceRep h) (s.fixedEquiv i).symm.toLinearMap ∧
    (s.pieceRep h).TestMap X.rep (s.piece (s.index i)).subtype :=
  ⟨(Representation.intertwines_test _ _ _).mp (s.fixedEquiv_intertwines h),
   (Representation.intertwines_test _ _ _).mp (s.fixedEquiv_symm_intertwines h),
   (Representation.intertwines_test _ _ _).mp (s.pieceRep_intertwines h)⟩

end System
end
end PhaseTwo.GaloisBlock
