import PhaseTwo.GaloisVectorGround
import PhaseTwo.GaloisVectorScalar
import PhaseTwo.GaloisCommutantDegree

/-! # The label field acts by rational endomorphisms of the orbit piece -/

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

theorem fieldAction_intertwines (a : s.field i) :
    (s.pieceRep h).Intertwines (s.pieceRep h) (s.fieldAction i a) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  apply (s.fixedEquiv i).injective
  rw [← s.fixedEquiv_action h,s.fixedEquiv_fieldAction,map_smul,s.fixedEquiv_action h,
    s.fixedEquiv_fieldAction]

theorem fieldAction_test (a : s.field i) :
    (s.pieceRep h).TestMap (s.pieceRep h) (s.fieldAction i a) :=
  (Representation.intertwines_test _ _ _).mp (s.fieldAction_intertwines h a)

theorem readFixed_test : X.rep.TestMap (s.groundRep h) (s.readFixed i) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  rw [s.groundRep_action,s.readFixed_action]

omit h in
theorem piece_rank_field (i : I) :
    Module.rank K (s.piece (s.index i)) =
      Module.rank K (s.field i) * Module.rank (s.field i) (s.fixedSpace i) := by
  rw [(s.fixedEquiv i).rank_eq,rank_mul_rank K (s.field i)]

omit h in
theorem piece_finrank_field (i : I) :
    Module.finrank K (s.piece (s.index i)) =
      (s.orbit i).card * Module.finrank (s.field i) (s.fixedSpace i) := by
  rw [(s.fixedEquiv i).finrank_eq,← s.field_degree,Module.finrank_mul_finrank K (s.field i)]

end System
end
end PhaseTwo.GaloisBlock
