import PhaseTwo.GaloisVectorRational
import PhaseTwo.GaloisProjectionEquivariant
import PhaseTwo.GaloisVectorEquiv

/-! # The original rational representation on each orbit piece -/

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

/-- Equivariance for one geometric projection suffices for its whole orbit. -/
theorem projection_rational : X.rep.Intertwines X.rep (s.projection (s.index i)) := by
  apply GaloisProjection.reflect_equivariant (E := E)
  rw [s.projection_index,s.ground_base,block]
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  rw [LinearMap.sum_apply,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp hj
  rw [← s.conjugate_pr]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp (conjugate_intertwines σ X h) u x

theorem piece_induce :
    ∃ V : G.Representation (s.piece (s.index i)), V.Intertwines X.rep (s.piece (s.index i)).subtype := by
  apply X.rep.induce _ (Submodule.subtype_injective _)
  intro u x
  rw [Submodule.range_subtype,s.mem_piece,Submodule.subtype_apply,
    ← (Bar.FiniteGroup.intertwines_all _ _ _).mp (s.projection_rational h),
    (s.mem_piece _ _).mp x.property]

def pieceRep : G.Representation (s.piece (s.index i)) :=
  (s.piece_induce h).choose

theorem pieceRep_intertwines :
    (s.pieceRep h).Intertwines X.rep (s.piece (s.index i)).subtype :=
  (s.piece_induce h).choose_spec

theorem pieceRep_action (u : G.Dual) (x : s.piece (s.index i)) :
    ((s.pieceRep h).action u x).val = X.rep.action u x.val :=
  ((Bar.FiniteGroup.intertwines_all _ _ _).mp (s.pieceRep_intertwines h) u x).symm

theorem readFixed_action (u : G.Dual) (x : R) :
    (s.fixedRep h).action (upperDual (s.field i) u) (s.readFixed i x) =
      s.readFixed i (X.rep.action u x) := by
  have he : (HeightField.action (s.field i) X).rep.action (upperDual (s.field i) u)
      ((1:s.field i) ⊗ₜ[K] x) = (1:s.field i) ⊗ₜ[K] X.rep.action u x :=
    upper_action (Scalar.Extends.original K (s.field i) R) (action_scalar (s.field i) X) u x
  rw [← s.fixedProject_ground, (Bar.FiniteGroup.intertwines_all _ _ _).mp
    (s.fixedProject_intertwines h),he,s.fixedProject_ground]

theorem fixedEquiv_action (u : G.Dual) (x : s.piece (s.index i)) :
    (s.fixedRep h).action (upperDual (s.field i) u) (s.fixedEquiv i x) =
      s.fixedEquiv i ((s.pieceRep h).action u x) := by
  change (s.fixedRep h).action _ (s.readFixed i x.val) =
    s.readFixed i (((s.pieceRep h).action u x).val)
  rw [s.readFixed_action,s.pieceRep_action]

end System
end
end PhaseTwo.GaloisBlock
