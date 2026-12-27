import PhaseTwo.GaloisBlockConstant

/-! # An orbit cardinal and one geometric multiplicity determine the ground dimension -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
variable [FiniteDimensional K E] [IsGalois K E]


theorem piece_rank_eq {a : s.Index} {i : I} (hi : i ∈ a.val) :
    Module.rank K (s.piece a) = a.val.card * Module.rank E (LinearMap.range (s.pr i)) := by
  obtain ⟨j,rfl⟩ := s.index_onto a
  have he := s.index_iff.mpr (show i ∈ s.orbit j from hi)
  rw [← he,piece,s.projection_index]
  exact s.ground_rank_eq i

theorem piece_finite_of_mem {a : s.Index} {i : I} (hi : i ∈ a.val)
    (h : Module.Finite E (LinearMap.range (s.pr i))) : Module.Finite K (s.piece a) := by
  obtain ⟨j,rfl⟩ := s.index_onto a
  have he := s.index_iff.mpr (show i ∈ s.orbit j from hi)
  rw [← he,piece,s.projection_index]
  exact s.ground_finite i (s.orbit_finite i h)

theorem piece_finrank_eq {a : s.Index} {i : I} (hi : i ∈ a.val)
    (h : Module.Finite E (LinearMap.range (s.pr i))) :
    Module.finrank K (s.piece a) = a.val.card * Module.finrank E (LinearMap.range (s.pr i)) := by
  obtain ⟨j,rfl⟩ := s.index_onto a
  have he := s.index_iff.mpr (show i ∈ s.orbit j from hi)
  rw [← he,piece,s.projection_index]
  exact s.ground_finrank_eq i h

end System
end
end PhaseTwo.GaloisBlock
