import PhaseTwo.GaloisBlockOrthogonal

/-! # The orbit index and the original-field projections -/
namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
namespace System
variable (s : System K E R I)
variable [FiniteDimensional K E]

/-- The orbit itself as a finite set of labels, without a distinguished representative. -/
abbrev Index := ↥(Set.range s.orbit)

def index (i : I) : s.Index := ⟨s.orbit i,i,rfl⟩

theorem index_iff {i j : I} : s.index i = s.index j ↔ i ∈ s.orbit j :=
  Subtype.ext_iff.trans s.orbit_iff.symm

theorem index_onto : Function.Surjective s.index := by
  rintro ⟨_,i,rfl⟩
  exact ⟨i,rfl⟩

theorem index_move (σ : E ≃ₐ[K] E) (i : I) : s.index (s.move σ i) = s.index i :=
  s.index_iff.mpr (s.mem_orbit.mpr ⟨σ,rfl⟩)

def choose (a : s.Index) : I := (s.index_onto a).choose

theorem index_choose (a : s.Index) : s.index (s.choose a) = a := (s.index_onto a).choose_spec

def projection (a : s.Index) : Module.End K R := s.ground (s.choose a)

variable [IsGalois K E]

theorem projection_base (a : s.Index) :
    (s.projection a).baseChange E = ∑ i ∈ a.val, s.pr i := by
  rw [projection,s.ground_base,block,show s.orbit (s.choose a) = a.val from
    congrArg Subtype.val (s.index_choose a)]

theorem projection_index (i : I) : s.projection (s.index i) = s.ground i := by
  apply GaloisProjection.base_injective E
  rw [s.projection_base,s.ground_base]
  rfl

theorem projection_idem (a : s.Index) :
    (s.projection a).comp (s.projection a) = s.projection a := by
  obtain ⟨i,rfl⟩ := s.index_onto a
  apply GaloisProjection.base_injective E
  rw [s.projection_index,LinearMap.baseChange_comp,s.ground_base,s.block_idem]

theorem projection_orth {a b : s.Index} (h : a ≠ b) :
    (s.projection a).comp (s.projection b) = 0 := by
  obtain ⟨i,rfl⟩ := s.index_onto a
  obtain ⟨j,rfl⟩ := s.index_onto b
  apply GaloisProjection.base_injective E
  rw [s.projection_index,s.projection_index,LinearMap.baseChange_comp,s.ground_base,s.ground_base,
    s.block_orth (fun he => h (Subtype.ext he)),LinearMap.baseChange_zero]

theorem projection_nonzero (a : s.Index) : s.projection a ≠ 0 := by
  obtain ⟨i,rfl⟩ := s.index_onto a
  intro h
  rw [s.projection_index] at h
  apply s.block_ne i
  rw [← s.ground_base,h,LinearMap.baseChange_zero]

end System
end
end PhaseTwo.GaloisBlock
