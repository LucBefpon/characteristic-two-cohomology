import PhaseTwo.GaloisBlockRanks
import PhaseTwo.GaloisBlockDirect

/-! # Internality and dimension of the actual ground-field orbit piece -/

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


theorem piece_base (a : s.Index) :
    (s.piece a).baseChange E = a.val.sup (fun j => LinearMap.range (s.pr j)) := by
  rw [piece,GaloisProjection.range_base,s.projection_base]
  exact finite_range s.pr s.idem s.disjoint _

def pieceEquiv (a : s.Index) : E ⊗[K] s.piece a ≃ₗ[E]
    ((i : a.val) → LinearMap.range (s.pr i.val)) :=
  (GaloisProjection.changeEquiv (s.piece a) (LinearMap.range (∑ i ∈ a.val, s.pr i))
    ((s.piece_base a).trans (finite_range s.pr s.idem s.disjoint _).symm)).trans
      (finiteEquiv s.pr s.idem s.disjoint _)

theorem pieceEquiv_tmul (a : s.Index) (c : E) (x : s.piece a) (i : a.val) :
    (s.pieceEquiv a (c ⊗ₜ[K] x) i).val = s.pr i.val (c ⊗ₜ[K] x.val) := rfl

theorem piece_rank (a : s.Index) : Module.rank K (s.piece a) =
    ∑ j ∈ a.val, Module.rank E (LinearMap.range (s.pr j)) := by
  obtain ⟨i,rfl⟩ := s.index_onto a
  rw [piece,s.projection_index]
  exact s.ground_rank i

theorem piece_finite (a : s.Index)
    (h : ∀ j ∈ a.val, Module.Finite E (LinearMap.range (s.pr j))) :
    Module.Finite K (s.piece a) := by
  obtain ⟨i,rfl⟩ := s.index_onto a
  rw [piece,s.projection_index]
  exact s.ground_finite i h

theorem piece_finrank (a : s.Index)
    (h : ∀ j ∈ a.val, Module.Finite E (LinearMap.range (s.pr j))) :
    Module.finrank K (s.piece a) = ∑ j ∈ a.val, Module.finrank E (LinearMap.range (s.pr j)) := by
  obtain ⟨i,rfl⟩ := s.index_onto a
  rw [piece,s.projection_index]
  exact s.ground_finrank i h

theorem piece_total_rank : Module.rank K R = Cardinal.sum (fun a => Module.rank K (s.piece a)) :=
  total_rank s.projection s.projection_idem s.projection_orth
    s.projection_separate s.projection_finite

end System
end
end PhaseTwo.GaloisBlock
