import PhaseTwo.GaloisBlockIndex
import PhaseTwo.GaloisBlockInternal

/-! # An internal direct sum indexed by Galois orbits over the ground field -/
namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
namespace System
variable (s : System K E R I)
variable [FiniteDimensional K E] [IsGalois K E]

theorem projection_read (i : I) (x : R) :
    s.pr i ((1:E) ⊗ₜ[K] s.projection (s.index i) x) = s.pr i ((1:E) ⊗ₜ[K] x) := by
  rw [s.projection_index,← s.ground_tmul,s.pr_block_of_mem (s.member i)]

theorem projection_separate {x y : R} (h : ∀ a, s.projection a x = s.projection a y) : x = y := by
  apply GaloisProjection.one_injective E (K := K)
  apply s.separate
  intro i
  rw [← s.projection_read i x,h,s.projection_read]

theorem projection_finite (x : R) :
    (Function.support fun a => s.projection a x).Finite := by
  refine ((s.finite ((1:E) ⊗ₜ[K] x)).image s.index).subset ?_
  intro a ha
  obtain ⟨i,rfl⟩ := s.index_onto a
  by_contra hn
  apply ha
  change s.projection (s.index i) x = 0
  rw [s.projection_index]
  apply GaloisProjection.one_injective E (K := K)
  change (1:E) ⊗ₜ[K] s.ground i x = (1:E) ⊗ₜ[K] (0 : R)
  rw [← s.ground_tmul,block,LinearMap.sum_apply,TensorProduct.tmul_zero]
  exact Finset.sum_eq_zero fun j hj =>
    Classical.byContradiction fun h => hn ⟨j,h,s.index_iff.mpr hj⟩

theorem projection_total (x : R) {t : Finset s.Index}
    (h : ∀ a, s.projection a x ≠ 0 → a ∈ t) : ∑ a ∈ t, s.projection a x = x :=
  reconstruct s.projection s.projection_idem s.projection_orth s.projection_separate x h

def piece (a : s.Index) : Submodule K R := LinearMap.range (s.projection a)

theorem internal : iSupIndep s.piece ∧ (⨆ a, s.piece a) = ⊤ :=
  GaloisBlock.internal s.projection s.projection_idem s.projection_orth
    s.projection_separate s.projection_finite

theorem direct [DecidableEq s.Index] : DirectSum.IsInternal s.piece :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr s.internal

theorem piece_ne (a : s.Index) : s.piece a ≠ ⊥ := by
  intro h
  exact s.projection_nonzero a (LinearMap.range_eq_bot.mp h)

theorem mem_piece (a : s.Index) (x : R) : x ∈ s.piece a ↔ s.projection a x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact LinearMap.congr_fun (s.projection_idem a) y
  exact fun h => ⟨x,h⟩

end System
end
end PhaseTwo.GaloisBlock
