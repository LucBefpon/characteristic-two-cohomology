import PhaseTwo.GaloisLabelEquivBasic

/-! # Identity and Galois transport for canonical comparisons -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    [FiniteDimensional K E] [IsGalois K E]
    {C : Subalgebra K (Module.End K R)} (s : System K E R I) (hs : s.Commutant C)
include hs

theorem fieldIso_refl (i : I) :
    s.fieldIso s hs hs (i := i) (j := i) rfl = AlgEquiv.refl := by
  symm
  exact s.fieldIso_unique s hs hs _ _ (fun _ => rfl)

theorem fieldIso_move {i j : I} (h : s.projection (s.index i) = s.projection (s.index j))
    {σ : E ≃ₐ[K] E} (he : s.move σ i = j) (x : s.field i) :
    (s.fieldIso s hs hs h x).val = σ x.val := by
  obtain ⟨T,rfl⟩ := s.evaluation_surjective hs i x
  rw [s.fieldIso_evaluation,s.evaluation_apply,s.evaluation_apply,← he]
  exact (s.commutantEquiv hs T).property σ i

theorem fieldIso_conjugate (i : I) (σ : E ≃ₐ[K] E) (x : s.field i) :
    (s.fieldIso s hs hs (i := i) (j := s.move σ i)
      (congrArg s.projection (s.index_move σ i).symm) x).val = σ x.val :=
  s.fieldIso_move hs _ rfl x

end
end PhaseTwo.GaloisBlock.System
