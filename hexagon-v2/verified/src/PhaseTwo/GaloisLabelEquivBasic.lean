import PhaseTwo.GaloisLabelEquivFactor

/-! # The field attached to a ground projection is canonical up to unique comparison -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    [FiniteDimensional K E] [IsGalois K E]
    {C : Subalgebra K (Module.End K R)} (s : System K E R I)
    {F J : Type} [Field F] [Algebra K F] [FiniteDimensional K F] [IsGalois K F]
    (t : System K F R J) (hs : s.Commutant C) (ht : t.Commutant C)
    {i : I} {j : J} (h : s.projection (s.index i) = t.projection (t.index j))
include hs ht h

theorem same_evaluations (T U : C) :
    s.evaluation hs i T = s.evaluation hs i U ↔ t.evaluation ht j T = t.evaluation ht j U := by
  rw [s.evaluation_eq_iff,t.evaluation_eq_iff,h]

def fieldIso : s.field i ≃ₐ[K] t.field j :=
  compareFields (C := ↥C) (K := K) (F := ↥(s.field i)) (L := ↥(t.field j))
    (s.evaluation hs i) (t.evaluation ht j) (s.evaluation_surjective hs i)
    (t.evaluation_surjective ht j) (s.same_evaluations t hs ht h)

theorem fieldIso_evaluation (T : C) :
    s.fieldIso t hs ht h (s.evaluation hs i T) = t.evaluation ht j T :=
  compareFields_apply (C := ↥C) (K := K) (F := ↥(s.field i)) (L := ↥(t.field j))
    (s.evaluation hs i) (t.evaluation ht j) (s.evaluation_surjective hs i)
    (t.evaluation_surjective ht j) (s.same_evaluations t hs ht h) T

theorem fieldIso_unique (f : s.field i ≃ₐ[K] t.field j)
    (hf : ∀ T : C, f (s.evaluation hs i T) = t.evaluation ht j T) :
    f = s.fieldIso t hs ht h := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨T,rfl⟩ := s.evaluation_surjective hs i x
  rw [hf,s.fieldIso_evaluation]

theorem fieldIso_symm : (s.fieldIso t hs ht h).symm = t.fieldIso s ht hs h.symm := by
  apply t.fieldIso_unique
  intro T
  rw [AlgEquiv.symm_apply_eq,s.fieldIso_evaluation]

theorem fieldIso_degree : (s.orbit i).card = (t.orbit j).card := by
  rw [← s.field_degree,← t.field_degree]
  exact (s.fieldIso t hs ht h).toLinearEquiv.finrank_eq

variable {L H : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (u : System K L R H) (hu : u.Commutant C)
    {k : H} (g : t.projection (t.index j) = u.projection (u.index k))

theorem fieldIso_trans :
    (s.fieldIso t hs ht h).trans (t.fieldIso u ht hu g) = s.fieldIso u hs hu (h.trans g) := by
  apply s.fieldIso_unique
  intro T
  rw [AlgEquiv.trans_apply,s.fieldIso_evaluation,t.fieldIso_evaluation]

end
end PhaseTwo.GaloisBlock.System
