import PhaseTwo.GaloisCommutantEvaluation

/-! # Label field elements classify restrictions to one ground summand -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable [FiniteDimensional K E]
variable [IsGalois K E] {C : Subalgebra K (Module.End K R)} (hC : s.Commutant C)
open scoped Classical
include hC

theorem equiv_projection (a : s.Index) :
    s.commutantEquiv hC ⟨s.projection a,s.projection_mem hC a⟩ =
      s.characteristic {a} := by
  apply s.scalar_injective
  rw [s.scalar_commutantEquiv]
  exact (s.select_singleton a).symm

theorem evaluation_projection (i : I) (a : s.Index) :
    s.evaluation hC i ⟨s.projection a,s.projection_mem hC a⟩ =
      if s.index i = a then 1 else 0 := by
  apply Subtype.ext
  rw [s.evaluation_apply,s.equiv_projection,s.characteristic_apply,Set.mem_singleton_iff]
  split <;> rfl

theorem evaluation_eq_iff (i : I) (T U : C) :
    s.evaluation hC i T = s.evaluation hC i U ↔
      T.val.comp (s.projection (s.index i)) = U.val.comp (s.projection (s.index i)) := by
  let P : C := ⟨s.projection (s.index i),s.projection_mem hC _⟩
  have hp : s.evaluation hC i P = 1 := (s.evaluation_projection hC i _).trans
    (ite_eq_left rfl)
  constructor
  · intro he
    have ht : T * P = U * P := by
      apply (s.commutantEquiv hC).injective
      rw [map_mul,map_mul]
      apply Subtype.ext
      funext j
      change (s.commutantEquiv hC T).val j * (s.commutantEquiv hC P).val j =
        (s.commutantEquiv hC U).val j * (s.commutantEquiv hC P).val j
      have hP : s.commutantEquiv hC P = s.characteristic {s.index i} := s.equiv_projection hC _
      rw [hP,s.characteristic_apply,Set.mem_singleton_iff]
      split
      · next hj =>
          obtain ⟨σ,rfl⟩ := s.mem_orbit.mp (s.index_iff.mp hj)
          have hc := congrArg Subtype.val he
          rw [s.evaluation_apply,s.evaluation_apply] at hc
          rw [(s.commutantEquiv hC T).property,(s.commutantEquiv hC U).property,hc]
      rw [mul_zero,mul_zero]
    exact congrArg Subtype.val ht
  intro he
  have hm : T * P = U * P := Subtype.ext he
  have h := congrArg (s.evaluation hC i) hm
  rwa [map_mul,map_mul,hp,mul_one,mul_one] at h

theorem evaluation_zero_iff (i : I) (T : C) :
    s.evaluation hC i T = 0 ↔ T.val.comp (s.projection (s.index i)) = 0 := by
  have h := s.evaluation_eq_iff hC i T 0
  rw [map_zero] at h
  exact h

end
end PhaseTwo.GaloisBlock.System
