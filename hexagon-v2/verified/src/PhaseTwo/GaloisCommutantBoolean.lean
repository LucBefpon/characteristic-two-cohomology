import PhaseTwo.GaloisCommutantProjection

/-! # Galois-compatible idempotent families are characteristic functions of orbits -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable [FiniteDimensional K E]
open scoped Classical

theorem equal_one_iff (c : s.coefficients) {i j : I} (h : s.index i = s.index j) :
    c.val i = 1 ↔ c.val j = 1 := by
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp (s.index_iff.mp h)
  rw [c.property]
  exact (map_eq_one_iff _ σ.injective)

theorem characteristic_of_idempotent (c : s.coefficients) (h : c * c = c) :
    ∃ U : Set s.Index, s.characteristic U = c := by
  let U := {a : s.Index | c.val (s.choose a) = 1}
  refine ⟨U,Subtype.ext (funext fun i => ?_)⟩
  have hm : s.index i ∈ U ↔ c.val i = 1 := s.equal_one_iff c (s.index_choose _)
  rw [s.characteristic_apply]
  split
  · next hi => exact (hm.mp hi).symm
  next hi =>
    by_contra hn
    have hh : c.val i * c.val i = c.val i := congrFun (congrArg Subtype.val h) i
    exact hi (hm.mpr (mul_left_cancel₀ (Ne.symm hn) (hh.trans (mul_one _).symm)))

variable [IsGalois K E] {C : Subalgebra K (Module.End K R)} (hC : s.Commutant C)
include hC

theorem idempotent_select_iff {T : Module.End K R} (hT : T ∈ C) :
    T.comp T = T ↔ ∃ U : Set s.Index, s.select U = T := by
  constructor
  · obtain ⟨c,rfl⟩ := (s.commutant_range hC T).mp hT
    intro ht
    have h : c*c = c := by
      apply s.scalar_injective
      rw [← s.scalarHom_apply,map_mul,s.scalarHom_apply]
      exact ht
    obtain ⟨U,hU⟩ := s.characteristic_of_idempotent c h
    exact ⟨U,congrArg s.scalar hU⟩
  rintro ⟨U,rfl⟩
  exact s.select_idem U

theorem idempotent_iff {T : Module.End K R} (hT : T ∈ C) :
    T.comp T = T ↔ ∀ a : s.Index, T.comp (s.projection a) = 0 ∨
      T.comp (s.projection a) = s.projection a := by
  constructor
  · intro ht a
    obtain ⟨U,rfl⟩ := (s.idempotent_select_iff hC hT).mp ht
    rw [s.select_projection]
    split <;> simp
  intro ht
  apply s.projection_test
  intro a
  rw [LinearMap.comp_assoc]
  rcases ht a with ha | ha
  · rw [ha,LinearMap.comp_zero]
  rw [ha,ha]

end
end PhaseTwo.GaloisBlock.System
