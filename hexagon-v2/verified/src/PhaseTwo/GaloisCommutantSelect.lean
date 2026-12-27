import PhaseTwo.GaloisCommutantEquiv

/-! # Selection of any set of orbits, including infinite sets -/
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

def characteristic (U : Set s.Index) : s.coefficients where
  val i := if s.index i ∈ U then 1 else 0
  property := by
    intro σ i
    simp only [s.index_move]
    split <;> simp

theorem characteristic_apply (U : Set s.Index) (i : I) :
    (s.characteristic U).val i = if s.index i ∈ U then 1 else 0 := rfl

theorem characteristic_injective : Function.Injective s.characteristic := by
  intro U V h
  apply Set.ext
  intro a
  obtain ⟨i,rfl⟩ := s.index_onto a
  have he := congrFun (congrArg Subtype.val h) i
  rw [s.characteristic_apply,s.characteristic_apply] at he
  split at he <;> split at he <;> simp_all

def select (U : Set s.Index) : Module.End K R := s.scalar (s.characteristic U)

variable [IsGalois K E]

theorem select_injective : Function.Injective s.select :=
  s.scalar_injective.comp s.characteristic_injective

theorem select_empty : s.select ∅ = 0 := by
  have h : s.characteristic ∅ = 0 := by
    apply Subtype.ext
    funext i
    rw [s.characteristic_apply,ite_eq_right (Set.notMem_empty _)]
    rfl
  rw [select,h,← s.scalarHom_apply,map_zero]

theorem select_univ : s.select Set.univ = 1 := by
  have h : s.characteristic Set.univ = 1 := by
    apply Subtype.ext
    funext i
    rw [s.characteristic_apply,ite_eq_left (Set.mem_univ _)]
    rfl
  rw [select,h,← s.scalarHom_apply,map_one]

theorem select_inter (U V : Set s.Index) :
    (s.select U).comp (s.select V) = s.select (U ∩ V) := by
  have h : s.characteristic (U ∩ V) = s.characteristic U * s.characteristic V := by
    apply Subtype.ext
    funext i
    change _ = (s.characteristic U).val i * (s.characteristic V).val i
    rw [s.characteristic_apply,s.characteristic_apply,s.characteristic_apply]
    by_cases hu : s.index i ∈ U <;> simp [hu]
  change s.scalarHom (s.characteristic U) * s.scalarHom (s.characteristic V) =
    s.scalarHom (s.characteristic (U ∩ V))
  rw [h,map_mul]

theorem select_idem (U : Set s.Index) : (s.select U).comp (s.select U) = s.select U := by
  rw [s.select_inter,Set.inter_self]

theorem select_pr (U : Set s.Index) (i : I) :
    (s.pr i).comp ((s.select U).baseChange E) =
      if s.index i ∈ U then s.pr i else 0 := by
  rw [select,s.scalar_pr,s.characteristic_apply]
  split <;> simp

end
end PhaseTwo.GaloisBlock.System
