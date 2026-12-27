import PhaseTwo.OrbitGroundFaceSplit

/-! # The subalgebra of regular sections supported on a specified face -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
open WeightBlock GroundSection
variable [CharP K 2] {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data} {P : Finset F.P}


theorem section_one (d : F.Data) (P : Finset F.P) (i : d.Λ) (hi : i.val ∉ face d P) :
    read d i 1 = 0 := by
  have he : i ≠ 0 := fun e => hi (e ▸ (show (0 : d.Λ).val ∈ face d P from (face d P).zero_mem))
  rw [← (family d).incl_unit,GroundSection.read,LinearMap.comp_apply,IndexedAlgebra.component_other _ he,map_zero]

def sectionAlgebra (d : F.Data) (P : Finset F.P) : Subalgebra K (Cartan d) where
  carrier := {z | ∀ i : d.Λ, i.val ∉ face d P → read d i z = 0}
  add_mem' hx hy i hi := by rw [map_add,hx i hi,hy i hi,add_zero]
  zero_mem' _ _ := map_zero _
  one_mem' := section_one d P
  algebraMap_mem' c i hi := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,section_one d P i hi,smul_zero]
  mul_mem' := by
    intro x y hx hy i hi
    rw [← (family d).total x,← (family d).total y,Finset.sum_mul,map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    have ha : j.val ∈ face d P :=
      Classical.byContradiction (fun hn => Finsupp.mem_support_iff.mp hj (hx j hn))
    have hb : k.val ∈ face d P :=
      Classical.byContradiction (fun hn => Finsupp.mem_support_iff.mp hk (hy k hn))
    have he : i ≠ j + k := fun e => hi (e ▸
      (show (j+k).val ∈ face d P from (face d P).add_mem ha hb))
    rw [IndexedAlgebra.incl_mul,GroundSection.read,LinearMap.comp_apply,
      IndexedAlgebra.component_other _ he,map_zero]

theorem section_iff (z : Cartan d) :
    z ∈ sectionAlgebra d P ↔ ∀ i : d.Λ, i.val ∉ face d P → read d i z = 0 := Iff.rfl

end
end PhaseTwo.OrbitGroundFace
