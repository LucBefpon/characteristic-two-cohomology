import PhaseTwo.ManuscriptEarlyCartanProduct

/-! # Components and injectivity of the lattice-cut comparison -/

namespace PhaseTwo.Manuscript.Cartan
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open CharTwo.Vertex CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Manuscript.Hull
open CharTwo.Extension.FaceCartan (cartanFaceFamily cartanFace)
open AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {L : AddSubgroup F.P} {X : G.AlgebraAction B}
    {a b : F.P} {m n : ℤ} {x y : B}

namespace UpperIso
variable (e : UpperIso d J L X) [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

theorem hull_component (m : ℤ) (z : d.GrW X) (i : face d J) :
    (e.hull red ((d.heightFiltration X).component m z)).val.val.coeff i =
      if d.height i.val = m then (e.hull red z).val.val.coeff i else 0 := by
  induction z using (d.heightFiltration X).induction with
  | zero => rw [map_zero,map_zero]; split <;> rfl
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Subalgebra.coe_add,Subalgebra.coe_add,
      Subalgebra.coe_add,Subalgebra.coe_add,coeff_add,coeff_add,Finsupp.add_apply,
      Finsupp.add_apply,hx,hy]
    split <;> simp only [add_zero]
  | hom n x =>
    by_cases h : m = n
    · subst n
      rw [Increasing.component_term]
      erw [e.hull_term red m x,e.top_coeff red x]
      split <;> rfl
    rw [Increasing.component_other _ h,map_zero]
    split
    · next hi =>
      erw [e.hull_term red n x,e.top_coeff red x,
        ite_eq_right (show d.height i.val ≠ n from hi.symm ▸ h)]
      rfl
    rfl

theorem hull_injective : Function.Injective (e.hull red) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply (d.heightFiltration X).component_ext
  intro m
  rw [map_zero]
  obtain ⟨x,hx⟩ := (d.heightFiltration X).component_mem m z
  rw [← hx]
  apply ((d.heightFiltration X).term_zero_iff x).mpr
  apply (e.top_zero red x).mp
  erw [← e.hull_term,hx]
  apply sections_ext
  intro i
  rw [e.hull_component,hz]
  split <;> rfl

theorem hull_grade (m : ℤ) (z : d.GrW X) :
    FaceRegular.heightPart d J L m (e.hull red z) ↔ z ∈ (d.heightFiltration X).grade m := by
  constructor
  · intro h
    apply (d.heightFiltration X).mem_grade_iff.mpr
    apply e.hull_injective red
    apply sections_ext
    intro i
    rw [hull_component]
    split
    · rfl
    · next hi => exact (h i hi).symm
  rintro ⟨x,rfl⟩
  intro i hi
  erw [e.hull_term,e.top_coeff,ite_eq_right hi]

end UpperIso

end
end PhaseTwo.Manuscript.Cartan
