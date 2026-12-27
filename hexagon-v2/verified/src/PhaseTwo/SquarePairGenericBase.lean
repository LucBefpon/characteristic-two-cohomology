import PhaseTwo.SquarePairGeneric

/-! # Transporting a rational generic partner along an arbitrary field extension -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open Rep CharTwo.AffineGroup.AlgebraAction

theorem lift_generic {K L B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra L C] [IsDomain B] [IsDomain C]
    [Algebra K (FractionRing C)] [IsScalarTower K L (FractionRing C)]
    {j : B →+* C} (h : Scalar.Extends K L j) :
    ∃ u : FractionRing B →ₐ[K] FractionRing C, u.comp (generic K B) = h.point (generic L C) := by
  let u : FractionRing B →ₐ[K] FractionRing C :=
    { toRingHom := Degree.fieldMap j h.injective
      commutes' := fun k => by
        rw [IsScalarTower.algebraMap_apply K B (FractionRing B)]
        exact (Degree.fieldMap_apply j h.injective _).trans
          ((h.point (generic L C)).commutes k) }
  exact ⟨u,AlgHom.ext fun b => Degree.fieldMap_apply j h.injective b⟩

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem forward_generic_base [IsDomain G.Cone] [IsDomain (G.extendField L).Cone]
    {f : G.Involutions →ₐ[K] FractionRing G.Cone}
    (h : Paired red (generic K G.Cone) (f)) :
    ∃ y, Paired (red.extendField L) (generic L (G.extendField L).Cone) (y) := by
  let R := FractionRing (G.extendField L).Cone
  let := Algebra.compHom R (algebraMap K L)
  let := IsScalarTower.of_compHom K L R
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨u,hu⟩ := lift_generic (G.scalarCone_extends L red.smooth)
  refine ⟨FieldTest.lift (G.scalarI_extends L) (u.comp f),(paired_base red L _ _).mpr ?_⟩
  have e : (G.scalarI_extends L).point
      (FieldTest.lift (G.scalarI_extends L) (u.comp f)) = u.comp f :=
    (FieldTest.points (G.scalarI_extends L)).symm_apply_apply _
  rw [e,← hu]
  exact h.map u

theorem backward_generic_base [IsDomain G.Involutions] [IsDomain (G.extendField L).Involutions]
    {f : G.Cone →ₐ[K] FractionRing G.Involutions}
    (h : Paired red (f) (generic K G.Involutions)) :
    ∃ y, Paired (red.extendField L) (y) (generic L (G.extendField L).Involutions) := by
  let R := FractionRing (G.extendField L).Involutions
  let := Algebra.compHom R (algebraMap K L)
  let := IsScalarTower.of_compHom K L R
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨u,hu⟩ := lift_generic (G.scalarI_extends L)
  refine ⟨FieldTest.lift (G.scalarCone_extends L red.smooth) (u.comp f),(paired_base red L _ _).mpr ?_⟩
  have e : (G.scalarCone_extends L red.smooth).point
      (FieldTest.lift (G.scalarCone_extends L red.smooth) (u.comp f)) = u.comp f :=
    (FieldTest.points (G.scalarCone_extends L red.smooth)).symm_apply_apply _
  rw [e,← hu]
  exact h.map u

end
end PhaseTwo.SquarePair
