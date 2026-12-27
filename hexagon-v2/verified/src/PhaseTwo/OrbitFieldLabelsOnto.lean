import PhaseTwo.OrbitFieldLabelsSquare

/-! When the smaller field splits the group the transition embeddings are surjective. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField OrbitFieldStabilizer OrbitFieldMarkedPair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open OrbitFieldSplit
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive)
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]
variable (F : Type) [Field F] [Algebra K F] [CharP F 2] [Algebra F E] [IsScalarTower K F E]
variable {D : Type} [Field D] [CharP D 2] [Algebra F D] [IsAlgClosed D]
    (h : SplitField.Marked (G.extendField F) D)

include h

theorem coneTransition_onto (L : Type) [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [CharP L 2] [IsAlgClosed L] (p : (G.extendField L).Cone →ₐ[L] L) :
    ∃ J : coneClosures (red.extendField F),
      J.val.map (coneTransition red L F) =
      Orbit.ideal ((G.extendField L).coneAction (red.extendField L).smooth) p := by
  let w := coneModel (red.extendField F) L
  let f := models (HeightField.compose (coneModel red F) w) (coneModel red L)
  let q := p.comp f.toAlgHom
  let I : coneClosures ((red.extendField F).extendField L) :=
    ⟨_,cone_point ((red.extendField F).extendField L) q⟩
  obtain ⟨J,hJ⟩ := cone_onto (red.extendField F) L h I
  refine ⟨J,(transfer_point _ _ _ (coneCompatible red L) (coneCompatible red F)
    (coneCompatible (red.extendField F) L) J.val (p := p) (q := q) ?_).mpr
      (congrArg Subtype.val hJ)⟩
  exact fun b => congrArg p (models_apply (HeightField.compose (coneModel red F) w)
    (coneModel red L) b).symm

theorem coneExtend_onto : Function.Surjective (coneExtend red E F) := by
  let L := AlgebraicClosure E
  let := Algebra.compHom L (algebraMap K E)
  let := IsScalarTower.of_compHom K E L
  let := Algebra.compHom L (algebraMap F E)
  let := IsScalarTower.of_compHom F E L
  have hm : ∀ x : K, algebraMap K L x = algebraMap F L (algebraMap K F x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply K E L,IsScalarTower.algebraMap_apply F E L,
      ← IsScalarTower.algebraMap_apply K F E]
  let := IsScalarTower.of_algebraMap_eq hm
  intro I
  obtain ⟨p,hp⟩ := (cone_geometric red L E I.val).mpr I.property
  obtain ⟨J,hJ⟩ := coneTransition_onto red F h L p
  refine ⟨J,(coneExtend red L E).injective ?_⟩
  rw [coneExtend_comp]
  exact Subtype.ext (hJ.trans hp.symm)

theorem groupExtend_onto : Function.Surjective (groupExtend red E F) := by
  intro J
  obtain ⟨I,hI⟩ := coneExtend_onto red E F h (order (red.extendField E) J)
  refine ⟨(order (red.extendField F)).symm I,(order (red.extendField E)).injective ?_⟩
  rw [order_extend,OrderIso.apply_symm_apply,hI]

end
end PhaseTwo.OrbitFieldLabels
