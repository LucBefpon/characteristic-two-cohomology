import PhaseTwo.NormalOrbitFiltered

/-! # Application to both literal normalizations after arbitrary finite Galois splitting -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B} {m : ℤ}
    [Field E] [Algebra K E] [CharP E 2]
open HeightField HeightKernel Isotypic

variable {L : Type} [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (G.extendField E)}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
open GaloisLayer

open NormalField DefectGood CharTwo.AffineGroup.AlgebraAction

theorem cone_summand (red : G.Reductive) {Z : G.AlgebraAction (Norm G.Cone)}
    (hz : (G.coneAction red.smooth).Equivariant Z (toNorm K G.Cone))
    (ha : DerivedCover.Absolute red) : GeometricSummand red E L Z := by
  let r := red.extendField E
  obtain ⟨⟨W,hW⟩,_⟩ := lifts r
  have he : DerivedCover.Absolute r := ((theoremD_extension E red).out 1 2).mp ha
  exact TateForm.pull (cone_natural red hz hW.model.equivariant)
    (cone_form r hW.model.equivariant he)

theorem inv_summand (red : G.Reductive) {Z : G.AlgebraAction (Norm G.Involutions)}
    (hz : (G.involutionAction red.smooth).Equivariant Z (toNorm K G.Involutions)) :
    GeometricSummand red E L Z := by
  let r := red.extendField E
  obtain ⟨_,⟨W,hW⟩⟩ := lifts r
  exact TateForm.pull (inv_natural red hz hW.model.equivariant)
    (inv_form r hW.model.equivariant)

variable [FiniteDimensional K E] [IsGalois K E]
include hs

theorem cone_filtered (red : G.Reductive) (d : F.Data) {Z : G.AlgebraAction (Norm G.Cone)}
    (hz : (G.coneAction red.smooth).Equivariant Z (toNorm K G.Cone))
    (ha : DerivedCover.Absolute red) : Nonempty (Filtered red Z d) :=
  GeometricSummand.filtered hs d (cone_summand red hz ha)

theorem inv_filtered (red : G.Reductive) (d : F.Data) {Z : G.AlgebraAction (Norm G.Involutions)}
    (hz : (G.involutionAction red.smooth).Equivariant Z (toNorm K G.Involutions)) :
    Nonempty (Filtered red Z d) :=
  GeometricSummand.filtered hs d (inv_summand red hz)

end PhaseTwo.NormalOrbit
