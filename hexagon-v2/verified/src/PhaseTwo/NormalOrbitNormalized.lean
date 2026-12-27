import PhaseTwo.NormalOrbitUnique

/-! # Geometric Tate retractions on the normalized rings and their scalar forms -/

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

open NormalField DefectGood CharTwo.AffineGroup.AlgebraAction

def TateForm (red : G.Reductive) (E : Type) [Field E] [Algebra K E] [CharP E 2]
    [IsAlgClosed E] (X : G.AlgebraAction B) : Prop :=
  Nonempty (SplitAlgebra ((G.extendField E).tateUntwist (red.extendField E).smooth) (action E X))

variable {C : Type} [CommRing C] [Algebra K C] {Y : G.AlgebraAction C}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem scalar_iso (E : Type) [Field E] [Algebra K E] {e : B ≃ₐ[K] C} (he : RationalIso X Y e) :
    RationalIso (action E X) (action E Y)
      (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e) := by
  apply rationalIso_of_equivariant
  exact scalar_equivariant (Scalar.Extends.original K E B) (Scalar.Extends.original K E C)
    (action_scalar E X) (action_scalar E Y)
    (fun x => Algebra.TensorProduct.map_tmul (AlgHom.id E E) e.toAlgHom (1:E) x) he.forward

variable [IsAlgClosed E]

omit [CharP K 2] in
theorem TateForm.pull {e : B ≃ₐ[K] C} (he : RationalIso X Y e) (h : TateForm red E Y) :
    TateForm red E X := by
  obtain ⟨s⟩ := h
  exact ⟨s.transport (scalar_iso E he).symm⟩

theorem cone_form (red : G.Reductive)
    {Z : G.AlgebraAction (Norm G.Cone)}
    (hz : (G.coneAction red.smooth).Equivariant Z (toNorm K G.Cone))
    (ha : DerivedCover.Absolute red) : TateForm red E Z := by
  let r := red.extendField E
  let := (SquarePair.domains r).1
  obtain ⟨F⟩ := flag_existence E _ r
  obtain ⟨b⟩ := F.data_exists r
  have hi := (Rep.cone_intermediate_iff r b).mp ((geometric_criterion red b).mpr ha)
  obtain ⟨_,_,_,V,_,_,h,hg⟩ := common_normalization r hi
  obtain ⟨⟨W,hW⟩,_⟩ := lifts r
  obtain ⟨s⟩ := NormalSplit.normalized_split r hW.model.equivariant h.cone hg
  exact ⟨s.transport (cone_natural red hz hW.model.equivariant).symm⟩

theorem inv_form (red : G.Reductive) {Z : G.AlgebraAction (Norm G.Involutions)}
    (hz : (G.involutionAction red.smooth).Equivariant Z (toNorm K G.Involutions)) :
    TateForm red E Z := by
  let r := red.extendField E
  let := (SquarePair.domains r).2
  obtain ⟨_,_,_,V,_,h,hg⟩ := involution_normalization r
  obtain ⟨_,⟨W,hW⟩⟩ := lifts r
  obtain ⟨s⟩ := NormalSplit.normalized_split r hW.model.equivariant h hg
  exact ⟨s.transport (inv_natural red hz hW.model.equivariant).symm⟩

end PhaseTwo.NormalOrbit
