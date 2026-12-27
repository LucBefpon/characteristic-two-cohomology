import PhaseTwo.NormalSplitRetract

/-! # Strict filtrations on the actual normalized coordinate rings -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

variable [CharP K 2] [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    {red : G.Reductive} {m : ℤ}
open HeightField

open DefectGood NormalField CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.TheoremD

include hs

theorem cone (red : G.Reductive) (d : F.Data) {Z : G.AlgebraAction (Norm G.Cone)}
    (hz : (G.coneAction red.smooth).Equivariant Z (toNorm K G.Cone)) :
    Strong red d Z ↔ DerivedCover.Absolute red := by
  constructor
  · rintro ⟨J,_⟩
    exact (good_cone red d hz).mp ⟨J.geometric hs red⟩
  intro ha
  let r := red.extendField L
  let := (SquarePair.domains r).1
  have hi := (Rep.cone_intermediate_iff r d).mp ((geometric_criterion red d).mpr ha)
  obtain ⟨_,_,_,V,_,_,h,hg⟩ := common_normalization r hi
  obtain ⟨⟨W,hW⟩,_⟩ := lifts r
  obtain ⟨s⟩ := normalized_split r hW.model.equivariant h.cone hg
  exact strong_of_retract hs red d
    (s.transport (cone_natural red hz hW.model.equivariant).symm).retract

theorem involutions (red : G.Reductive) (d : F.Data) {Z : G.AlgebraAction (Norm G.Involutions)}
    (hz : (G.involutionAction red.smooth).Equivariant Z (toNorm K G.Involutions)) :
    Strong red d Z := by
  let r := red.extendField L
  let := (SquarePair.domains r).2
  obtain ⟨_,_,_,V,_,h,hg⟩ := involution_normalization r
  obtain ⟨_,⟨W,hW⟩⟩ := lifts r
  obtain ⟨s⟩ := normalized_split r hW.model.equivariant h hg
  exact strong_of_retract hs red d
    (s.transport (inv_natural red hz hW.model.equivariant).symm).retract

end PhaseTwo.NormalSplit
