import PhaseTwo.NormalSplitTransport

/-! # Theorem D(5) with ground-field induced factors for a split group -/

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

open NormalField

include hs

theorem tests (red : G.Reductive) (d : F.Data) {Z : G.AlgebraAction (Norm G.Cone)}
    (hz : (G.coneAction red.smooth).Equivariant Z (toNorm K G.Cone)) :
    List.TFAE [DerivedCover.Absolute red,
      Nonempty (Series d (G.coneAction red.smooth)) ∨ Nonempty (Series d Z),
      Intermediate d (G.coneAction red.smooth),
      NormalSplit.SubalgebraGood d Z (toNorm K G.Cone),
      Nonempty (Series d Z), Strong red d Z, GeometricallyGood Z] := by
  let r := NormalField.tests d red hz
  tfae_have 1 ↔ 6 := (cone hs red d hz).symm
  tfae_have 6 → 5 := fun ⟨J,_⟩ => ⟨J⟩
  tfae_have 5 → 2 := Or.inr
  tfae_have 2 → 1 := by
    intro h
    apply (r.out 2 1).mp
    change GoodAt d (G.coneAction red.smooth) ∨ GoodAt d Z
    rcases h with J | J
    · exact Or.inl (J.map fun j => j.geometric hs red)
    exact Or.inr (J.map fun j => j.geometric hs red)
  tfae_have 5 → 3 := by
    let := (SquarePair.domains red).1
    exact fun h => ⟨_,inferInstance,inferInstance,Z,_,
      literal_intermediate (AlgHom.id K _) Function.injective_id (fun _ => rfl) hz,h⟩
  tfae_have 3 → 1 := by
    rintro ⟨_,_,_,V,i,hi,⟨J⟩⟩
    exact (r.out 3 1).mp (show GoodIntermediateAt d (G.coneAction red.smooth) from
      ⟨_,inferInstance,inferInstance,V,i,hi,⟨J.geometric hs red⟩⟩)
  tfae_have 5 → 4 := fun ⟨J⟩ => NormalSplit.top_good _ J
  tfae_have 4 → 1 := by
    rintro ⟨S,hS,V,hV,⟨J⟩⟩
    exact (r.out 4 1).mp (show GoodSubalgebraAt d Z (toNorm K G.Cone) from
      ⟨S,hS,V,hV,⟨J.geometric hs red⟩⟩)
  tfae_have 1 ↔ 7 := (simultaneous red hz).out 1 5
  tfae_finish

theorem theoremD_split (red : G.Reductive) (d : F.Data) :
    ∃ (Y : G.AlgebraAction (Norm G.Cone)) (Z : G.AlgebraAction (Norm G.Involutions)),
      Lift (G.coneAction red.smooth) Y ∧ Lift (G.involutionAction red.smooth) Z ∧
      Strong red d Z ∧
      List.TFAE [DerivedCover.Absolute red,
        Nonempty (Series d (G.coneAction red.smooth)) ∨ Nonempty (Series d Y),
        Intermediate d (G.coneAction red.smooth),
        NormalSplit.SubalgebraGood d Y (toNorm K G.Cone),
        Nonempty (Series d Y), Strong red d Y, GeometricallyGood Y] := by
  obtain ⟨⟨Y,hY⟩,⟨Z,hZ⟩⟩ := lifts red
  exact ⟨Y,Z,hY,hZ,involutions hs red d hZ.model.equivariant,
    NormalSplit.tests hs red d hY.model.equivariant⟩

end PhaseTwo.NormalSplit
