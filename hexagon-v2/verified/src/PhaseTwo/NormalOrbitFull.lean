import PhaseTwo.NormalOrbitTests
import PhaseTwo.SplitField

/-! # Theorem D(5) via strict isotypic filtrations over every ground field -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B} {m : ℤ}

open HeightField HeightKernel Isotypic

open NormalField

variable (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem ground (red : G.Reductive) :
    ∃ (Y : G.AlgebraAction (Norm G.Cone)) (Z : G.AlgebraAction (Norm G.Involutions)),
      Lift (G.coneAction red.smooth) Y ∧ Lift (G.involutionAction red.smooth) Z ∧
      ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
      ∃ (F : ((G.extendField E).extendField L).Flag)
        (σ : (splitTorus E F.rank).Hom (G.extendField E)),
        (∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t) ∧
        Nonempty F.Data ∧ ∀ d : F.Data,
          Nonempty (Filtered red Z d) ∧
          List.TFAE [DerivedCover.Absolute red,
            Nonempty (Filtered red (G.coneAction red.smooth) d) ∨ Nonempty (Filtered red Y d),
            Intermediate red d (G.coneAction red.smooth),
            NormalOrbit.SubalgebraGood red d Y (toNorm K G.Cone),
            Nonempty (Filtered red Y d), GeometricallyGood Y] := by
  obtain ⟨⟨Y,hY⟩,⟨Z,hZ⟩⟩ := lifts red
  obtain ⟨E,hf,hg,F,σ,hs⟩ := SplitField.exists_galois (L := L) red
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  let r := (red.extendField E).extendField L
  exact ⟨Y,Z,hY,hZ,E,hf,hg,F,σ,hs,F.data_exists r,fun d =>
    ⟨inv_filtered hs red d hZ.model.equivariant,
      NormalOrbit.tests hs red d hY.model.equivariant⟩⟩

end PhaseTwo.NormalOrbit

namespace PhaseTwo
open CharTwo CharTwo.AffineGroup NormalOrbit NormalField
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem theoremD_ground (red : G.Reductive) :
    ∃ (Y : G.AlgebraAction (Norm G.Cone)) (Z : G.AlgebraAction (Norm G.Involutions)),
      Lift (G.coneAction red.smooth) Y ∧ Lift (G.involutionAction red.smooth) Z ∧
      let L := AlgebraicClosure K
      ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
      ∃ (F : ((G.extendField E).extendField L).Flag)
        (σ : (splitTorus E F.rank).Hom (G.extendField E)),
        (∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t) ∧
        Nonempty F.Data ∧ ∀ d : F.Data,
          Nonempty (Filtered red Z d) ∧
          List.TFAE [DerivedCover.Absolute red,
            Nonempty (Filtered red (G.coneAction red.smooth) d) ∨ Nonempty (Filtered red Y d),
            Intermediate red d (G.coneAction red.smooth),
            NormalOrbit.SubalgebraGood red d Y (toNorm K G.Cone),
            Nonempty (Filtered red Y d), GeometricallyGood Y] :=
  NormalOrbit.ground (AlgebraicClosure K) red

end PhaseTwo
