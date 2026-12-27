import PhaseTwo.NormalFieldUnique

/-! # Rational actions on the two literal normalizations over the original field -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.Geometric
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K A B C : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]
open DefectGood

theorem geometric_involutions [IsAlgClosed K] :
    ∃ Y : G.AlgebraAction (Norm G.Involutions),
      Normalizes (G.involutionAction red.smooth) Y (toNorm K G.Involutions) ∧
      ∀ (F : G.Flag) (d : F.Data), Nonempty (d.GoodFiltration Y) := by
  let := (SquarePair.domains red).2
  obtain ⟨D,_,_,Z,i,hz,hg⟩ := involution_normalization red
  obtain ⟨Y,hY⟩ := Rep.normalizing_action hz
  exact ⟨Y,hY,fun F d => Rep.literal_good red hY.equivariant
    ⟨D,inferInstance,inferInstance,Z,i,hz,⟨(hg.good F d).choose⟩⟩⟩

theorem cone_scalar : Scalar.Extends K L (G.scalarCone L red.smooth) := by
  let := (SquarePair.tensor_domains red L).1
  exact G.scalarCone_extends L red.smooth

omit [CharP L 2] in
include red in
theorem inv_scalar : Scalar.Extends K L (G.scalarI L) := by
  let := (SquarePair.tensor_domains red L).2
  exact G.scalarI_extends L

theorem cone_coaction (x : G.Cone) :
    ((G.extendField L).coneAction (red.extendField L).smooth).ρ (G.scalarCone L red.smooth x) =
      (cone_scalar red L).coactionMap A ((G.coneAction red.smooth).ρ x) := by
  let := (SquarePair.tensor_domains red L).1
  exact (cone_scalar red L).coaction_of_point _ _ (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) x

theorem inv_coaction (x : G.Involutions) :
    ((G.extendField L).involutionAction (red.extendField L).smooth).ρ (G.scalarI L x) =
      (inv_scalar red L).coactionMap A ((G.involutionAction red.smooth).ρ x) := by
  let := (SquarePair.tensor_domains red L).2
  exact (inv_scalar red L).coaction_of_point _ _ (G.scalarI_point L red.smooth) x

theorem lifts : (∃ Y, Lift (G.coneAction red.smooth) Y) ∧
    (∃ Y, Lift (G.involutionAction red.smooth) Y) := by
  let M := AlgebraicClosure K
  let r := red.extendField M
  obtain ⟨_,_⟩ := SquarePair.domains red
  obtain ⟨_,_⟩ := SquarePair.domains r
  obtain ⟨Z,hZ,_⟩ := Rep.cone_literal_tests r
  obtain ⟨W,hW,_⟩ := geometric_involutions r
  have sep := (G.extendField M).separating_of_smooth r.smooth
  exact ⟨lift_exists (cone_scalar red M) sep (cone_coaction red M) (criteria r).1 hZ,
    lift_exists (inv_scalar red M) sep (inv_coaction red M) (criteria r).2 hW⟩

end PhaseTwo.NormalField
