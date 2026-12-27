import PhaseTwo.NormalFieldArbitrary

/-! # Geometric normality of both literal normalizations, with their canonical base-change maps -/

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

theorem cone_comparison :
    letI := (SquarePair.domains red).1
    letI := (SquarePair.domains (red.extendField L)).1
    Scalar.Extends K L (normMap (cone_scalar red L)) := by
  let E := AlgebraicClosure K
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  let := (SquarePair.domains red).1
  let := (SquarePair.domains (red.extendField L)).1
  let := (SquarePair.domains (red.extendField E)).1
  let := (SquarePair.domains (red.extendField M)).1
  have h := comparison (cone_scalar red E) (cone_coaction red E)
    (criteria (red.extendField E)).1
  obtain ⟨Z,hZ,_⟩ := Rep.cone_literal_tests (red.extendField M)
  exact comparison_arbitrary (cone_scalar red L) (cone_scalar red M)
    (cone_scalar red E) h hZ.squares

theorem inv_comparison :
    letI := (SquarePair.domains red).2
    letI := (SquarePair.domains (red.extendField L)).2
    Scalar.Extends K L (normMap (inv_scalar red L)) := by
  let E := AlgebraicClosure K
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  let := (SquarePair.domains red).2
  let := (SquarePair.domains (red.extendField L)).2
  let := (SquarePair.domains (red.extendField E)).2
  let := (SquarePair.domains (red.extendField M)).2
  have h := comparison (inv_scalar red E) (inv_coaction red E)
    (criteria (red.extendField E)).2
  obtain ⟨Z,hZ,_⟩ := geometric_involutions (red.extendField M)
  exact comparison_arbitrary (inv_scalar red L) (inv_scalar red M)
    (inv_scalar red E) h hZ.squares

end PhaseTwo.NormalField
