import CharTwo.VertexStageTower
import CharTwo.VertexDirectStatement

/-!
# Equivariance of transition maps, evaluation and the graded comparison

Test maps commute with the representation on scalar extensions to all
commutative test algebras, including those with nilpotents.
-/
namespace CharTwo.Canonical.Stage.Tower
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {h : Graded U X} (Y : Tower h) (hd : G.separating) {m k : ℕ}

include hd

theorem ordinary_transition (e : m ≤ k) (n : ℕ) :
    Representation.TestMap (Y.ordinary m n) (Y.ordinary k n) (allTransition U e n) := by
  apply test hd
  intro g x
  rw [Y.ordinary_point,Y.ordinary_point,allTransition_act]

theorem degree_transition (e : m ≤ k) (n : ℕ) (j : ℤ) :
    Representation.TestMap (Y.degree m n j) (Y.degree k n j) (degreeMap U e n j) := by
  apply test hd
  intro g x
  rw [Y.degree_point,Y.degree_point]
  exact Subtype.ext (allTransition_act h g e x.val).symm

theorem piece_transition (e : m ≤ k) (n : ℕ) (j : ℤ) :
    Representation.TestMap (Y.piece m n j) (Y.piece k n j) (transition U e n j) := by
  apply test hd
  intro g x
  rw [Y.piece_point,Y.piece_point,transition_act]

theorem degree_subtype (m n : ℕ) (j : ℤ) :
    Representation.TestMap (Y.degree m n j) (Y.ordinary m n) (forget U m n j).range.subtype := by
  apply test hd
  intro g x
  rw [Y.degree_point,Y.ordinary_point]
  rfl

theorem piece_forget (m n : ℕ) (j : ℤ) :
    Representation.TestMap (Y.piece m n j) (Y.ordinary m n) (forget U m n j) := by
  apply test hd
  intro g x
  rw [Y.piece_point,Y.ordinary_point,forget_act]

theorem piece_degree (L : Internal U) (m n : ℕ) (j : ℤ) :
    Representation.TestMap (Y.piece m n j) (Y.degree m n j)
      (ordinaryEquiv L m n j).toLinearMap := by
  apply test hd
  intro g x
  rw [Y.piece_point,Y.degree_point]
  exact Subtype.ext (forget_act h g x).symm

theorem degree_inclusion (L : Internal U) (m n : ℕ) (j : ℤ) :
    Representation.TestMap (Y.degree m n j) (Y.cohomology n j) (degreeInclusion L m n j) := by
  apply test hd
  intro g x
  rw [Y.degree_point,Y.local_point]
  exact (degreeInclusion_act h g L x).symm

theorem piece_inclusion (m n : ℕ) (j : ℤ) :
    Representation.TestMap (Y.piece m n j) (Y.cohomology n j) (inclusion U m n j) := by
  apply test hd
  intro g x
  rw [Y.piece_point,Y.local_point,inclusion_act]

end
end CharTwo.Canonical.Stage.Tower
