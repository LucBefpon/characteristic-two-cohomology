import PhaseTwo.HeightGradedGrade
import PhaseTwo.HeightTower

/-! # Consistency of associated graded base change in a tower of fields -/

namespace PhaseTwo.HeightGraded
noncomputable section
open CharTwo HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {U : Increasing K R} {V : Increasing L S} {e : R →+* S}

variable {E T : Type} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    [CommRing T] [Algebra E T] {W : Increasing E T} {f : R →+* T}

theorem through_eq (h : Scalar.Extends K L e) (k : Scalar.Extends K E f)
    {j : S →+* T} (t : Scalar.Extends L E j) (hj : ∀ x, j (e x) = f x) (y : S) :
    j y = intermediate h k y := by
  obtain ⟨s,hs⟩ := h.expand y
  rw [← hs,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ground_scale t,ground_scale (intermediate_extends h k),intermediate_ground,hj]

namespace Base
variable (b : Base U V e)

variable (c : Base U W f)

/-- If two filtered algebras are models over a common base, their
intermediate comparison extends the filtration as well. -/
theorem through : Base V W (intermediate b.scalar c.scalar) := by
  refine ⟨intermediate_extends b.scalar c.scalar,fun m => ?_⟩
  rw [← b.layers,extend_tower,c.layers]

theorem reesMap_ground (a : U.rees) :
    (b.through c).reesMap (b.reesMap a) = c.reesMap a := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  refine Finsupp.ext fun m => ?_
  rw [coeff,b.coeff,c.coeff,intermediate_ground]

theorem theta_ground (z : U.Gr) : (b.through c).theta (b.theta z) = c.theta z := by
  obtain ⟨a,rfl⟩ := U.proj_surjective z
  exact congrArg W.proj (b.reesMap_ground c a)

theorem reesMap_through (a : V.rees) :
    (b.through c).reesMap a = intermediate b.rees_extends c.rees_extends a :=
  through_eq b.rees_extends c.rees_extends (b.through c).rees_extends
    (b.reesMap_ground c) a

theorem theta_through (z : V.Gr) :
    (b.through c).theta z = intermediate b.extends_theta c.extends_theta z :=
  through_eq b.extends_theta c.extends_theta (b.through c).extends_theta
    (b.theta_ground c) z

end Base
end
end PhaseTwo.HeightGraded
