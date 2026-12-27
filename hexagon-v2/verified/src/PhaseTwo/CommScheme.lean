import PhaseTwo.CommIdeal
import PhaseTwo.ABReviewScalar

/-!
# The derived subgroup scheme and its minimality over a ground field

The closed subgroup is cut out by the universal ideal, with no
choice of a separable splitting field. The use of one algebraic
closure in the construction serves only to verify the group law.
-/
namespace PhaseTwo.Commutator
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct commutatorElement
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {R : Type} [CommRing R] [Algebra K R]

variable (L : Type) [Field L] [Algebra K L]

def pointHom : G.Point R →* (G.extendField L).Point (L ⊗[K] R) :=
  (G.restrictPoint L _).symm.toMonoidHom.comp (Point.extend includeRight)

theorem extend_test (x : G.Point R) :
    ideal (G.extendField L) ≤ RingHom.ker (extendPoint L x).eval.toRingHom ↔
      ideal G ≤ RingHom.ker x.eval.toRingHom := by
  rw [← ideal_extend,Ideal.map_le_iff_le_comap]
  constructor
  · intro h a ha
    have he : (extendPoint L x).eval (Scalar.incl K L A a) = 0 := h ha
    rw [extend_eval] at he
    exact (Scalar.Extends.original K L R).injective (he.trans (map_zero _).symm)
  intro h a ha
  change (extendPoint L x).eval (Scalar.incl K L A a) = 0
  rw [extend_eval,show x.eval a = 0 from h ha,map_zero]

theorem test_at (h : (G.extendField L).separating) (x : G.Point R) :
    pointHom L x ∈ ((Hull.incl (_root_.commutator ((G.extendField L).Point L))).point
      (R := L ⊗[K] R)).range ↔ ideal G ≤ RingHom.ker x.eval.toRingHom := by
  rw [Hull.points,← extend_test L,ideal_hull h]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A]

def equations (red : G.Reductive) : G.SubgroupEquations where
  ideal := ideal G
  points R _ _ :=
    let L := AlgebraicClosure K
    ((Hull.incl (_root_.commutator ((G.extendField L).Point L))).point
      (R := L ⊗[K] R)).range.comap (pointHom L)
  test _ _ _ x := test_at (AlgebraicClosure K)
    ((G.extendField _).separating_of_smooth (red.extendField _).smooth) x

abbrev group (red : G.Reductive) := (equations red).scheme

abbrev incl (red : G.Reductive) := (equations red).incl

theorem closed (red : G.Reductive) : (incl red).ClosedImmersion := (equations red).immersion

theorem finite (red : G.Reductive) : Algebra.FiniteType K (equations red).Coord :=
  (closed red).finite_type

theorem points (red : G.Reductive) (x : G.Point R) :
    x ∈ ((incl red).point (R := R)).range ↔ ideal G ≤ RingHom.ker x.eval.toRingHom := by
  rw [(closed red).points,(equations red).kernel]
  rfl

theorem contains (red : G.Reductive) (R : Type) [CommRing R] [Algebra K R] :
    _root_.commutator (G.Point R) ≤ ((incl red).point (R := R)).range :=
  fun x hx => (points red x).mpr fun _ ha => mem.mp ha R x hx

theorem smallest (red : G.Reductive) {B : Type} [CommRing B] [Algebra K B]
    {Y : AffineGroup K B} {j : Y.Hom G} (hj : j.ClosedImmersion)
    (h : ∀ (S : Type) [CommRing S] [Algebra K S],
      _root_.commutator (G.Point S) ≤ (j.point (R := S)).range)
    (R : Type) [CommRing R] [Algebra K R] :
    ((incl red).point (R := R)).range ≤ (j.point (R := R)).range := by
  intro x hx
  apply (hj.points _).mpr
  apply le_trans _ ((points red x).mp hx)
  intro a ha
  rw [mem]
  intro S _ _ y hy
  exact (hj.points y).mp (h S hy) ha

theorem universal (red : G.Reductive) {B : Type} [CommRing B] [Algebra K B]
    {Y : AffineGroup K B} {j : Y.Hom G} (hj : j.ClosedImmersion)
    (h : ∀ (S : Type) [CommRing S] [Algebra K S],
      _root_.commutator (G.Point S) ≤ (j.point (R := S)).range) :
    ∃! f : (group red).Hom Y, j.comp f = incl red :=
  hj.factor (incl red) (smallest red hj h _ ⟨(group red).generic,rfl⟩)

end
end PhaseTwo.Commutator
