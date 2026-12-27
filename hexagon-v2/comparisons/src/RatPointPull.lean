import RatPointResolution
import RatRestrict

/-!
# Restriction of resolutions in the test convention

We restrict by precomposing the natural action with f(R) on every
test algebra. An arbitrary equivariant comparison over f computes
the printed restriction. One such comparison is constructed here.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup
open scoped TensorProduct
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {H : AffineGroup K B} (f : G.Hom H)

namespace PointRep
variable {M : Type} [AddCommGroup M] [Module K M] (X : PointRep H M)

def restrict : PointRep G M where
  act S _ _ := (X.act S).comp f.point
  natural e g x := X.natural e (f.point g) x

theorem restrict_comodule [Module.Finite K A] :
    (X.restrict f).comodule = pullRep f X.comodule := by
  apply Comodule.ext
  intro m
  change TensorProduct.comm K A M (X.act A (f.point G.generic) (1 ⊗ₜ[K] m)) = _
  rw [← X.recover, pullRep_coact]
  exact (TensorProduct.comm K M A).symm_apply_apply _

theorem fixed_restrict {x : M} (h : X.IsFixed x) : (X.restrict f).IsFixed x :=
  fun S _ _ g => h S (f.point g)

end PointRep

variable (I : PointResolution H) (J : PointResolution G)

structure PointOver where
  map : ∀ n, I.V n →ₗ[K] J.V n
  equivariant : ∀ n, ((I.action n).restrict f).Equivariant (J.action n) (map n)
  start : ∀ c : K, map 0 (I.start c) = J.start c
  comm : ∀ i x, J.d i (map i x) = map (i+1) (I.d i x)

namespace PointOver
variable {f I J} (u : PointOver f I J)

def invMap : Cpx.Map I.inv J.inv where
  f n := ((u.map n).comp (I.action n).invariants.subtype).codRestrict _ fun x =>
    PointRep.map_fixed (u.equivariant n) ((I.action n).fixed_restrict f x.property)
  comm _ x := Subtype.ext (u.comm _ x.val)

variable [Module.Finite K A] [Module.Finite K B]

def asOver : Over f I.terms J.terms where
  map := u.map
  equivariant n := by
    have h := (PointRep.equivariant_iff _ _ _).mp (u.equivariant n)
    rw [PointRep.restrict_comodule] at h
    exact h
  start := u.start
  comm := u.comm

theorem cohomology_comm (n : ℕ) (x : I.inv.H n) :
    J.cohomology n (u.invMap.onH n x) = u.asOver.invMap.onH n (I.cohomology n x) := by
  obtain ⟨z, rfl⟩ := I.inv.onto n x
  rfl

variable (f I J)
def compare [CharP K 2] : PointOver f I J where
  map := (Over.compare f I.terms J.terms).map
  equivariant n := by
    erw [PointRep.equivariant_iff, PointRep.restrict_comodule]
    exact (Over.compare f I.terms J.terms).equivariant n
  start := (Over.compare f I.terms J.terms).start
  comm := (Over.compare f I.terms J.terms).comm

end PointOver

namespace First
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] (φ : G.Hom H)
attribute [local instance] finite_first finite_dist
variable (P : PointResolution H.firstGroup) (Q : PointResolution G.firstGroup)

theorem points_restrict (u : PointOver φ.first P Q) (n : ℕ) (x : P.inv.H n) :
    φ.pullExt (pointsComparison H P n x).val =
      (pointsComparison G Q n (u.invMap.onH n x)).val :=
  (toFirst_restrict φ P.terms Q.terms u.asOver n (P.cohomology n x)).trans
    (congrArg (fun y => (toFirst G Q.terms n y).val) (u.cohomology_comm n x).symm)

theorem points_independent (u v : PointOver φ.first P Q) (n : ℕ) :
    u.invMap.onH n = v.invMap.onH n :=
  LinearMap.ext fun x => (pointsComparison G Q n).injective
    (Subtype.ext ((points_restrict φ P Q u n x).symm.trans (points_restrict φ P Q v n x)))

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.PointRep.restrict_comodule
#print axioms CharTwo.RatCoh.PointOver.compare
#print axioms CharTwo.RatCoh.First.points_restrict
#print axioms CharTwo.RatCoh.First.points_independent
