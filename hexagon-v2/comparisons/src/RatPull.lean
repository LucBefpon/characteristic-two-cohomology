import RatAlongNatural
import RatBridge

/-!
# The restriction in Theorem A is the canonical derived restriction

There is no choice of comparison map or assumption of a natural family
in the main equality. The last result identifies any family satisfying
the two standard compatibility conditions with the same restriction.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {H : AffineGroup K B}

section Finite
variable [Module.Finite K A] [Module.Finite K B] (f : G.Hom H)

def restrict (n : ℕ) : RatCoh.H H n →ₗ[K] RatCoh.H G n := (Along.unit f).onDerived n

def compareUnit : Over f (trivialResolution H) (trivialResolution G) where
  map n := ((Along.unit f).term n).map
  equivariant n := ((Along.unit f).term n).equivariant
  start c := (Along.unit f).term_embed c
  comm n x := (Along.unit f).term_comm n x

theorem compareUnit_onH (n : ℕ) :
    (compareUnit f).invMap.onH n = restrict f n := rfl

end Finite

namespace First
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  (φ : G.Hom H)
attribute [local instance] finite_first finite_dist

theorem comparison_restrict (n : ℕ) (x : RatCoh.H H.firstGroup n) :
    φ.pullExt (comparison H n x).val = (comparison G n (restrict φ.first n x)).val :=
  arbitrary_restriction H φ (compareUnit φ.first) n x

theorem comparison_unique_restriction
    (r : ∀ n {X Y}, Along φ.first X Y →
      ((derived H.firstGroup).V n X →ₗ[K] (derived G.firstGroup).V n Y))
    (hr : Along.Compatible φ.first r) (n : ℕ) (x : RatCoh.H H.firstGroup n) :
    φ.pullExt (comparison H n x).val =
      (comparison G n (r n (Along.unit φ.first) x)).val :=
  (comparison_restrict φ n x).trans (congrArg (fun y => (comparison G n y).val)
    (LinearMap.congr_fun (Along.unique φ.first r hr n (Along.unit φ.first)).symm x))

theorem restrict_cup {p q : ℕ} (x : RatCoh.H H.firstGroup p) (y : RatCoh.H H.firstGroup q) :
    restrict φ.first (p+q) (cup H.firstGroup x y) =
      cup G.firstGroup (restrict φ.first p x) (restrict φ.first q y) := by
  apply (comparison G (p+q)).injective
  apply Subtype.ext
  exact (comparison_restrict φ _ _).symm.trans
    ((congrArg φ.pullExt (comparison_cup H x y)).trans
      ((map_mul φ.pullExt _ _).trans
        ((congrArg₂ (· * ·) (comparison_restrict φ p x) (comparison_restrict φ q y)).trans
          (comparison_cup G _ _).symm)))

theorem restrict_unit : restrict φ.first 0 (oneClass H.firstGroup) = oneClass G.firstGroup :=
  (comparison G 0).injective (Subtype.ext ((comparison_restrict φ 0 _).symm.trans
    ((congrArg φ.pullExt (comparison_unit H)).trans
      ((map_one φ.pullExt).trans (comparison_unit G).symm))))

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.First.comparison_restrict
#print axioms CharTwo.RatCoh.First.comparison_unique_restriction
#print axioms CharTwo.RatCoh.First.restrict_cup
#print axioms CharTwo.RatCoh.First.restrict_unit
