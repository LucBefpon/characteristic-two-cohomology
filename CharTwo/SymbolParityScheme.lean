import CharTwo.SymbolParityZeta
import CharTwo.GroupFunctor
import CharTwo.VertexClosedFunctor

/-! # Representation of the parity homomorphism by an affine group scheme morphism -/
noncomputable section
namespace CharTwo
set_option autoImplicit false
namespace MuTwo
open Polynomial
variable (K : Type) [Field K]

def functor : GroupFunctor K where
  obj R _ _ := rootsOfUnity 2 R
  group _ _ _ := inferInstance
  map f := restrictRootsOfUnity f 2
  id _ _ _ _ := Subtype.ext (Units.ext rfl)
  comp _ _ _ := Subtype.ext (Units.ext rfl)

def ideal : Ideal (Polynomial K) := Ideal.span {X^2 - 1}
abbrev Coord := Polynomial K ⧸ ideal K
abbrev quotient := Ideal.Quotient.mkₐ K (ideal K)
def t : Coord K := quotient K X

theorem sq : (t K)^2 = 1 := by
  have h : quotient K (X^2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [map_sub,map_pow,map_one] at h
  exact sub_eq_zero.mp h

theorem finite_type : Algebra.FiniteType K (Coord K) :=
  Algebra.FiniteType.of_surjective (quotient K) (Ideal.Quotient.mkₐ_surjective _ _)

variable {R : Type} [CommRing R] [Algebra K R]

def evaluate (z : rootsOfUnity 2 R) : Coord K →ₐ[K] R := by
  let f := Polynomial.aeval (R := K) (z.val : R)
  have h : ideal K ≤ RingHom.ker f.toRingHom := by
    rw [ideal,Ideal.span_singleton_le_iff_mem]
    change f (X^2 - 1) = 0
    rw [map_sub,map_pow,map_one,show f X = (z.val : R) from aeval_X _,
      (mem_rootsOfUnity' 2 z.val).mp z.property,sub_self]
  exact Ideal.Quotient.liftₐ (ideal K) f (fun _ ha => h ha)

theorem eval_t (z : rootsOfUnity 2 R) : evaluate K z (t K) = (z.val : R) :=
  Polynomial.aeval_X (R := K) (z.val : R)

theorem hom_ext {f g : Coord K →ₐ[K] R} (h : f (t K) = g (t K)) : f = g :=
  Ideal.Quotient.algHom_ext K (Polynomial.algHom_ext h)

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K →ₐ[K] R) ≃ rootsOfUnity 2 R where
  toFun f := rootsOfUnity.mkOfPowEq (f (t K)) (by rw [← map_pow,sq,map_one])
  invFun := evaluate K
  left_inv _ := hom_ext K (eval_t K _)
  right_inv z := Subtype.ext (Units.ext (eval_t K z))

def coordinates : (functor K).Coordinates (Coord K) where
  chart := chart K
  natural _ _ := Subtype.ext (Units.ext rfl)

abbrev group := (coordinates K).groupScheme
def points (R : Type) [CommRing R] [Algebra K R] : (group K).Point R ≃* rootsOfUnity 2 R :=
  (coordinates K).points R

theorem points_t (x : (group K).Point R) : ((points K R x).val : R) = x.eval (t K) := rfl

theorem natural {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (x : (group K).Point R) :
    points K S (AffineGroup.Point.extend f x) = restrictRootsOfUnity f 2 (points K R x) :=
  (coordinates K).points_natural f x

end MuTwo

namespace AffineGroup.Flag.Data
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

theorem zeta_represented :
    ∃! f : (MuTwo.group K).Hom G, ∀ (R : Type) [CommRing R] [Algebra K R]
      (x : (MuTwo.group K).Point R), f.point x = d.zeta R (MuTwo.points K R x) := by
  refine Hom.represent_natural
    (fun R _ _ => (d.zeta R).comp (MuTwo.points K R).toMonoidHom) ?_
  intro R S _ _ _ _ f x
  change Point.extend f (d.zeta R (MuTwo.points K R x)) =
    d.zeta S (MuTwo.points K S (Point.extend f x))
  rw [d.zeta_natural,MuTwo.natural]

def zetaHom : (MuTwo.group K).Hom G := d.zeta_represented.choose

theorem zetaHom_point {R : Type} [CommRing R] [Algebra K R] (x : (MuTwo.group K).Point R) :
    d.zetaHom.point x = d.zeta R (MuTwo.points K R x) :=
  d.zeta_represented.choose_spec.1 R x

end AffineGroup.Flag.Data
end CharTwo
