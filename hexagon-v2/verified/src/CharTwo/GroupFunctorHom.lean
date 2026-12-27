import CharTwo.GroupReconstruction
import CharTwo.VertexClosedFunctor

/-! # The coordinate description of every natural group homomorphism -/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A B C L R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [Field L] [Algebra K L]

namespace GroupFunctor
variable {F H J : GroupFunctor K}


/-- Morphisms between group-valued functors. -/
structure Hom (F H : GroupFunctor K) where
  app : ∀ (R : Type) [CommRing R] [Algebra K R], F.obj R →* H.obj R
  natural : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (u : R →ₐ[K] S) (x : F.obj R), H.map u (app R x) = app S (F.map u x)

def Hom.id (F : GroupFunctor K) : F.Hom F where
  app _ _ _ := MonoidHom.id _
  natural _ _ := rfl

def Hom.comp (g : H.Hom J) (f : F.Hom H) : F.Hom J where
  app R _ _ := (g.app R).comp (f.app R)
  natural u x := (g.natural u _).trans (congrArg (g.app _) (f.natural u x))

namespace Coordinates
variable (P : F.Coordinates A) (Q : H.Coordinates B) (U : J.Coordinates C)

theorem natural_inverse (u : R →ₐ[K] S) (x : F.obj R) :
    Point.extend u ((P.points R).symm x) = (P.points S).symm (F.map u x) := by
  apply (P.points S).injective
  rw [P.points_natural,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

def Represents (t : F.Hom H) (f : P.groupScheme.Hom Q.groupScheme) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (p : P.groupScheme.Point S),
    Q.points S (f.point p) = t.app S (P.points S p)

theorem represent (t : F.Hom H) : ∃! f, P.Represents Q t f := by
  let m (S : Type) [CommRing S] [Algebra K S] :=
    (Q.points S).symm.toMonoidHom.comp ((t.app S).comp (P.points S).toMonoidHom)
  have hm (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (u : R →ₐ[K] S)
      (p : P.groupScheme.Point R) : Point.extend u (m R p) = m S (Point.extend u p) := by
    change Point.extend u ((Q.points R).symm (t.app R (P.points R p))) =
      (Q.points S).symm (t.app S (P.points S (Point.extend u p)))
    rw [Q.natural_inverse,t.natural,P.points_natural]
  obtain ⟨f,hf,_⟩ := AffineGroup.Hom.represent_natural m hm
  have h : P.Represents Q t f := by
    intro S _ _ p
    rw [hf]
    exact (Q.points S).apply_symm_apply _
  exact ⟨f,h,fun g hg => AffineGroup.Hom.generic_ext
    ((Q.points A).injective ((hg _ _).trans (h _ _).symm))⟩

def induced (t : F.Hom H) : P.groupScheme.Hom Q.groupScheme :=
  (P.represent Q t).choose

theorem induced_point (t : F.Hom H) (p : P.groupScheme.Point R) :
    Q.points R ((P.induced Q t).point p) = t.app R (P.points R p) :=
  (P.represent Q t).choose_spec.1 _ _

theorem induced_id : P.induced P (Hom.id F) = AffineGroup.Hom.id P.groupScheme := by
  apply AffineGroup.Hom.generic_ext
  apply (P.points A).injective
  rw [P.induced_point]
  rfl

theorem induced_comp (g : H.Hom J) (f : F.Hom H) :
    P.induced U (g.comp f) = (Q.induced U g).comp (P.induced Q f) := by
  apply AffineGroup.Hom.generic_ext
  apply (U.points A).injective
  let x := P.groupScheme.generic
  change U.points A ((P.induced U (g.comp f)).point x) =
    U.points A ((Q.induced U g).point ((P.induced Q f).point x))
  rw [P.induced_point,Q.induced_point,P.induced_point]
  rfl

def transform (f : P.groupScheme.Hom Q.groupScheme) : F.Hom H where
  app S _ _ := (Q.points S).toMonoidHom.comp (f.point.comp (P.points S).symm.toMonoidHom)
  natural := by
    intro R S _ _ _ _ u x
    change H.map u (Q.points R (f.point ((P.points R).symm x))) =
      Q.points S (f.point ((P.points S).symm (F.map u x)))
    rw [←Q.points_natural,←P.natural_inverse]
    rfl

def homEquiv : (F.Hom H) ≃ (P.groupScheme.Hom Q.groupScheme) where
  toFun := P.induced Q
  invFun := P.transform Q
  left_inv t := by
    have he : (P.transform Q (P.induced Q t)).app = t.app := by
      funext R _ _
      apply MonoidHom.ext
      intro x
      exact (P.induced_point Q t ((P.points R).symm x)).trans
        (congrArg (t.app R) ((P.points R).apply_symm_apply x))
    exact (by
      generalize P.transform Q (P.induced Q t) = v at *
      cases v
      cases t
      cases he
      rfl)
  right_inv f := by
    apply AffineGroup.Hom.generic_ext
    apply (Q.points A).injective
    rw [P.induced_point]
    change Q.points A (f.point ((P.points A).symm (P.points A P.groupScheme.generic))) = _
    rw [MulEquiv.symm_apply_apply]

end Coordinates
end GroupFunctor
end
end CharTwo

