import PhaseTwo.ManuscriptPicardFlat

/-!
# Conjugation along polynomial paths on the reduced varieties

A path in the covering group acts by conjugation both on its own
reduced unipotent variety and on that of the base.  Specialization
to the endpoints is computed on arbitrary test algebras.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

namespace Path

def ev (K : Type) [Field K] [Algebra K T] (t : T) : T[X] →ₐ[K] T :=
  (Polynomial.aeval t).restrictScalars K

theorem ev_apply (t : T) (a : T[X]) : ev K t a = a.eval t := rfl

def fixed (x : H.Point T) : H.Point T[X] := Point.extend Polynomial.CAlgHom x

def change (f : R →ₐ[K] T) (y : H.Point R[X]) : H.Point T[X] :=
  Point.extend (Polynomial.mapAlgHom f) y

theorem ev_fixed (t : T) (x : H.Point T) : Point.extend (ev K t) (fixed x) = x := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  exact Polynomial.eval_C

theorem ev_change (f : R →ₐ[K] T) (t : R) (y : H.Point R[X]) :
    Point.extend (ev K (f t)) (change f y) =
      Point.extend f (Point.extend (ev K t) y) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  exact Polynomial.eval_map_apply f.toRingHom t

theorem change_fixed (f : R →ₐ[K] T) (x : H.Point R) :
    change f (fixed x) = fixed (Point.extend f x) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  exact Polynomial.map_C _

theorem change_change (g : T →ₐ[K] A) (f : R →ₐ[K] T) (y : H.Point R[X]) :
    change g (change f y) = change (g.comp f) y := by
  rw [change,change,change,Point.extend_extend,Polynomial.mapAlgHom_comp]

theorem restrict_paths (hp : Paths (H.extendField L)) (x : H.Point L) :
    ∃ y : H.Point L[X], Point.extend (ev K (0:L)) y = 1 ∧ Point.extend (ev K (1:L)) y = x := by
  obtain ⟨y,h₀,h₁⟩ := hp ((H.restrictPoint L L).symm x)
  refine ⟨H.restrictPoint L _ y,?_,?_⟩
  · have he := congrArg (H.restrictPoint L L) h₀
    rwa [H.restrictPoint_natural,map_one] at he
  have he := congrArg (H.restrictPoint L L) h₁
  rwa [H.restrictPoint_natural,MulEquiv.apply_symm_apply] at he

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K B] [IsDomain (L ⊗[K] Coord p H)]

def family (p : ℕ) [Fact p.Prime] [CharP K p] [IsDomain (L ⊗[K] Coord p H)] (y : H.Point L[X]) :
    L ⊗[K] Coord p H →ₐ[L] (L ⊗[K] Coord p H)[X] :=
  Scalar.extend L (toPoint (((point_power (p := p) (G := H) (up L)).extend Polynomial.CAlgHom
    |>.conjugate (change includeLeft y)).on))

theorem family_point (y : H.Point L[X]) :
    point (Scalar.restrict L (family p y)) =
      change includeLeft y * fixed (point (up L)) * (change includeLeft y)⁻¹ := by
  unfold family
  refine (congrArg point (AlgHom.ext (Scalar.extend_one L _))).trans ?_
  exact point_toPoint _

def specialize (p : ℕ) [Fact p.Prime] [CharP K p] [IsDomain (L ⊗[K] Coord p H)]
    (y : H.Point L[X]) (t : L) : L ⊗[K] Coord p H →ₐ[L] L ⊗[K] Coord p H :=
  (ev L (algebraMap L _ t)).comp (family p y)

theorem specialize_point (y : H.Point L[X]) (t : L) :
    point (Scalar.restrict L (specialize p y t)) =
      Point.extend includeLeft (Point.extend (ev K t) y) *
        point (up L) * (Point.extend includeLeft (Point.extend (ev K t) y))⁻¹ := by
  let j : L →ₐ[K] L ⊗[K] Coord p H := includeLeft
  change Point.extend (ev K (j t)) (point (Scalar.restrict L (family p y))) = _
  rw [family_point,map_mul,map_mul,map_inv,ev_fixed,ev_change]

theorem zero {y : H.Point L[X]} (hy : Point.extend (ev K (0:L)) y = 1) (a : L ⊗[K] Coord p H) :
    (family p y a).eval 0 = a := by
  have he : specialize p y 0 = AlgHom.id L _ := by
    apply (Scalar.along (K := K) L).symm.injective
    apply point_injective
    change point (Scalar.restrict L (specialize p y 0)) = point (up L)
    rw [specialize_point,hy,map_one,inv_one,one_mul,mul_one]
  have e := DFunLike.congr_fun he a
  rwa [specialize,map_zero,AlgHom.comp_apply,ev_apply] at e

theorem one (y : H.Point L[X]) (a : L ⊗[K] Coord p H) :
    (family p y a).eval 1 = specialize p y 1 a := by
  rw [specialize,map_one,AlgHom.comp_apply,ev_apply]

end Path
end PhaseTwo.ManuscriptPicard.Unipotent
