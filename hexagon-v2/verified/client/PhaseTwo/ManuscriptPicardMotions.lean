import PhaseTwo.ManuscriptPicardConjugation

/-!
# Conjugation acts on the pair of unipotent varieties

The paths commute with the covering map, and their endpoints commute
with the translation action on all test algebras.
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

open Rep

theorem left (L : Type) [Field L] [Algebra K L] (f : R →ₐ[K] T) :
    (baseMap L f).comp (includeLeft : L →ₐ[K] L ⊗[K] R) = includeLeft := by
  apply AlgHom.ext
  intro c
  change baseMap L f (c ⊗ₜ[K] (1:R)) = c ⊗ₜ[K] (1:T)
  rw [baseMap_tmul,map_one]

theorem right (L : Type) [Field L] [Algebra K L] (f : R →ₐ[K] T) :
    (baseMap L f).comp (up L) = (up L).comp f := AlgHom.ext (baseMap_up L f)

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K B] [IsDomain (L ⊗[K] Coord p H)]

theorem over [Algebra.FiniteType K A] [IsDomain (L ⊗[K] Coord p G)]
    (π : H.Hom G) (y : H.Point L[X]) (r : L ⊗[K] Coord p G) :
    (family p (π.point y) r).map (baseMap L (pull p π)).toRingHom =
      family p y (baseMap L (pull p π) r) := by
  let f := pull p π
  have he : (Polynomial.mapAlgHom (baseMap L f)).comp (Scalar.restrict L (family p (π.point y))) =
      (Scalar.restrict L (family p y)).comp f := by
    apply point_injective
    rw [point_comp,point_pull,family_point,family_point,map_mul,map_mul,map_inv,
      map_mul,map_mul,map_inv]
    change change (baseMap L f) (change includeLeft (π.point y)) *
      change (baseMap L f) (fixed (point (up L))) *
      (change (baseMap L f) (change includeLeft (π.point y)))⁻¹ = _
    rw [change_change,left,change_fixed,← point_comp,right]
    rfl
  have hb : (extensionMap L f).toRingHom = (baseMap L f).toRingHom :=
    RingHom.ext (extension_eq f)
  have hm : (Polynomial.mapAlgHom (extensionMap L f)).comp (family p (π.point y)) =
      (family p y).comp (extensionMap L f) := by
    apply Scalar.ext L
    intro a
    rw [AlgHom.comp_apply,AlgHom.comp_apply,extensionMap_right]
    change (family p (π.point y) ((1:L) ⊗ₜ[K] a)).map (extensionMap L f).toRingHom = _
    rw [hb]
    exact DFunLike.congr_fun he a
  rw [← extension_eq,← hb]
  exact DFunLike.congr_fun hm r

theorem specialize_test (y : H.Point L[X]) (t : L) (g : L ⊗[K] Coord p H →ₐ[K] T) :
    point ((g.comp ((specialize p y t).restrictScalars K)).comp (up L)) =
      Point.extend (g.comp includeLeft) (Point.extend (ev K t) y) *
      point (g.comp (up L)) * (Point.extend (g.comp includeLeft) (Point.extend (ev K t) y))⁻¹ := by
  change Point.extend g (point (Scalar.restrict L (specialize p y t))) = _
  rw [specialize_point,map_mul,map_mul,map_inv]
  rfl

omit [Fact p.Prime] [CharP K p] [Algebra.FiniteType K B] [IsDomain (L ⊗[K] Coord p H)] in
theorem expand_left {M : Action N A} (z : N.Point T) (g : L ⊗[K] A →ₐ[K] T) :
    (M.expand z g).comp (includeLeft : L →ₐ[K] L ⊗[K] A) = g.comp includeLeft := by
  apply AlgHom.ext
  intro c
  rw [AlgHom.comp_apply,includeLeft_apply,M.expand_tmul,map_one,mul_one]
  rfl

omit [Fact p.Prime] [CharP K p] [Algebra.FiniteType K B] [IsDomain (L ⊗[K] Coord p H)] in
theorem expand_point (s : Preserves p j) (z : N.Point T) (g : L ⊗[K] Coord p H →ₐ[K] T) :
    point ((s.action.expand z g).comp (up L)) = j.point z * point (g.comp (up L)) := by
  rw [← s.point_act]
  exact congrArg point (AlgHom.ext (s.action.expand_up z g))

theorem commutes (s : Preserves p j) (hc : Central j)
    (y : H.Point L[X]) (t : L) (z : N.Point T) (g : L ⊗[K] Coord p H →ₐ[K] T) :
    s.action.expand z (g.comp ((specialize p y t).restrictScalars K)) =
      (s.action.expand z g).comp ((specialize p y t).restrictScalars K) := by
  let q := (specialize p y t).restrictScalars K
  have hr : (s.action.expand z (g.comp q)).comp (up L) =
      ((s.action.expand z g).comp q).comp (up L) := by
    apply point_injective
    dsimp only [q]
    rw [expand_point,specialize_test,specialize_test,expand_left,expand_point]
    rw [← mul_assoc,← mul_assoc,← Subgroup.mem_center_iff.mp (hc T z) _,mul_assoc _ _ (point _)]
  have hl : (s.action.expand z (g.comp q)).comp (includeLeft : L →ₐ[K] L ⊗[K] Coord p H) =
      ((s.action.expand z g).comp q).comp includeLeft := by
    have hq : q.comp (includeLeft : L →ₐ[K] L ⊗[K] Coord p H) = includeLeft :=
      AlgHom.ext (specialize p y t).commutes
    rw [expand_left,AlgHom.comp_assoc,AlgHom.comp_assoc,hq,expand_left]
  apply Algebra.TensorProduct.ext'
  intro c a
  rw [show c ⊗ₜ[K] a = (c ⊗ₜ[K] (1 : Coord p H)) * ((1:L) ⊗ₜ[K] a) from by
    rw [tmul_mul_tmul,mul_one,one_mul],map_mul,map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl c) (DFunLike.congr_fun hr a)

def motion [Algebra.FiniteType K A] [IsDomain (L ⊗[K] Coord p G)]
    (π : H.Hom G) (s : Preserves p j) (hc : Central j)
    (y : H.Point L[X]) (hy : Point.extend (ev K (0:L)) y = 1) :
    s.action.Motion (pull p π) L where
  P := (family p (π.point y)).toRingHom
  Q := (family p y).toRingHom
  zero := zero hy
  over := over π y
  q := (specialize p y 1).restrictScalars K
  one := one y
  commutes := fun _ _ _ z g => commutes s hc y 1 z g

end Path
end PhaseTwo.ManuscriptPicard.Unipotent
