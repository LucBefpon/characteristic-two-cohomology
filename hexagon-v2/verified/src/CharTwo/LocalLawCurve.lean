import CharTwo.LocalLawAction
import CharTwo.LocalDegeneration

/-!
# Polynomial families of square-zero vectors

Substitution along a family gives an honest map on cohomology. An
affine line in a commuting square-zero plane links two points, while
families obtained from scaled symmetries propagate reducedness.
-/

namespace CharTwo.Local.Law
noncomputable section
open _root_.Polynomial
set_option autoImplicit false
variable {K W I : Type} [Field K] [AddCommGroup W] [Module K W]
    (P : Law K W I)

structure Curve (P : Law K W I) where
  w : K → W
  b : I → K[X]
  coord : ∀ t i, (b i).eval t = P.basis.repr (w t) i
  zero : ∀ t, P.sq (w t) = 0

namespace Curve
variable {P} (C : Curve P)

def poly : Q I K →ₐ[K] K[X] := MvPolynomial.aeval C.b

theorem evaluate (t : K) (p : Q I K) : (C.poly p).eval t = P.atVector (C.w t) p := by
  have he : (Polynomial.aeval t).comp C.poly = P.atVector (C.w t) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, poly, MvPolynomial.aeval_X, P.atVector_X, Polynomial.coe_aeval_eq_eval]
    exact C.coord t i
  rw [← Polynomial.coe_aeval_eq_eval]
  exact DFunLike.congr_fun he _

variable [Infinite K]

theorem kills (p : Q I K) : C.poly (P.D.d p) = 0 := by
  apply Polynomial.funext
  intro t
  rw [C.evaluate, eval_zero]
  exact (P.zeroOf (C.w t) (C.zero t)).annihilates p

def map : P.D.H →ₐ[K] K[X] := P.D.descend C.poly C.kills

theorem map_at (t : K) (a : P.D.H) :
    (C.map a).eval t = P.point (C.w t) (C.zero t) a := by
  obtain ⟨z,rfl⟩ := P.D.cls_surjective a
  rw [map, Differential.descend_cls, P.point_cls, C.evaluate]

theorem at_eq {t : K} {w : W} (hw : P.sq w = 0) (he : C.w t = w) (a : P.D.H) :
    (C.map a).eval t = P.point w hw a := by
  subst w
  exact C.map_at _ _

theorem linked {x y : W} (hx : P.sq x = 0) (hy : P.sq y = 0) (h₀ : C.w 0 = y) (h₁ : C.w 1 = x) :
    Linked (R := P.D.H) (K := K) (P.point x hx) (P.point y hy) :=
  Linked.via (R := P.D.H) (K := K) C.map.toRingHom
    (fun a h => (C.at_eq hx h₁ a).symm.trans (by change C.map a = 0 at h; rw [h,eval_zero]))
    (fun a h => (C.at_eq hy h₀ a).symm.trans (by change C.map a = 0 at h; rw [h,eval_zero]))

def degeneration [Fintype I] {x y : W} (hx : P.sq x = 0) (hy : P.sq y = 0)
    (h₀ : C.w 0 = y) (h₁ : C.w 1 = x)
    (move : ∀ t : K, t ≠ 0 → ∃ (e : W ≃ₗ[K] W) (c : K),
      c ≠ 0 ∧ P.Scaled P e.toLinearMap c ∧ C.w t = e x) :
    Degeneration (R := P.D.H) (K := K) (P.point x hx) (P.point y hy) where
  curve := C.map
  zero := C.at_eq hy h₀
  one := C.at_eq hx h₁
  moves t ht := by
    obtain ⟨e,c,hc,h,he⟩ := move t ht
    exact ⟨h.equiv hc,fun a => (C.at_eq (h.zero x hx) he a).trans (h.point hc x hx a).symm⟩

end Curve

def line (x y : W) (hz : ∀ a b : K, P.sq (a • x + b • y) = 0) : Curve P where
  w t := t • x + (1-t) • y
  b i := X * C (P.basis.repr x i) + (1-X) * C (P.basis.repr y i)
  coord t i := by
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_sub, eval_one, map_add,
      map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  zero t := hz _ _

theorem linked_plane [Infinite K] {x y : W} (hx : P.sq x = 0) (hy : P.sq y = 0)
    (hz : ∀ a b : K, P.sq (a • x + b • y) = 0) :
    Linked (R := P.D.H) (K := K) (P.point x hx) (P.point y hy) :=
  (P.line x y hz).linked hx hy (by simp [line]) (by simp [line])

end
end CharTwo.Local.Law

namespace CharTwo.Restricted
noncomputable section
open Local
variable {K W V ι : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    (P : Restricted K W V ι)

theorem squareMap_smul (a : K) (x : W) : P.squareMap (a • x) = a^2 • P.squareMap x := by
  apply P.inj
  rw [incl_squareMap, map_smul, map_smul, incl_squareMap, smul_mul_assoc, mul_smul_comm,
    smul_smul, pow_two]

theorem zero_plane {x y : W} (hx : P.squareMap x = 0) (hy : P.squareMap y = 0)
    (he : P.ad x y = 0) (a b : K) : P.squareMap (a • x + b • y) = 0 := by
  rw [squareMap_add, squareMap_smul, squareMap_smul, hx, hy, smul_zero, smul_zero, zero_add,
    zero_add, map_smul, ad_symm, map_smul, ad_symm P y x, he, smul_zero, smul_zero]

theorem linked_commuting [Fintype ι] [CharP K 2] [Infinite K]
    {x y : W} (hx : P.squareMap x = 0) (hy : P.squareMap y = 0) (he : P.ad x y = 0) :
    Linked (R := P.law.D.H) (K := K) (P.law.point x hx) (P.law.point y hy) :=
  P.law.linked_plane hx hy (P.zero_plane hx hy he)

end
end CharTwo.Restricted
