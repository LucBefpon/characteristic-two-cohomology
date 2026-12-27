import CharTwo.ArcDegrees

/-!
# Polynomial paths in the actual group

Scalar identities determine paths over an infinite ground field. This
lets us multiply the supplied root subgroup parameters before passing
to the tangent and to the inversion-fixed family.
-/
namespace CharTwo.AffineGroup
open Polynomial CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

namespace Point

def specializeAt (t : K) : G.Point K[X] →* G.Point K := extend (Arc.atScalar K t)

theorem specializeAt_eval (x : G.Point K[X]) (t : K) (a : A) :
    (specializeAt t x).eval a = (x.eval a).eval t := by
  change Arc.atScalar K t (x.eval a) = _
  rw [Arc.atScalar_eval,Algebra.algebraMap_self_apply]

theorem polynomial_ext [Infinite K] {x y : G.Point K[X]}
    (h : ∀ t : K, specializeAt t x = specializeAt t y) : x = y := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply Polynomial.funext
  intro t
  rw [← specializeAt_eval, ← specializeAt_eval,h]

def toArc [Infinite K] (x : G.Point K[X]) (zero : specializeAt 0 x = 1)
    (hi : ∀ t, (specializeAt t x)⁻¹ = specializeAt t x) : G.Arc K where
  family := x.eval
  invariant a := by
    have he : x⁻¹ = x := polynomial_ext fun t => by rw [map_inv,hi]
    exact (Point.inv_eval x a).symm.trans (congrArg (fun u => u.eval a) he)
  center a ha := by
    rw [coeff_zero_eq_eval_zero,← specializeAt_eval,zero,Point.one_eval,
      Algebra.algebraMap_self_apply]
    exact ha

theorem toArc_at [Infinite K] (x : G.Point K[X]) (zero hi) (t : K) :
    (x.toArc zero hi).specialize t = specializeAt t x := rfl

end Point

namespace Flag.Parameter
variable [Infinite K] {a : F.P} (p : F.Parameter a)

def path : G.Point K[X] where
  eval :=
    { toFun := fun b => (p.regular b).choose
      map_one' := Polynomial.funext fun t => by rw [(p.regular 1).choose_spec,map_one,eval_one]
      map_mul' := fun b c => Polynomial.funext fun t => by
        rw [(p.regular _).choose_spec,map_mul,eval_mul,(p.regular b).choose_spec,(p.regular c).choose_spec]
      map_zero' := Polynomial.funext fun t => by rw [(p.regular 0).choose_spec,map_zero,eval_zero]
      map_add' := fun b c => Polynomial.funext fun t => by
        rw [(p.regular _).choose_spec,map_add,eval_add,(p.regular b).choose_spec,(p.regular c).choose_spec]
      commutes' := fun k => Polynomial.funext fun t => by
        rw [(p.regular _).choose_spec,AlgHom.commutes,Algebra.algebraMap_self_apply,
          Polynomial.algebraMap_eq,eval_C] }

theorem path_at (t : K) : Point.specializeAt t p.path = p.u t := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  rw [Point.specializeAt_eval]
  exact (p.regular b).choose_spec t

end Flag.Parameter

namespace Arc

theorem coeff_one_comp_mul (p : K[X]) (k : K) :
    (p.comp (C k * X)).coeff 1 = k * p.coeff 1 := by
  have hd (q : K[X]) : q.coeff 1 = (Polynomial.derivative q).eval 0 := by
    simp only [← coeff_zero_eq_eval_zero, coeff_derivative, Nat.cast_zero,
      zero_add, mul_one]
  rw [hd,hd p,Polynomial.derivative_comp,derivative_mul,derivative_C,zero_mul,zero_add,
    Polynomial.derivative_X,mul_one,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,mul_zero]

variable {c : G.Arc K}

/-- The group-level version of the cascade scaling identity. -/
def Dilates (c : G.Arc K) (d : F.Data) : Prop :=
  ∀ (z : Kˣ) (x : K), (F.T.τ (cocharacter d.η z))⁻¹ * c.specialize x *
    F.T.τ (cocharacter d.η z) = c.specialize ((z : K)^2 * x)

theorem Dilates.scales [Infinite K] (h : c.Dilates d) : c.Scales d := by
  intro z
  apply Subtype.ext
  apply Dual.ext
  intro a
  let g := F.T.τ (cocharacter d.η z)
  have he : c.family ((conjugate g).pull a) = (c.family a).comp (C ((z : K)^2) * X) := by
    apply Polynomial.funext
    intro x
    rw [eval_comp,eval_mul,eval_C,eval_X,← c.specialize_eval,← c.specialize_eval]
    change ((conjugate g).point (c.specialize x)).eval a = _
    rw [conjugate_point]
    exact congrArg (fun u : G.Point K => u.eval a) (h z x)
  change ((conjugate g).tangent c.tangent).val.lin a = (z : K)^2 * c.tangent.val.lin a
  rw [Hom.tangent_apply,tangent_apply,tangent_apply,he,coeff_one_comp_mul]

theorem Dilates.sweeps [IsAlgClosed K] (h : c.Dilates d) : c.Sweeps F := by
  intro t
  obtain ⟨y,hy⟩ := square_roots K t
  have hn : y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at hy
    exact t.ne_zero hy.symm
  let z := Units.mk0 y hn
  refine ⟨(F.T.τ (cocharacter d.η z))⁻¹,F.T.τ.range.inv_mem ⟨_,rfl⟩,?_⟩
  rw [inv_inv,h z,show (z : K)^2 = (t : K) from hy,mul_one]

end Arc
end
end CharTwo.AffineGroup
