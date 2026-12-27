import CharTwo.SymbolPointVelocity

/-!
# Rational lines realizing the full tangent space of a torus

Only the Laurent expansions and inverse coordinates of the embedded
torus are used. At a zero of a denominator the substituted point is
arbitrary. The denominator in the leading-coefficient test makes
this harmless.
-/
namespace CharTwo.Symbol.RationalPath
open Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type} [Field K]

open Classical in
def unitLine (c t : K) : Kˣ :=
  if h : 1+t*c = 0 then 1 else Units.mk0 (1+t*c) h

theorem unitLine_first (c : K) : First (fun t => (unitLine c t : K)) 1 c := by
  let q : K[X] := 1 + X*C c
  have hq (x : K) : q.eval x = 1+x*c := by rw [show q = _ from rfl,eval_add,eval_one,eval_mul,eval_X,eval_C]
  refine ⟨q*C c,q,by simp [hq],by rw [eval_mul,eval_C],fun t => ?_⟩
  change q.eval t * ((unitLine c t : K)-1) = _
  rw [eval_mul,eval_C,hq,pow_one,unitLine]
  split
  · rename_i he
    rw [he,zero_mul,zero_mul,mul_zero]
  · rw [Units.val_mk0]
    ring

theorem unitLine_inv (c : K) : First (fun t => ((unitLine c t)⁻¹ : Kˣ)) (1 : K) (-c) := by
  let q : K[X] := 1 + X*C c
  have hq (x : K) : q.eval x = 1+x*c := by rw [show q = _ from rfl,eval_add,eval_one,eval_mul,eval_X,eval_C]
  refine ⟨q*C (-c),q^2,by simp [hq],by simp [hq],fun t => ?_⟩
  rw [eval_mul,eval_C,eval_pow,hq,pow_one]
  by_cases he : 1+t*c = 0
  · rw [he,zero_pow (by decide),zero_mul,zero_mul,mul_zero]
  have hi : (1+t*c) * (↑((unitLine c t)⁻¹) : K) = 1 := by
    have hv : (unitLine c t : K) = 1+t*c := by rw [unitLine,dite_eq_right he,Units.val_mk0]
    rw [← hv,← Units.val_mul,mul_inv_cancel,Units.val_one]
  calc
    _ = (1+t*c) * ((1+t*c) * (↑((unitLine c t)⁻¹) : K) - (1+t*c)) := by ring
    _ = _ := by rw [hi]; ring

end
end CharTwo.Symbol.RationalPath

namespace CharTwo.AffineGroup
open Symbol.RationalPath CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {r : ℕ}

/-- The functions admitting the prescribed linear term. -/
def velocityAlgebra (f : K → G.Point K) (v : G.lie) : Subalgebra K A where
  carrier := {z | Symbol.RationalPath.First (fun x => (f x).eval z) (G.ε z) (v.val.lin z)}
  algebraMap_mem' := by
    intro c
    change Symbol.RationalPath.First _ _ _
    simp only [AlgHom.commutes,Algebra.algebraMap_self_apply]
    rw [show v.val.lin (algebraMap K A c) = 0 from
      LinearMap.congr_fun (G.jetCovector_scalar c) v]
    exact First.constant _
  add_mem' := by
    intro x y hx hy
    change Symbol.RationalPath.First _ _ _
    simp only [map_add]
    exact First.add hx hy
  mul_mem' := by
    intro x y hx hy
    change Symbol.RationalPath.First _ _ _
    simp only [map_mul,v.property x y]
    exact First.mul hx hy

namespace Torus
variable (T : G.Torus r) {v : G.lie}

def coordinate (i : Fin r) : A := (T.coordinates i).choose

theorem coordinate_eval (i : Fin r) (t : TorusPoints K r) :
    (T.τ t).eval (T.coordinate i) = (t i : K) :=
  (T.coordinates i).choose_spec t

def line (v : G.lie) (x : K) : TorusPoints K r :=
  fun i => unitLine (v.val.lin (T.coordinate i)) x

def lineAlgebra (v : G.lie) : Subalgebra K A :=
  velocityAlgebra (fun x => T.τ (T.line v x)) v

theorem origin {z : A} (h : (T.τ 1).eval z = 1) : G.ε z = 1 := by
  rwa [map_one,Point.one_eval,Algebra.algebraMap_self_apply] at h

theorem line_coordinate (v : G.lie) (i : Fin r) : T.coordinate i ∈ T.lineAlgebra v := by
  change Symbol.RationalPath.First (fun x => (T.τ _).eval (T.coordinate i)) _ _
  simp only [T.coordinate_eval,T.origin (T.coordinate_eval i 1)]
  exact unitLine_first _

theorem line_inverse (hv : v ∈ subgroupLie T.τ.range) (i : Fin r) :
    ∃ y ∈ T.lineAlgebra v, ∀ t, (T.τ t).eval y = ((t i)⁻¹ : Kˣ) := by
  obtain ⟨y,hy⟩ := T.inverse_coordinates i
  refine ⟨y,?_,hy⟩
  have hy' := T.origin (show (T.τ 1).eval y = 1 by rw [hy]; rfl)
  have hx' := T.origin (T.coordinate_eval i 1)
  have he : v.val.lin (T.coordinate i * y) = v.val.lin 1 := by
    apply T.tangent_restrict hv
    intro t
    rw [map_mul,T.coordinate_eval,hy,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one]
  rw [v.property,hx',hy',one_mul,one_mul,((mem_lie _).mp v.property).one] at he
  change Symbol.RationalPath.First (fun x => (T.τ _).eval y) _ _
  simp only [hy,hy',eq_neg_iff_add_eq_zero.mpr he]
  exact unitLine_inv _

end Torus
end
end CharTwo.AffineGroup
