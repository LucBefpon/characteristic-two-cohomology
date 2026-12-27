import PhaseTwo.ManuscriptEarlySpecialScale
import CharTwo.VertexSchemeWeight
import CharTwo.CentralImages

/-! # Scheme-theoretic scalar weights over every test ring -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
open PhaseTwo.Orbit
variable [Infinite K] {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : (group K n).AlgebraAction B} {Y : (group K n).AlgebraAction C} {x y : B}
    {s k : ℕ}

/-- Test character u ↦ uᵏ of the scalar μₙ₊₁ on all base algebras. -/
def ScalarWeight (X : (group K n).AlgebraAction B) (k : ℕ) (x : B) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (p : B →ₐ[K] R) (u : Rˣ),
    u^(n+1) = 1 → X.point p (scale K n u) x = (u : R)^k * p x

def centralFixed (X : (group K n).AlgebraAction B) : Subalgebra K B where
  carrier := {x | ScalarWeight X 0 x}
  algebraMap_mem' c _ _ _ p u _ := by rw [pow_zero,one_mul,AlgHom.commutes,AlgHom.commutes]
  zero_mem' _ _ _ p u _ := by rw [map_zero,map_zero,mul_zero]
  one_mem' _ _ _ p u _ := by rw [map_one,map_one,pow_zero,one_mul]
  add_mem' {x y} hx hy R _ _ p u hu := by rw [map_add,map_add,hx R p u hu,hy R p u hu,mul_add]
  mul_mem' {x y} hx hy R _ _ p u hu := by
    rw [map_mul,map_mul,hx R p u hu,hy R p u hu,pow_zero,one_mul,one_mul,one_mul]

theorem ScalarWeight.push {f : B →ₐ[K] C} (h : ScalarWeight X k x) (he : X.Equivariant Y f) :
    ScalarWeight Y k (f x) := by
  intro R _ _ p u hu
  change ((Y.point p _).comp f) _ = _
  rw [he,h R (p.comp f) u hu]
  rfl

theorem ScalarWeight.move (h : ScalarWeight X k x) (g : (group K n).Point K) :
    ScalarWeight X k (X.act g x) := by
  intro R _ _ p u hu
  have hp (q : B →ₐ[K] R) : q.comp (X.act g) = X.point q (base R g) := by
    rw [act,X.point_extend,extend_base]
    rfl
  change ((X.point p _).comp (X.act g)) x = _ * (p.comp (X.act g)) x
  rw [hp,hp,← X.point_mul,scale_central K u hu,X.point_mul,h R _ u hu]

theorem ScalarWeight.add (h : ScalarWeight X k x) (h' : ScalarWeight X k y) :
    ScalarWeight X k (x+y) := by
  intro R _ _ p u hu
  rw [map_add,map_add,h R p u hu,h' R p u hu,mul_add]

theorem ScalarWeight.mul (h : ScalarWeight X k x) (h' : ScalarWeight X s y) :
    ScalarWeight X (k+s) (x*y) := by
  intro R _ _ p u hu
  rw [map_mul,map_mul,h R p u hu,h' R p u hu,pow_add,mul_mul_mul_comm]

theorem ScalarWeight.zero : ScalarWeight X k 0 := by
  intro R _ _ p u hu
  rw [map_zero,map_zero,mul_zero]

end
end PhaseTwo.Manuscript.Special
