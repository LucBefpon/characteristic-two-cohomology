import PhaseTwo.ManuscriptOrbitTranslationProjection
import PhaseTwo.ManuscriptOrbitTranslationShift

/-!
# The averaging identity on coefficients of translations

Left multiplication by the universal central translation is evaluated
against the chosen functional. Invariance under an extra translation
and the dual identity are first checked on ambient group coordinates.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}

def against (μ : B →ₗ[K] K) (b : B) := μ.comp (LinearMap.mul K B b)

theorem slice_against (μ : B →ₗ[K] K) (b : B) (u : B ⊗[K] R) :
    slice (against μ b) u = slice μ ((b ⊗ₜ[K] 1) * u) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,mul_add,map_add]
  | tmul x y => rw [tmul_mul_tmul,one_mul,slice_tmul,slice_tmul]; rfl

theorem Average.shifted (m : Average D z) (u : D.Point R) (g : Y.Point R) (a : A) :
    slice m.μ ((Point.extend (leftPoint D R * rightPoint B u).eval z * rightPoint B g).eval a) =
    slice m.μ ((Point.extend (leftPoint D R).eval z * rightPoint B g).eval a) := by
  rw [Point.mul_eval,Point.mul_eval]
  generalize Y.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    rw [productMap_apply_tmul,productMap_apply_tmul]
    change slice m.μ (((leftPoint D R * rightPoint B u).eval (z.eval x)) *
      (1 ⊗ₜ[K] g.eval y)) =
      slice m.μ ((z.eval x ⊗ₜ[K] (1 : R)) * (1 ⊗ₜ[K] g.eval y))
    have e : slice m.μ ((leftPoint D R * rightPoint B u).eval (z.eval x)) =
      algebraMap K R (m.μ (z.eval x)) := m.shift R u x
    rw [sliced_mul,sliced_mul,e,slice_tmul,Algebra.smul_def,mul_one]

theorem Average.norm_identity (m : Average D z) (hz : MultiplicativePoint D z)
    (g : Y.Point R) (a : A) :
    slice (against m.μ (z.eval m.norm))
      ((Point.extend (leftPoint D R).eval z * rightPoint B g).eval a) = g.eval a := by
  conv_rhs => rw [← one_mul g]
  rw [Point.mul_eval,Point.mul_eval]
  generalize Y.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul x y =>
    rw [productMap_apply_tmul,productMap_apply_tmul,Point.one_eval]
    change slice (against m.μ (z.eval m.norm))
        ((z.eval x ⊗ₜ[K] (1 : R)) * (1 ⊗ₜ[K] g.eval y)) = _
    have he : D.ε (z.eval x) = Y.ε x := by
      change (Point.extend D.ε z).eval x = _
      rw [hz.at_one,Point.one_eval,Algebra.algebraMap_self_apply]
    rw [sliced_mul,slice_tmul,Algebra.smul_def,mul_one,
      show against m.μ (z.eval m.norm) (z.eval x) = D.ε (z.eval x) from m.norm_eval x,he]

theorem Average.orbit_square [CharP K 2] (m : Average D z) (hz : MultiplicativePoint D z)
    (u : D.Point R) (g : Y.Point R) (a : A) :
    ((Point.extend u.eval z * g).eval a)^2 = (g.eval a)^2 := by
  conv_rhs => rw [← one_mul g]
  rw [Point.mul_eval,Point.mul_eval]
  generalize Y.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,add_sq K,hx,hy,map_add,add_sq K]
  | tmul x y =>
    rw [productMap_apply_tmul,productMap_apply_tmul,mul_pow,mul_pow,Point.one_eval]
    have he : D.ε (z.eval x) = Y.ε x := by
      change (Point.extend D.ε z).eval x = _
      rw [hz.at_one,Point.one_eval,Algebra.algebraMap_self_apply]
    change (u.eval (z.eval x))^2 * _ = _
    rw [← map_pow u.eval,m.square,u.eval.commutes,he,map_pow]

end PhaseTwo.ManuscriptOrbit.Translation
