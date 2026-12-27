import PhaseTwo.RegularLiftFamilies
import PhaseTwo.RepDInfinitesimal

/-!
# The square-zero part of the point functor

We use the differences of the evaluation maps with the identity
section, with no choice of coordinates in the Lie algebra.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {L B C R S Ω Λ : Type} [Field L]
    [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    {Y : AffineGroup L B} {G : AffineGroup L C} {p : R →ₐ[L] S}
    {x y : Y.Point R} {u v : Ω → Y.Point R}

def deviation (x : Y.Point R) (b : B) : R := x.eval b - (1 : Y.Point R).eval b

def differences (u : Ω → Y.Point R) (b : B) (s : Ω) : R := deviation (u s) b

theorem deviation_ext (h : ∀ b, deviation x b = deviation y b) : x = y :=
  Point.ext (AlgHom.ext fun b => sub_left_inj.mp (h b))

theorem deviation_one (Y : AffineGroup L B) (R : Type) [CommRing R] [Algebra L R] (b : B) :
    deviation (1 : Y.Point R) b = 0 := sub_self _

theorem deviation_mem (hx : Point.extend p x = 1) (b : B) :
    deviation x b ∈ RingHom.ker p := by
  rw [RingHom.mem_ker,deviation,map_sub,sub_eq_zero]
  exact congrArg (fun z : Y.Point S => z.eval b) (hx.trans (map_one (Point.extend p)).symm)

theorem square_zero (hq : RingHom.ker p ^ 2 = ⊥) {a b : R}
    (ha : a ∈ RingHom.ker p) (hb : b ∈ RingHom.ker p) : a*b = 0 := by
  rw [sq] at hq
  exact Ideal.mem_bot.mp (hq.le (Ideal.mul_mem_mul ha hb))

theorem deviation_product (hq : RingHom.ker p ^ 2 = ⊥) (hx : Point.extend p x = 1)
    (a b : B) :
    deviation x (a*b) = Y.ε a • deviation x b + Y.ε b • deviation x a :=
  Rep.displacement_mul hq hx a b

theorem deviation_mul (hq : RingHom.ker p ^ 2 = ⊥) (hx : Point.extend p x = 1)
    (hy : Point.extend p y = 1) (b : B) :
    deviation (x*y) b = deviation x b + deviation y b := by
  have h (t : B ⊗[L] B) :
      productMap x.eval y.eval t - productMap (1 : Y.Point R).eval (1 : Y.Point R).eval t =
      (productMap x.eval (1 : Y.Point R).eval t -
        productMap (1 : Y.Point R).eval (1 : Y.Point R).eval t) +
      (productMap (1 : Y.Point R).eval y.eval t -
        productMap (1 : Y.Point R).eval (1 : Y.Point R).eval t) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add]
      linear_combination ha + hb
    | tmul a b =>
      simp only [productMap_apply_tmul]
      exact sub_eq_iff_eq_add'.mpr (by
        have hz := square_zero hq (deviation_mem hx a) (deviation_mem hy b)
        unfold deviation at hz
        linear_combination hz)
  have he := h (Y.Δ b)
  rw [← Point.mul_eval,← Point.mul_eval,← Point.mul_eval,← Point.mul_eval,
    mul_one,mul_one,one_mul] at he
  exact he

theorem differences_add (u : Ω → Y.Point R) (a b : B) :
    differences u (a+b) = differences u a + differences u b := by
  funext s
  simp only [differences,deviation,map_add,Pi.add_apply]
  ring

theorem differences_algebra (u : Ω → Y.Point R) (l : L) :
    differences u (algebraMap L B l) = 0 := by
  funext s
  simp only [differences,deviation,AlgHom.commutes,sub_self,Pi.zero_apply]

theorem differences_mul (hq : RingHom.ker p ^ 2 = ⊥) (hu : ∀ s, Point.extend p (u s) = 1)
    (a b : B) :
    differences u (a*b) = Y.ε a • differences u b + Y.ε b • differences u a :=
  funext fun s => deviation_product hq (hu s) _ _

end
end PhaseTwo.RegularLift
