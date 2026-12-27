import CharTwo.GeoCyclic
import CharTwo.SmoothLift

/-!
# The congruence filtration on test-algebra points

Products in the kernel modulo I add to first order modulo I².
Consequently every successive quotient for repeated squaring is
abelian of exponent two, including for a nonreduced test algebra.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}

open Algebra.TensorProduct

def reduce (I : Ideal R) : G.Point R →* G.Point (R ⧸ I) :=
  Point.extend (Ideal.Quotient.mkₐ K I)

variable {I J : Ideal R} {x y z : G.Point R}

theorem reduce_eq : reduce I x = reduce I y ↔ ∀ a, x.eval a - y.eval a ∈ I := by
  constructor
  · intro h a
    exact Ideal.Quotient.eq.mp (congrArg (fun p => Point.eval p a) h)
  exact fun h => Point.ext (AlgHom.ext fun a => Ideal.Quotient.eq.mpr (h a))

theorem reduce_mono (h : I ≤ J) (he : reduce I x = reduce I y) : reduce J x = reduce J y :=
  reduce_eq.mpr fun a => h (reduce_eq.mp he a)

theorem reduce_bot (he : reduce ⊥ x = reduce ⊥ y) : x = y :=
  Point.ext (AlgHom.ext fun a => sub_eq_zero.mp (reduce_eq.mp he a))

theorem reduce_one (h : reduce I x = 1) (a : A) :
    x.eval a - (1 : G.Point R).eval a ∈ I :=
  reduce_eq.mp (h.trans (map_one _).symm) a

theorem add_first (hx : reduce I x = 1) (hy : reduce I y = 1) (a : A) :
    (x*y).eval a - ((x.eval a + y.eval a) - (1 : G.Point R).eval a) ∈ I^2 := by
  let e : G.Point R := 1
  suffices (x*y).eval a - (((x*e).eval a + (e*y).eval a) - (e*e).eval a) ∈ I^2 by
    simpa only [e,mul_one,one_mul] using this
  simp only [mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add x y ih ik =>
    simp only [map_add]
    convert (I^2).add_mem ih ik using 1
    ring
  | tmul a b =>
    simp only [productMap_apply_tmul]
    rw [sq]
    convert Ideal.mul_mem_mul (reduce_one hx a) (reduce_one hy b) using 1
    unfold e
    ring

theorem commute_mod (hx : reduce I x = 1) (hy : reduce I y = 1) :
    Commute (reduce (I^2) x) (reduce (I^2) y) := by
  change _ * _ = _ * _
  rw [← map_mul,← map_mul,reduce_eq]
  intro a
  have h := add_first hy hx a
  rw [add_comm (y.eval a)] at h
  simpa only [sub_sub_sub_cancel_right] using (I^2).sub_mem (add_first hx hy a) h

variable [CharP K 2] [Nontrivial R]

theorem square_mod (hx : reduce I x = 1) : reduce (I^2) x ^ 2 = 1 := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  rw [sq (reduce (I^2) x),← map_mul]
  apply Eq.trans _ (map_one (reduce (G := G) (I^2)))
  apply reduce_eq.mpr
  intro a
  have h := add_first hx hx a
  rw [CharTwo.add_self_eq_zero,zero_sub,CharTwo.neg_eq] at h
  exact h

theorem first_conj {n : ℕ} (hn : Odd n) (hx : x^n = 1) (hy : y^n = 1)
    (he : reduce I x = reduce I y) :
    reduce (I^2) (average x y n * x * (average x y n)⁻¹) = reduce (I^2) y := by
  have h (k) : reduce I (delta x y k) = 1 := by rw [map_delta,he,delta_self]
  rw [map_mul,map_mul,map_inv,map_average]
  apply average_conj hn (by rw [← map_pow,hx,map_one]) (by rw [← map_pow,hy,map_one])
  · intro k
    rw [← map_delta,← map_delta]
    exact commute_mod (h _) (h _)
  rw [← map_delta]
  exact square_mod (h _)

end
end CharTwo.Geometric
