import PhaseTwo.UpperFieldIdeal
import PhaseTwo.UpperFieldLift

/-! # Polynomial paths determined by positive weights -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 660000

variable {K A R S : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
variable (η : Lattice r) {i j : Lattice r} {a b : A}

open Polynomial
variable (x : A →ₐ[K] S) (hx : positiveIdeal T η ≤ RingHom.ker x.toRingHom)

def curveTerm (i : Lattice r) : A →+ S[X] :=
  (monomial (-pair i η).toNat).toAddMonoidHom.comp x.toRingHom.toAddMonoidHom

omit [Infinite K] in
theorem curveTerm_apply (i : Lattice r) (a : A) :
    curveTerm η x i a = monomial (-pair i η).toNat (x a) := rfl

omit [Infinite K] in
theorem curveTerm_scalar (c : K) :
    curveTerm η x 0 (algebraMap K A c) = algebraMap K S[X] c := by
  rw [curveTerm_apply,zero_pair,neg_zero,Int.toNat_zero,monomial_zero_left,x.commutes]
  rfl

include hx in
theorem curveTerm_mul (i j : Lattice r) (a b : A) (ha : a ∈ eig T i) (hb : b ∈ eig T j) :
    curveTerm η x (i+j) (a*b) = curveTerm η x i a * curveTerm η x j b := by
  rw [curveTerm_apply,curveTerm_apply,curveTerm_apply,map_mul,monomial_mul_monomial,add_pair]
  rcases le_or_gt (pair i η) 0 with hi|hi
  · rcases le_or_gt (pair j η) 0 with hj|hj
    · rw [show (-(pair i η + pair j η)).toNat =
        (-pair i η).toNat + (-pair j η).toNat by omega]
    rw [negative_vanish T η x hx hb hj,mul_zero,monomial_zero_right,monomial_zero_right]
  rw [negative_vanish T η x hx ha hi,zero_mul,monomial_zero_right,monomial_zero_right]

def curve : G.Point S[X] :=
  ⟨combineAlg T (curveTerm η x) (curveTerm_scalar η x) (curveTerm_mul T η x hx)⟩

theorem curve_apply (ha : a ∈ eig T i) :
    (curve T η x hx).eval a = monomial (-pair i η).toNat (x a) :=
  combine_alg T (curveTerm η x) (curveTerm_scalar η x) (curveTerm_mul T η x hx) ha

theorem curve_zero : Point.extend (zeroValue K S) (curve T η x hx) = 1 := by
  apply Point.ext
  apply agree T
  intro i a ha
  change zeroValue K S ((curve T η x hx).eval a) = (1 : G.Point S).eval a
  rw [curve_apply T η x hx ha,at_zero,coeff_monomial_apply,Point.one_eval]
  split
  · exact (ideal_test T η x).mp hx _ _ ha (by omega)
  have hi : i ≠ 0 := by
    intro h
    subst i
    simp_all only [zero_pair,neg_zero,Int.toNat_zero,not_true_eq_false]
  rw [counit_zero T ha hi,map_zero]

end PhaseTwo.UpperField
