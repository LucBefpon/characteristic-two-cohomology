import PhaseTwo.UpperFieldCurve

/-! # Extracting a multiplicative lift from a polynomial lift -/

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
variable (π : R →ₐ[K] S) (sq : ∀ x y : R, π x = 0 → π y = 0 → x * y = 0)
    (x : A →ₐ[K] S) (hx : positiveIdeal T η ≤ RingHom.ker x.toRingHom)
    (y : G.Point R[X]) (he : Point.extend (mapAlgHom π) y = curve T η x hx)

include he in
theorem path_coefficient (ha : a ∈ eig T i) (n : ℕ) :
    π ((y.eval a).coeff n) = if (-pair i η).toNat = n then x a else 0 := by
  have hk := congrArg (fun p : G.Point S[X] => p.eval a) he
  change (y.eval a).map π.toRingHom = (curve T η x hx).eval a at hk
  rw [curve_apply T η x hx ha] at hk
  change π.toRingHom ((y.eval a).coeff n) = _
  rw [← coeff_map,hk,coeff_monomial_apply]

include he in
theorem path_other (ha : a ∈ eig T i) (n : ℕ) (hn : (n:ℤ) ≠ -pair i η) :
    π ((y.eval a).coeff n) = 0 := by
  rw [path_coefficient T η π x hx y he ha]
  split
  · exact negative_vanish T η x hx ha (by omega)
  rfl

def liftedTerm (i : Lattice r) : A →+ R :=
  (part (-pair i η)).comp y.eval.toRingHom.toAddMonoidHom

omit [Infinite K] in
theorem liftedTerm_scalar (c : K) :
    liftedTerm η y 0 (algebraMap K A c) = algebraMap K R c := by
  change part (-pair 0 η) (y.eval (algebraMap K A c)) = _
  rw [y.eval.commutes,zero_pair,neg_zero,part_nonneg le_rfl]
  change (C (algebraMap K R c)).coeff 0 = _
  rw [coeff_C_zero]

include sq he in
theorem liftedTerm_mul (i j : Lattice r) (a b : A) (ha : a ∈ eig T i) (hb : b ∈ eig T j) :
    liftedTerm η y (i+j) (a*b) = liftedTerm η y i a * liftedTerm η y j b := by
  change part (-pair (i+j) η) (y.eval (a*b)) = _
  rw [map_mul,add_pair,neg_add]
  exact part_mul π sq (path_other T η π x hx y he ha) (path_other T η π x hx y he hb)

def projectLift : A →ₐ[K] R :=
  combineAlg T (liftedTerm η y) (liftedTerm_scalar η y)
    (liftedTerm_mul T η π sq x hx y he)

theorem projectLift_apply (ha : a ∈ eig T i) :
    projectLift T η π sq x hx y he a = part (-pair i η) (y.eval a) :=
  combine_alg T (liftedTerm η y) (liftedTerm_scalar η y)
    (liftedTerm_mul T η π sq x hx y he) ha

theorem projectLift_eq : π.comp (projectLift T η π sq x hx y he) = x := by
  apply agree T
  intro i a ha
  rw [AlgHom.comp_apply,projectLift_apply T η π sq x hx y he ha]
  rcases le_or_gt 0 (-pair i η) with h|h
  · rw [part_nonneg h,path_coefficient T η π x hx y he ha,ite_eq_left rfl]
  rw [part_neg h,map_zero,negative_vanish T η x hx ha (by omega)]

theorem projectLift_ideal (hz : Point.extend (zeroValue K R) y = 1) :
    positiveIdeal T η ≤ RingHom.ker (projectLift T η π sq x hx y he).toRingHom := by
  apply (ideal_test T η _).mpr
  intro i a ha hi
  rw [projectLift_apply T η π sq x hx y he ha]
  rcases hi.eq_or_lt with h|h
  · rw [← h,neg_zero,part_nonneg le_rfl]
    exact congrArg (fun z : G.Point R => z.eval a) hz
  have hn : i ≠ 0 := fun e => by rw [e,zero_pair] at h; exact lt_irrefl _ h
  rw [part_neg (by omega),counit_zero T ha hn,map_zero]

end PhaseTwo.UpperField
