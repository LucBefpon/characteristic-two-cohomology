import PhaseTwo.ManuscriptPicardFlagProbe

/-!
# Comparing two lifts in the Springer incidence scheme

For points that agree modulo a nil ideal, use the fibre product
of two copies of the test ring over the common quotient. A
first-order functional gives a map to the geometric dual numbers.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Incidence

open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets

variable {K T S L A B : Type} [Field K] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} {j : H.Hom G} {J : Ideal T}

def pairs (K : Type) [Field K] [Algebra K T] (J : Ideal T) : Subalgebra K (T × T) :=
  ((Ideal.Quotient.mkₐ K J).comp (AlgHom.fst K T T)).equalizer
    ((Ideal.Quotient.mkₐ K J).comp (AlgHom.snd K T T))

def left (K : Type) [Field K] [Algebra K T] (J : Ideal T) : pairs K J →ₐ[K] T :=
  (AlgHom.fst K T T).comp (pairs K J).val

def right (K : Type) [Field K] [Algebra K T] (J : Ideal T) : pairs K J →ₐ[K] T :=
  (AlgHom.snd K T T).comp (pairs K J).val

def diagonal (K : Type) [Field K] [Algebra K T] (J : Ideal T) : T →ₐ[K] pairs K J :=
  ((AlgHom.id K T).prod (AlgHom.id K T)).codRestrict _ (fun _ => rfl)

theorem difference (x : pairs K J) : left K J x - right K J x ∈ J :=
  Ideal.Quotient.eq.mp x.property

def pair {x y : G.Point T} (h : ∀ a, x.eval a - y.eval a ∈ J) : G.Point (pairs K J) :=
  ⟨(x.eval.prod y.eval).codRestrict _ (fun a => Ideal.Quotient.eq.mpr (h a))⟩

theorem in_range (hj : j.ClosedImmersion) (x : G.Point (pairs K J))
    (hl : Point.extend (left K J) x ∈ (j.point (R := T)).range)
    (hr : Point.extend (right K J) x ∈ (j.point (R := T)).range) :
    x ∈ (j.point (R := pairs K J)).range := by
  apply (hj.points _).mpr
  intro a ha
  exact Subtype.ext (Prod.ext ((hj.points _).mp hl ha) ((hj.points _).mp hr ha))

def constant (K L : Type) [Field K] [Field L] [Algebra K L] : L →ₐ[K] Trunc L 2 :=
  (cut K 2).comp CAlgHom

namespace Probe

open DualTest

variable (v : Probe K J L)

def coefficients (x : pairs K J) : Trunc L 2 :=
  cut K 2 (C (v.q (right K J x)) + X * C (v.slope (left K J x - right K J x)))

theorem value (x : pairs K J) : DualTest.origin K L (v.coefficients x) = v.q (right K J x) := by
  rw [coefficients,DualTest.origin_cut]
  simp

theorem linear_part (x : pairs K J) : DualTest.slope K L (v.coefficients x) =
    v.slope (left K J x - right K J x) := by
  rw [coefficients,slope_cut]
  simp

theorem dg (x y : pairs K J) :
    v.coefficients (x*y) = v.coefficients x * v.coefficients y := by
  apply dualTest_ext (K := K)
  · rw [map_mul,value,value,value,map_mul,map_mul]
  have he : v.q (left K J x) = v.q (right K J x) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact v.nil _ (difference x))
  rw [DualTest.slope_mul,linear_part,linear_part,linear_part,value,value,map_mul,map_mul]
  have h : left K J x * left K J y - right K J x * right K J y =
      left K J x * (left K J y - right K J y) + right K J y * (left K J x - right K J x) := by ring
  rw [h,map_add,v.linear _ _ (difference y),v.linear _ _ (difference x),he]

def test : pairs K J →ₐ[K] Trunc L 2 where
  toFun := v.coefficients
  map_mul' := v.dg
  map_zero' := by simp [coefficients]
  map_one' := by simp [coefficients]
  map_add' x y := by
    apply dualTest_ext (K := K)
    · rw [map_add,value,value,value,map_add,map_add]
    rw [map_add,linear_part,linear_part,linear_part,map_add,map_add,add_sub_add_comm,map_add]
  commutes' c := by
    rw [coefficients,(right K J).commutes,(left K J).commutes,sub_self,map_zero,map_zero,mul_zero,add_zero,
      AlgHom.commutes]
    exact (cut K 2).commutes c

theorem diagonal_test (x : T) : v.test (diagonal K J x) = constant K L (v.q x) := by
  change cut K 2 (C (v.q x) + X * C (v.slope (x-x))) = cut K 2 (C (v.q x))
  rw [sub_self,map_zero,map_zero,mul_zero,add_zero]

end Probe
end Incidence

end PhaseTwo.ManuscriptPicard.Unipotent
