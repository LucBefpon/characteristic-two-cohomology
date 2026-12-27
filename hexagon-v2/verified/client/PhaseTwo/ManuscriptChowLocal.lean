import PhaseTwo.ManuscriptChowPrime

/-!
# The union of the components through a marked point
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A]

def localPart (p : R →ₐ[F] F) (I : Ideal R) : Ideal R where
  carrier := {x | ∃ y, p y ≠ 0 ∧ y*x ∈ I}
  zero_mem' := ⟨1,by simp,by simp⟩
  add_mem' := by
    rintro a b ⟨u,hu,ha⟩ ⟨v,hv,hb⟩
    refine ⟨u*v,by rw [map_mul]; exact mul_ne_zero hu hv,?_⟩
    rw [mul_add,mul_right_comm u v a,mul_assoc u v b]
    exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ hb)
  smul_mem' := by
    rintro c a ⟨u,hu,ha⟩
    exact ⟨u,hu,by rw [smul_eq_mul,mul_left_comm]; exact I.mul_mem_left _ ha⟩

theorem le_localPart (p : R →ₐ[F] F) (I : Ideal R) : I ≤ localPart p I :=
  fun x hx => ⟨1,by simp,by simpa using hx⟩

theorem localPart_le [IsDomain A] {p : R →ₐ[F] F} {I : Ideal R}
    (q : R →ₐ[F] A) (h : I ≤ RingHom.ker q) (hh : RingHom.ker q ≤ RingHom.ker p) :
    localPart p I ≤ RingHom.ker q := by
  rintro x ⟨u,hu,hx⟩
  have he : q (u*x) = 0 := h hx
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left fun e => hu (hh e)

theorem regular_local {p : R →ₐ[F] F} {I : Ideal R} (u : R) (hu : p u ≠ 0) :
    Ideal.Quotient.mk (localPart p I) u ∈ (R ⧸ localPart p I)⁰ := by
  let q := Ideal.Quotient.mk (localPart p I)
  have h (x : R ⧸ localPart p I) (hx : q u * x = 0) : x = 0 := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    change q u * q y = 0 at hx
    rw [← map_mul] at hx
    obtain ⟨z,hz,h⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact ⟨z*u,by rw [map_mul];exact mul_ne_zero hz hu,by rwa [mul_assoc]⟩
  exact ⟨h,fun x hx => h x ((mul_comm _ _).trans hx)⟩

theorem local_component [Algebra.FiniteType F R] (p : R →ₐ[F] F) (I : Ideal R)
    (hi : I ≤ RingHom.ker p) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra F A) (_ : IsDomain A)
      (r : R →ₐ[F] A) (w : A →ₐ[F] F), Function.Surjective r ∧
      w.comp r = p ∧ I ≤ RingHom.ker r ∧ trdeg F (R ⧸ localPart p I) ≤ trdeg F A := by
  let J := localPart p I
  let f := Ideal.Quotient.liftₐ J p (fun x hx => localPart_le p hi le_rfl hx)
  let := f.toRingHom.domain_nontrivial
  obtain ⟨P,hP,hreg,hd⟩ := top_component (A := R ⧸ J) F
  let q := Ideal.Quotient.mkₐ F J
  have hk : P ≤ RingHom.ker f := by
    intro x hx
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    change p u = 0
    exact Classical.byContradiction fun h => hreg _ (regular_local u h) hx
  let r := (Ideal.Quotient.mkₐ F P).comp q
  let w := Ideal.Quotient.liftₐ P f (fun _ h => hk h)
  refine ⟨_,inferInstance,inferInstance,inferInstance,r,w,
    (Ideal.Quotient.mkₐ_surjective F P).comp (Ideal.Quotient.mkₐ_surjective F J),rfl,?_,hd⟩
  intro x hx
  change Ideal.Quotient.mkₐ F P (q x) = 0
  rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (le_localPart p I hx),map_zero]

end
end PhaseTwo.ManuscriptChow
