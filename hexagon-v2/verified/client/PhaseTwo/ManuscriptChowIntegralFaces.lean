import PhaseTwo.ManuscriptChowFaces
import PhaseTwo.ManuscriptChowFamily

/-!
# Restricting an affine family to an integral component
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

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

variable {r : R →ₐ[F] A} {t : A} {c : F} {I J : Ideal R} {L : Ideal A}

def IntegralJoined (F : Type) [Field F] [Algebra F R] (I J : Ideal R) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra F A)
    (r : R →ₐ[F] A) (t : A), Generated F r t ∧ EndAt r t 0 I ∧ EndAt r t 1 J

theorem IntegralJoined.joined (h : IntegralJoined F I J) : Joined F I J := by
  obtain ⟨A,_,_,_,r,t,h⟩ := h
  exact ⟨A,inferInstance,inferInstance,r,t,h⟩

theorem section_regular [L.IsPrime] (h : delta t c ∉ L) : RegularOn (delta t c) L :=
  fun _ hx => (Ideal.IsPrime.mem_or_mem inferInstance hx).resolve_left h

theorem EndAt.subfamily (e : EndAt r t c I) (reg : RegularOn (delta t c) L) :
    let q := Ideal.Quotient.mkₐ F L
    EndAt (q.comp r) (q t) c (sectionIdeal r t c L) := by
  intro q
  have he : delta (q t) c = q (delta t c) := by rw [delta,delta,map_sub,AlgHom.commutes]
  have hk (x : A) : delta (q t) c ∣ q x ↔ x ∈ cut L (delta t c) := by
    rw [he,mem_cut_iff]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mkₐ_surjective F L) y
      refine ⟨z,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
      change q _ = 0
      rw [map_sub,map_mul,hy,sub_self]
    rintro ⟨z,hz⟩
    have hh : q (x-delta t c*z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [map_sub,map_mul,sub_eq_zero] at hh
    exact ⟨q z,hh⟩
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mkₐ_surjective F L) y
    rw [he,← map_mul]
    exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr (reg z (Ideal.Quotient.eq_zero_iff_mem.mp h))
  · exact fun x => (hk (r x)).symm
  intro y
  obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mkₐ_surjective F L) y
  obtain ⟨x,hx⟩ := e.onto z
  exact ⟨x,by rw [AlgHom.comp_apply,← map_sub,he];exact map_dvd q hx⟩

theorem prime_family (g : Generated F r t) (e : EndAt r t 0 I) (e' : EndAt r t 1 J)
    [L.IsPrime] (h : delta t (0 : F) ∉ L) (h' : delta t (1 : F) ∉ L) :
    IntegralJoined F (sectionIdeal r t 0 L) (sectionIdeal r t 1 L) := by
  let q := Ideal.Quotient.mkₐ F L
  refine ⟨A ⧸ L,inferInstance,inferInstance,inferInstance,q.comp r,q t,?_,
    e.subfamily (section_regular h),e'.subfamily (section_regular h')⟩
  intro U ht hr y
  obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mkₐ_surjective F L) y
  exact g (U.comap q) ht hr z

end
end PhaseTwo.ManuscriptChow
