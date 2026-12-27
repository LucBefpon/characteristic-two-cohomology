import PhaseTwo.ManuscriptChowTrim
import PhaseTwo.ManuscriptChowLengths

/-!
# The trimmed family has the same two zero-cycles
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

open Polynomial
variable [Algebra F A] [Algebra F[X] A] [IsScalarTower F F[X] A]

variable [Algebra F R] {r : R →ₐ[F] A} {t : A} {c : F} {I : Ideal R}

theorem delta_X (ht : algebraMap F[X] A X = t) (c : F) :
    algebraMap F[X] A (X-C c) = delta t c := by
  rw [map_sub,ht,delta,IsScalarTower.algebraMap_apply F F[X] A]
  rfl

theorem EndAt.trimDim (e : EndAt r t c I) (ht : algebraMap F[X] A X = t)
    (hc : c = 0 ∨ c = 1) :
    finrank F (R ⧸ I) = finrank F (Fiber (A ⧸ trim F A) c) := by
  let q := Ideal.Quotient.mkₐ F (trim F A)
  let p := Ideal.Quotient.mkₐ F (over (A ⧸ trim F A) c)
  let L := p.comp q
  have he : q (delta t c) = algebraMap F[X] (A ⧸ trim F A) (X - C c) := by
    rw [← delta_X ht]
    rfl
  have hk (x : A) : L x = 0 ↔ delta t c ∣ x := by
    change Ideal.Quotient.mk (over (A ⧸ trim F A) c) (q x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,over,Ideal.mem_span_singleton,← he]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective F (trim F A) y
      have hz : x - delta t c * z ∈ trim F A := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change q (x - delta t c*z) = 0
        rw [map_sub,map_mul,hy,sub_self]
      have hd := near_dvd ((trim_mem.mp hz) c hc)
      rw [delta_X ht] at hd
      exact (dvd_sub_left (dvd_mul_right _ _)).mp hd
    exact map_dvd q
  refine dim_quot (L.comp r) I (fun x => (e.ker x).trans (hk _).symm) ?_
  intro y
  have hs : Function.Surjective L :=
    (Ideal.Quotient.mkₐ_surjective F (over (A ⧸ trim F A) c)).comp
      (Ideal.Quotient.mkₐ_surjective F (trim F A))
  obtain ⟨a,rfl⟩ := hs y
  obtain ⟨x,hx⟩ := e.onto a
  exact ⟨x,Eq.symm (sub_eq_zero.mp ((map_sub L _ _).symm.trans ((hk _).mpr hx)))⟩

end
end PhaseTwo.ManuscriptChow
