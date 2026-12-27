import PhaseTwo.ManuscriptChowMeeting

/-!
# A general translate preserves rational equivalence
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

open Algebra.TensorProduct
variable {D : Type} [CommRing D]
    [Algebra F R] [Algebra F D] [Algebra F A] [Algebra F B]

theorem finite_generated [Algebra.FiniteType F R] {r : R →ₐ[F] A} {t : A} (g : Generated F r t) :
    Algebra.FiniteType F A := by
  let := r.toAlgebra
  let : IsScalarTower F R A := IsScalarTower.of_algebraMap_eq fun a => (r.commutes a).symm
  let v := Polynomial.aeval (R := R) t
  have hv : Function.Surjective v := g (v.range.restrictScalars F)
    ⟨Polynomial.X,Polynomial.aeval_X t⟩ (fun a => v.range.algebraMap_mem a)
  exact Algebra.FiniteType.trans (S := R) inferInstance (Algebra.FiniteType.of_surjective v hv)

theorem regular_locus [IsDomain R] [Algebra.FiniteType F A] (i : R →ₐ[F] A)
    (u : A) (hu : ∀ x, u*x = 0 → x = 0) :
    ∃ s : R, s ≠ 0 ∧ ∀ z : R →ₐ[F] F, z s ≠ 0 →
      ∀ y, Ideal.Quotient.mk (fiberIdeal i z) u * y = 0 → y = 0 := by
  let I : Ideal A := ⊥
  let q := Ideal.Quotient.mkₐ F (cut I u)
  obtain ⟨s,hs,h⟩ := CharTwo.OrbitOpen.generic_basis (q.comp i)
  refine ⟨s,hs,?_⟩
  intro z hz y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
  have he := residual_exact (I := I) (u := u) (q := q) (Ideal.Quotient.mkₐ_surjective _ _)
    (Ideal.Quotient.mkₐ_ker F _) h hz
  have hr : residual I u = ⊥ := bot_unique fun a ha => hu a ha
  rw [hr,bot_sup_eq] at he
  exact fun hx => he.le (show x ∈ residual (fiberIdeal i z) u from hx)

namespace Motion
variable (m : Motion F R D) [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]

omit [Algebra.FiniteType F R] in
theorem general_face [Algebra.FiniteType F A] {r : R →ₐ[F] A} {t : A} {c : F} {I : Ideal R}
    (e : EndAt r t c I) : ∃ s : R, s ≠ 0 ∧ ∀ z : R →ₐ[F] F, z s ≠ 0 →
      let p := Ideal.Quotient.mkₐ F (fiberIdeal (m.projection r) z)
      Generated F r t → EndAt (p.comp includeRight) ((p.comp includeLeft) t) c (m.pulled I z) := by
  let := tensor_finiteType (F := F) (A := A) (B := D)
  let v : A →ₐ[F] A ⊗[F] D := includeLeft
  have hr : residual (⊥ : Ideal A) (delta t c) = ⊥ := bot_unique fun a ha => e.regular a ha
  have hf := residual_free (A := A ⊗[F] D) (⊥ : Ideal A) (delta t c)
  rw [hr,Ideal.map_bot] at hf
  obtain ⟨s,hs,h⟩ := regular_locus (m.projection r) (v (delta t c))
    (fun x hx => hf.le (show x ∈ residual ⊥ (v (delta t c)) from hx))
  refine ⟨s,hs,?_⟩
  intro z hz p g
  have ho := quotient_over (m.projection r) z
  have hp := Ideal.Quotient.mkₐ_surjective F (fiberIdeal (m.projection r) z)
  have hg := m.meet_gen g z p ho hp
  refine ⟨?_,m.meet_face e z p ho (Ideal.Quotient.mkₐ_ker F _) hp,ring_onto hg c⟩
  rw [← map_delta]
  exact h z hz

theorem general_family {I J : Ideal R} (h : Joined F I J) :
    ∃ s : R, s ≠ 0 ∧ ∀ z : R →ₐ[F] F, z s ≠ 0 → Joined F (m.pulled I z) (m.pulled J z) := by
  obtain ⟨Y,_,_,r,t,g,e₀,e₁⟩ := h
  let := finite_generated (r := r) g
  obtain ⟨s,hs,hs'⟩ := m.general_face e₀
  obtain ⟨u,hu,hu'⟩ := m.general_face e₁
  refine ⟨s*u,mul_ne_zero hs hu,?_⟩
  intro z hz
  rw [map_mul,mul_ne_zero_iff] at hz
  let p := Ideal.Quotient.mkₐ F (fiberIdeal (m.projection r) z)
  exact ⟨_,inferInstance,inferInstance,p.comp includeRight,(p.comp includeLeft) t,
    m.meet_gen (r := r) g z p (quotient_over _ _) (Ideal.Quotient.mkₐ_surjective _ _),
    hs' z hz.1 g,hu' z hz.2 g⟩

end Motion

end
end PhaseTwo.ManuscriptChow
