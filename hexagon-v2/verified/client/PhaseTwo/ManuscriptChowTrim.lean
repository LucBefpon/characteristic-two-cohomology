import PhaseTwo.ManuscriptChowDependence

/-!
# An algebraic torsion-free family with unchanged boundary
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

def trim (F A : Type) [Field F] [CommRing A] [Algebra F[X] A] :=
  near (algebraMap F[X] A X) ⊓ near (algebraMap F[X] A (X - 1))

omit [Algebra F A] [IsScalarTower F F[X] A] in
theorem trim_mem {x : A} :
    x ∈ trim F A ↔ ∀ c : F, c = 0 ∨ c = 1 →
      x ∈ near (algebraMap F[X] A (X - C c)) := by
  change x ∈ near (algebraMap F[X] A X) ∧ x ∈ near (algebraMap F[X] A (X-1)) ↔ _
  constructor
  · intro h c hc
    rcases hc with rfl|rfl
    · simpa only [map_zero,sub_zero] using h.1
    simpa only [map_one] using h.2
  intro h
  exact ⟨by simpa only [map_zero,sub_zero] using h 0 (Or.inl rfl),
    by simpa only [map_one] using h 1 (Or.inr rfl)⟩

theorem trim_free (h : ∀ c : F, c = 0 ∨ c = 1 → ∀ x,
    algebraMap F[X] A (X - C c) * x = 0 → x = 0) :
    IsTorsionFree F[X] (A ⧸ trim F A) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro p x hx
  by_cases hp : p = 0
  · exact Or.inl hp
  right
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Algebra.smul_def] at hx
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk (trim F A) (algebraMap F[X] A p * y) = 0 from hx)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (trim_mem.mpr fun c hc =>
    near_poly rfl (h c hc) hp (trim_mem.mp hm c hc))

theorem trim_algebraic [Algebra.FiniteType F A] (h : ∀ c : F, c = 0 ∨ c = 1 →
    FiniteAt F (algebraMap F[X] A (X - C c))) (x : A ⧸ trim F A) :
    IsAlgebraic F[X] x := by
  let q := Ideal.Quotient.mkₐ F[X] (trim F A)
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective F[X] (trim F A) x
  obtain ⟨p,hp,h₀⟩ := local_relation (h 0 (Or.inl rfl)) y
  obtain ⟨r,hr,h₁⟩ := local_relation (h 1 (Or.inr rfl)) y
  refine ⟨p*r,mul_ne_zero hp hr,?_⟩
  change aeval (q y) (p*r) = 0
  rw [aeval_algHom_apply]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [map_mul]
  simp only [map_zero,sub_zero] at h₀
  simp only [map_one] at h₁
  exact ⟨Ideal.mul_mem_right _ _ h₀,Ideal.mul_mem_left _ _ h₁⟩

end
end PhaseTwo.ManuscriptChow
