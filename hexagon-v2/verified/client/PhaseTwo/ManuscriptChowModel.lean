import PhaseTwo.ManuscriptChowChart

/-!
# The affine open of the finite projective model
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
    {a b : F} {s : Fin 4 → A} {j : A} {D : Subalgebra F[X] A}

/-- The finite chart contains both the homogenizing coordinate and all
its products with the four affine coordinates. -/
structure Model (s : Fin 4 → A) (j : A) (D : Subalgebra F[X] A) : Prop where
  finite : Module.Finite F[X] D
  one : j ∈ D
  coord : ∀ i, j * s i ∈ D
  span : ∃ r : F[X], RegularAtEnds r ∧ ∀ W : Submodule F[X] A, j ∈ W →
    (∀ i, j * s i ∈ W) → algebraMap F[X] A r ∈ W

omit [Algebra F A] [IsScalarTower F F[X] A] in
theorem model [Infinite F] [Module.IsTorsionFree F[X] A]
    (h : ∀ x : A, IsAlgebraic F[X] x) (s : Fin 4 → A) :
    ∃ (j : A) (D : Subalgebra F[X] A), Model s j D := by
  obtain ⟨j,hj⟩ := chart h s Finset.univ
  let T := insert j (Set.range (fun i => j*s i))
  have hf : T.Finite := (Set.finite_range _).insert _
  have ht : ∀ x ∈ T, IsIntegral F[X] x := by
    rintro x (rfl | ⟨i,rfl⟩)
    · exact hj.integral
    exact hj.sections _ (Finset.mem_univ i)
  obtain ⟨r,hr,hc⟩ := hj.span
  exact ⟨j,Algebra.adjoin F[X] T,Algebra.finite_adjoin_of_finite_of_isIntegral hf ht,
    Algebra.subset_adjoin (Set.mem_insert j _),
    fun i => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i,rfl⟩),
    r,hr,fun W h₁ h₂ => hc W h₁ (fun i _ => h₂ i)⟩

omit [Algebra F A] [IsScalarTower F F[X] A] in
theorem Model.clear (m : Model s j D)
    (hg : ∀ x, x ∈ Algebra.adjoin F[X] (Set.range s)) (x : A) :
    ∃ n : ℕ, j^n * x ∈ D := by
  induction hg x using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨1,by rw [pow_one];exact m.coord i⟩
  | algebraMap r => exact ⟨0,by rw [pow_zero,one_mul];exact D.algebraMap_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨k,hk⟩ := hy
    exact ⟨n+k,by rw [pow_add,mul_mul_mul_comm];exact D.mul_mem hn hk⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨k,hk⟩ := hy
    refine ⟨n+k,?_⟩
    rw [mul_add,pow_add,mul_assoc _ _ y,mul_comm (j^n) (j^k),mul_assoc]
    exact D.add_mem (D.mul_mem (D.pow_mem m.one _) hn) (D.mul_mem (D.pow_mem m.one _) hk)

omit [Algebra F A] [IsScalarTower F F[X] A] in
theorem Model.unit (m : Model s j D) (c : F) (hc : c = 0 ∨ c = 1) :
    IsUnit (Ideal.Quotient.mk (over A c) j) := by
  obtain ⟨r,hr,h⟩ := m.span
  let W := Ideal.span {j}
  have hw : algebraMap F[X] A r ∈ W := h (W.restrictScalars F[X])
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
    (fun _ => Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  apply isUnit_of_dvd_unit (map_dvd (Ideal.Quotient.mk (over A c))
    (Ideal.mem_span_singleton.mp hw))
  have h₀ : r.eval c ≠ 0 := by rcases hc with rfl|rfl; exact hr.1; exact hr.2
  have he : Ideal.Quotient.mk (over A c) (algebraMap F[X] A r) =
      Ideal.Quotient.mk (over A c) (algebraMap F[X] A (C (r.eval c))) := by
    rw [← sub_eq_zero,← map_sub,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (map_dvd _ X_sub_C_dvd_sub_C_eval)
  rw [he]
  exact (((isUnit_iff_ne_zero.mpr h₀).map C).map _).map _

end
end PhaseTwo.ManuscriptChow
