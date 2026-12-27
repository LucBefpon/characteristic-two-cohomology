import PhaseTwo.ManuscriptChowCycles

/-!
# Generators for a closed family in the smooth affine quadric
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

variable {a b : F}

omit [Algebra F[X] A] [IsScalarTower F F[X] A] in
theorem three_generated (r : Three a b →ₐ[F] A) (U : Subalgebra F A)
    (h : ∀ i, r (universal a b i) ∈ U) (x : Three a b) : r x ∈ U := by
  let q := Ideal.Quotient.mkₐ F (Ideal.span {chowPoly a b 1 0 0 0})
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective F (Ideal.span {chowPoly a b 1 0 0 0}) x
  change r (q p) ∈ U
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.C_eq_algebraMap,q.commutes,r.commutes]; exact U.algebraMap_mem a
  | add p s hp hs => rw [map_add,map_add]; exact U.add_mem hp hs
  | mul_X p i hp => rw [map_mul,map_mul]; exact U.mul_mem hp (h i)

def Generated (F : Type) [Field F] [Algebra F R] [Algebra F A]
    (r : R →ₐ[F] A) (t : A) :=
  ∀ U : Subalgebra F A, t ∈ U → (∀ x, r x ∈ U) → ∀ y, y ∈ U

variable {r : Three a b →ₐ[F] A} {t : A}

theorem generated_poly (g : Generated F r t) (ht : algebraMap F[X] A X = t) :
    ∀ y, y ∈ Algebra.adjoin F[X] (Set.range (r ∘ universal a b)) := by
  let U := Algebra.adjoin F[X] (Set.range (r ∘ universal a b))
  apply g (U.restrictScalars F)
  · rw [← ht]
    exact U.algebraMap_mem _
  · apply three_generated
    exact fun i => Algebra.subset_adjoin ⟨i,rfl⟩

theorem poly_finite {s : Fin 4 → A} (hg : ∀ x, x ∈ Algebra.adjoin F[X] (Set.range s)) :
    Algebra.FiniteType F A := by
  have hs : Function.Surjective (MvPolynomial.aeval (R := F[X]) s) := by
    rw [← AlgHom.range_eq_top,MvPolynomial.aeval_range]
    exact top_unique fun x _ => hg x
  exact Algebra.FiniteType.trans (S := F[X]) inferInstance (Algebra.FiniteType.of_surjective _ hs)

omit [Algebra F A] [IsScalarTower F F[X] A] in
theorem poly_quot {s : Fin 4 → A} (hg : ∀ x, x ∈ Algebra.adjoin F[X] (Set.range s))
    (J : Ideal A) : ∀ x, x ∈ Algebra.adjoin F[X] (Set.range (Ideal.Quotient.mkₐ F[X] J ∘ s)) := by
  let q := Ideal.Quotient.mkₐ F[X] J
  let U := Algebra.adjoin F[X] (Set.range (q ∘ s))
  have h : Algebra.adjoin F[X] (Set.range s) ≤ U.comap q := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin ⟨i,rfl⟩
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective F[X] J y
  exact h (hg x)

end
end PhaseTwo.ManuscriptChow
