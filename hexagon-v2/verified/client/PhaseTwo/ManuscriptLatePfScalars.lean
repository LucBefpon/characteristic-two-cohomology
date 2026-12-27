import PhaseTwo.ManuscriptLatePfEvaluate

/-! # Corollary 12.2, sufficiency of precisely the printed powers -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable [CharP K 2]

def Wanted (n s : ℕ) : Prop := ∃ r : ℕ, s = 2^r ∧ 2*s ≤ n+1

theorem Wanted.bounds {s : ℕ} (hs : Wanted n s) : 1 ≤ s ∧ s ≤ n := by
  obtain ⟨r,rfl,h⟩ := hs
  have : 0 < 2^r := pow_pos (by decide) _
  omega

def scalarSet (K : Type) [Field K] (n : ℕ) (f : ℕ → Prop) : Set (Polys K n) :=
  {x | ∃ j, f j ∧ x = spPfaffCoeff K n j}

def presentation (K : Type) [Field K] (n : ℕ) : Ideal (Polys K n) :=
  Ideal.span (spMatrixRel K n ∪ scalarSet K n (fun j => 1 ≤ j ∧ j ≤ n))

omit [CharP K 2] in
theorem universal (I J : Ideal (Polys K n))
    (h : ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra K R]
      (φ : Polys K n →+* R), (I ≤ RingHom.ker φ ↔ J ≤ RingHom.ker φ)) : I = J := by
  have aux (A B : Ideal (Polys K n))
      (k : ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra K R]
        (φ : Polys K n →+* R), A ≤ RingHom.ker φ → B ≤ RingHom.ker φ) : B ≤ A := by
    by_cases ht : A = ⊤
    · rw [ht]; exact le_top
    let := Ideal.Quotient.nontrivial_iff.mpr ht
    simpa only [Ideal.mk_ker] using k _ (Ideal.Quotient.mk A) (by rw [Ideal.mk_ker])
  exact le_antisymm (aux J I (fun R _ _ _ φ => (h R φ).mpr))
    (aux I J (fun R _ _ _ φ => (h R φ).mp))

theorem scalar_test [CharP R 2] (φ : Polys K n →+* R) (f : ℕ → Prop)
    (hf : ∀ j, f j → j ≤ n) :
    Ideal.span (scalarSet K n f) ≤ RingHom.ker φ ↔
      ∀ j, f j → scalar ((spGenP K n).map φ) j = 0 := by
  rw [Ideal.span_le]
  constructor
  · intro h j hj
    rw [← scalar_map (generic K n),← generic_coeff (hf j hj)]
    exact h ⟨j,hj,rfl⟩
  rintro h _ ⟨j,hj,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,generic_coeff (hf j hj),scalar_map (generic K n),h j hj]

theorem scalar_drop (K : Type) [Field K] [CharP K 2] [Algebra K R] [CharP R 2]
    (h : Alternating P) (hp : P * sympJ R n * P = 0) :
    (∀ j, 1 ≤ j ∧ j ≤ n → scalar P j = 0) ↔ (∀ j, Wanted n j → scalar P j = 0) := by
  refine ⟨fun a j hj => a j hj.bounds,fun a j hj => ?_⟩
  have hm : scalar P j ∈ Ideal.span {x : R | ∃ k, 1 ≤ k ∧ k ≤ n ∧ x = scalar P k} :=
    Ideal.subset_span ⟨j,hj.1,hj.2,rfl⟩
  rw [scalar_ideal K h hp] at hm
  have hi : Ideal.span {x : R | ∃ r : ℕ, 2 * 2 ^ r ≤ n + 1 ∧ x = scalar P (2 ^ r)} ≤ ⊥ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    exact a _ ⟨r,rfl,hr⟩
  exact hi hm

theorem sufficient (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    presentation K n = Ideal.span (spMatrixRel K n ∪ scalarSet K n (Wanted n)) := by
  apply universal
  intro R _ _ _
  let : CharP R 2 := charP_of_injective_algebraMap (algebraMap K R).injective 2
  intro φ
  rw [presentation,Ideal.span_union,Ideal.span_union,sup_le_iff,sup_le_iff,matrix_test,
    scalar_test _ _ (fun _ h => h.2),scalar_test _ _ (fun _ h => h.bounds.2)]
  exact and_congr_right fun h => scalar_drop K ((generic K n).map φ) h.2

end
end PhaseTwo.ManuscriptLate.Pf
