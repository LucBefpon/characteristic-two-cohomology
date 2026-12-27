import PhaseTwo.ManuscriptPicardDepthRegular

/-!
# Converting Krull dimension into the regular sequences in the depth test

Over an algebraically closed field, linear Noether normalization
on an irreducible closed set gives monic equations in sufficiently
many independent transverse directions. Thus the dimension assumption
on the exceptional locus really is a Krull dimension bound.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

open CharTwo Module

variable {K ι σ : Type} [Field K] [Fintype ι] [Fintype σ] {n : ℕ}

omit [Fintype σ] in
theorem relation (I : Ideal (Poly ι K)) (w : σ → ι → K)
    (hfin : ((Ideal.Quotient.mkₐ K I).comp (forms w)).toRingHom.Finite)
    (x : Poly ι K) : ∃ f : (Poly σ K)[X], f.Monic ∧ f.eval₂ (forms w).toRingHom x ∈ I := by
  let q := Ideal.Quotient.mk I
  let z := q.comp (forms w).toRingHom
  let := z.toAlgebra
  let : Module.Finite (Poly σ K) (Poly ι K ⧸ I) := hfin
  obtain ⟨f,hf,he⟩ := (Algebra.IsIntegral.of_finite (Poly σ K) (Poly ι K ⧸ I)).isIntegral (q x)
  refine ⟨f,hf,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [hom_eval₂]
  exact he

variable [IsAlgClosed K]

theorem grade_of_dimension (I : Ideal (Poly ι K)) [I.IsPrime]
    (h : (n : WithBot ℕ∞) + ringKrullDim (Poly ι K ⧸ I) ≤ (Fintype.card ι : WithBot ℕ∞)) :
    Grade I ⊥ n := by
  let q := Ideal.Quotient.mkₐ K I
  let L := LinearMap.range (q.toLinearMap.comp (form (ι := ι) (K := K)))
  have hv (i : ι) : (q ∘ MvPolynomial.X) i ∈ L := by
    exact ⟨Pi.single i 1,by simp [form_single]⟩
  have hq : Function.Surjective (MvPolynomial.aeval (R := K) (q ∘ MvPolynomial.X)) := by
    rw [← MvPolynomial.aeval_unique]
    exact Ideal.Quotient.mkₐ_surjective K I
  obtain ⟨τ,_,z,hz,hi,hfin⟩ := Vertex.Normalize.normalize _ L hv hq
  obtain ⟨M,hM⟩ := Ideal.exists_maximal (Poly ι K ⧸ I)
  have hd := (Local.finite_point_dim (MvPolynomial.aeval (R := K) z).toRingHom hi hfin M).2
  have hn : n + Fintype.card τ ≤ Fintype.card ι := by
    rw [hd,Nat.card_eq_fintype_card,← Nat.cast_add] at h
    exact_mod_cast h
  choose w hw using hz
  have he : q.comp (forms w) = MvPolynomial.aeval z := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,forms,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact hw i
  rw [← he] at hfin
  obtain ⟨u,v,hu,hv⟩ := transverse w hn
  exact grade_forms I w u v hu hv (fun i => relation I w hfin (form (u i)))

theorem codim_of_dimension (I : Ideal (Poly ι K))
    (h : (n : WithBot ℕ∞) + ringKrullDim (Poly ι K ⧸ I) ≤ (Fintype.card ι : WithBot ℕ∞)) :
    Codim I n := by
  intro P hP hp
  apply grade_of_dimension
  refine le_trans (add_le_add_right ?_ _) h
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hp)
    (Ideal.Quotient.factor_surjective hp)

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
