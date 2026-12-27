import CharTwo.ActionSubquotient
import PhaseTwo.SplitFieldFinite
import PhaseTwo.ManuscriptPicardUScalar

/-! # Reducedness over the separable closure -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open scoped TensorProduct
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000


private theorem finite_support {K L A : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] (x : (separableClosure K L) ⊗[K] A) :
    ∃ t : Finset L, (∀ z ∈ t, z ∈ separableClosure K L) ∧
      ∀ (D : IntermediateField K L) (hle : D ≤ separableClosure K L),
        (∀ z ∈ t, z ∈ D) →
        ∃ y : D ⊗[K] A, Algebra.TensorProduct.map (IntermediateField.inclusion hle)
             (AlgHom.id K A) y = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    refine ⟨{c.val},by simp,fun D hle hd => ?_⟩
    exact ⟨(⟨c.val,hd c.val (Finset.mem_singleton_self _)⟩ : D) ⊗ₜ[K] a,
      by rw [Algebra.TensorProduct.map_tmul]; rfl⟩
  | add x y hx hy =>
    obtain ⟨t,h₁,h₂⟩ := hx
    obtain ⟨s,k₁,k₂⟩ := hy
    refine ⟨t ∪ s,fun z hz => (Finset.mem_union.mp hz).elim (h₁ z) (k₁ z),fun D hle hd => ?_⟩
    obtain ⟨a,rfl⟩ := h₂ D hle (fun z hz => hd z (Finset.mem_union_left _ hz))
    obtain ⟨b,rfl⟩ := k₂ D hle (fun z hz => hd z (Finset.mem_union_right _ hz))
    exact ⟨a+b,map_add _ _ _⟩

theorem separable_galois (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] : IsGalois K (separableClosure K L) := by
  let : IsAlgClosure K L := ⟨inferInstance,inferInstance⟩
  infer_instance

theorem separable_reduced (K L A : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] [CommRing A] [Algebra K A] [IsReduced A] :
    IsReduced ((separableClosure K L) ⊗[K] A) := by
  let : IsAlgClosure K L := ⟨inferInstance,inferInstance⟩
  constructor
  intro x hx
  obtain ⟨t,h₁,h₂⟩ := finite_support x
  obtain ⟨D,hf,hg,hd⟩ := PhaseTwo.SplitField.finite_galois h₁
  have hle : D ≤ separableClosure K L := (le_separableClosure_iff K L D).mpr inferInstance
  let i := IntermediateField.inclusion hle
  have hi : Function.Injective (Algebra.TensorProduct.map i (AlgHom.id K A)) :=
    CharTwo.AffineGroup.AlgebraAction.tensorMap_inj A i i.injective
  obtain ⟨y,rfl⟩ := h₂ D hle hd
  let : IsReduced (D ⊗[K] A) := galois_reduced D
  have hz : IsNilpotent y := (IsNilpotent.map_iff hi).mp hx
  rw [hz.eq_zero,map_zero]

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
