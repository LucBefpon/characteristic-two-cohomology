import Char2AtlasBundleSections

/-! Both versions of the graded conclusion, together with the geometric
effective-divisor criterion that implies them. -/
namespace Char2Atlas
open CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E}

structure GlobalSections (L : Y → Subalgebra K E) : Prop where
  effective : CartierRetractions L
  graded : StrongSections L
  bundles : ∀ (ι : Type) (D : LineBundleCover L ι), ∃ M : CartierData L, Strong M.sectionRing ∧
    ∃ v : ∀ n, M.piece n ≃ₗ[K] D.matching n, ∀ n m (z : M.piece n) (w : M.piece m) i,
      (v (n + m) ⟨z.val * w.val, CartierData.piece_mul z.property w.property⟩).val i =
        (v n z).val i * (v m w).val i

theorem global_sections [CharP K 2] [PreirreducibleSpace Y] {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}
    (cover : ∀ y, ∃ i, y ∈ (c i).domain) (y : Y)
    (h : CartierRetractions L) : GlobalSections L := by
  have hs := strong_sections cover y h
  obtain ⟨i, _⟩ := cover y
  exact ⟨h, hs, fun _ D => D.strong (c i) hs⟩

end
end Char2Atlas
