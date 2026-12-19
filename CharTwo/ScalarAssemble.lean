import CharTwo.ScalarSymbols
import CharTwo.ScalarInvolution
import CharTwo.LocalScalarCone
import CharTwo.VertexScalarDescent

/-!
# Descent of the full Theorem A

After scalar extension, reducedness of the two reduced coordinate
algebras suffices for the evaluation statements. The symbol comparison
and the two ring conclusions descend without this requirement.
-/
namespace CharTwo
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace AffineGroup
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) (s : G.Smooth)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem inputs_descend [IsReduced (L ⊗[K] G.Cone)] [IsReduced (L ⊗[K] G.Involutions)]
    (h : (G.extendField L).TheoremAAt (s.extendField L)) : G.AInputs s := by
  have hc := h.cohomology_ring.descend (G.extendH L s)
  have ht := h.tate_ring.descend (G.extendT L)
  exact ⟨G.evalH_surjective_descend s L h.cohomology.bijective.2,
    G.evalT_surjective_descend s L h.tate.bijective.2,
    G.symbols_descend s L ⟨h.symbols.choose⟩,hc.domain,ht.domain,hc.normal,ht.normal,
    hc.gorenstein,ht.gorenstein⟩

end AffineGroup

theorem TheoremAOver.descend (K L : Type) [Field K] [CharP K 2] [Field L] [Algebra K L]
    [CharP L 2] (h : TheoremAOver L)
    (hr : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A), G.Reductive →
      IsReduced (L ⊗[K] G.Cone) ∧ IsReduced (L ⊗[K] G.Involutions)) : TheoremAOver K := by
  apply TheoremAOver.of_inputs
  intro A _ _ _ G red
  obtain ⟨hc,ht⟩ := hr G red
  exact G.inputs_descend red.smooth L (h.at_group _ (red.extendField L))

theorem TheoremA.fields (h : TheoremA)
    (hr : ∀ (K : Type) [Field K] [CharP K 2]
      {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A),
      G.Reductive → IsReduced (AlgebraicClosure K ⊗[K] G.Cone) ∧
        IsReduced (AlgebraicClosure K ⊗[K] G.Involutions)) : TheoremAFields :=
  fun K _ _ => TheoremAOver.descend K (AlgebraicClosure K) (h _) (hr K)

end
end CharTwo
