import CharTwo.Main
import CharTwo.GeoCascade
import CharTwo.ScalarFields

/-!
# Theorem A over arbitrary characteristic-two fields

The geometric hypotheses here allow arbitrary forms of the group.
Reducedness after extension to an algebraic closure is a conclusion,
including when the ground field is imperfect. All maps over the
ground field are the original evaluation and symbol maps.
-/
namespace CharTwo
open AffineGroup
open scoped TensorProduct
set_option autoImplicit false

theorem AffineGroup.geometric_reductions {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (red : G.Reductive) (L : Type) [Field L] [Algebra K L]
    [CharP L 2] [Normal K L] [IsAlgClosed L] :
    IsReduced (L ⊗[K] G.Cone) ∧ IsReduced (L ⊗[K] G.Involutions) := by
  let r := red.extendField L
  let := r.domain
  obtain ⟨⟨F⟩,hd⟩ := root_data_existence L (G.extendField L) r
  obtain ⟨d⟩ := hd F
  exact G.scalar_reduced red L F d fun _ h hs hr => Geometric.transportable h hs hr

/-- Corollary on other ground fields in the orbits section. -/
theorem theoremAFields : TheoremAFields :=
  theoremA.fields fun K _ _ _ _ _ _ G red =>
    G.geometric_reductions red (AlgebraicClosure K)

/-- The two main theorems with nonvacuity and the field corollary. -/
theorem verifiedWithFields : RootDataExistence ∧ TheoremA ∧ TheoremB ∧ TheoremAFields :=
  ⟨root_data_existence,theoremA,theoremB,theoremAFields⟩

end CharTwo

#print axioms CharTwo.AffineGroup.geometric_reductions
#print axioms CharTwo.theoremAFields
#print axioms CharTwo.verifiedWithFields
