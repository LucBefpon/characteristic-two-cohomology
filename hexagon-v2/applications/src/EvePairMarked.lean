import EvePairCriterion
import QuotAtlasConclusion

/-!
# Applying the pair criterion to a released quotient

The cover, homogeneous parameter and equivariance of the coordinate
embedding all come from the same QuotientConclusion. This works for
the upper open, before choosing a splitting or a target embedding.
-/
namespace EvePair
open CharTwo CharTwo.OrbitOpen QuotAtlas TargetBridge TargetBridge.LRS
noncomputable section
set_option autoImplicit false

variable {K A R B Y D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {Z : G.AlgebraAction B} {z : B →ₐ[K] K} {n : ℕ}
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}

theorem mark_cover (h : QuotientConclusion Z z X j n) : Covers j (charts j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := h
  exact hc

theorem at_mark (h : QuotientConclusion Z z X j n)
    (b : Binary P (Spec K A) M) (a : Hom M P) (i : Hom (openSpec K (zariski (charts j))) P) :
    Equivariant X b a i ↔
      let F := i.comp (asMap (⟨j,mark_cover h⟩ : Test K (charts j) A))
      let x := representative G
      let g := actor G
      a.comp (b.pair (F.comp (Spec.map x.eval)) (Spec.map g.eval)) =
        F.comp (Spec.map (g⁻¹ * x).eval) := by
  obtain ⟨_,_,_,hj,_,_,_,_,_,_,_,_,hc,m,_⟩ := h
  exact equivariant_iff_pair m hj b a i

#print axioms mark_cover
#print axioms at_mark

end
end EvePair
