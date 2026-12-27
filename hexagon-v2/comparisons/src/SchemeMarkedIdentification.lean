import SchemeMarkedReduction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dual of the actual reduction on linear forms

The tangent identification determined by the span in the Lie algebra
agrees with the dual of the degree-one map of the cone comparison
used in the filtered invariant diagram.
-/
namespace SchemeMarked
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Cone
open IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G)

def vertexCotangent :
    CotangentSpace (Stalk (groupOne red x)) →ₗ[K] CotangentSpace (Stalk (lieOrigin red x)) :=
  (cotangentPiece K (maximalIdeal (Stalk (lieOrigin red x)))).symm.toLinearMap.comp
    (((vertexReduction_comparison red x).onPiece 1).comp (cotangentPiece K (maximalIdeal (Stalk (groupOne red x)))).toLinearMap)

theorem vertexCotangent_symbol (w : CotangentSpace (Stalk (groupOne red x))) :
    (cotangentPiece K (maximalIdeal (Stalk (lieOrigin red x))) (vertexCotangent red x w)).val =
      vertexReduction red x (cotangentPiece K (maximalIdeal (Stalk (groupOne red x))) w).val := by
  let h := (vertexReduction_comparison red x).onPiece 1
  exact congrArg Subtype.val ((cotangentPiece K (maximalIdeal (Stalk (lieOrigin red x)))).apply_symm_apply
    (h (cotangentPiece K (maximalIdeal (Stalk (groupOne red x))) w)))

theorem vertexCotangent_linear (a : A) :
    vertexCotangent red x (linearGerm (groupOne red x) (groupRestrict red x a)) =
      linearGerm (lieOrigin red x) (lieRestrict x (G.linearJet a)) := by
  apply (cotangentPiece K (maximalIdeal (Stalk (lieOrigin red x)))).injective
  apply Subtype.ext
  exact (vertexCotangent_symbol red x _).trans (vertexReduction_linear red x a)

theorem vertexCotangent_dual (v : TangentAt (lieOrigin red x)) :
    groupAtOne red x ((vertexCotangent red x).dualMap v) = lieAtZero red x v := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [groupAtOne_apply]
  change v (vertexCotangent red x (linearGerm (groupOne red x) (groupRestrict red x a))) = _
  rw [vertexCotangent_linear, G.linearJet_apply, ← lieAtZero_apply, G.jetCovector_apply]

theorem vertexCotangent_bijective : Function.Bijective (vertexCotangent red x) := by
  obtain ⟨e, he, _⟩ := vertex_identification red x
  have hi := (theoremC_vertex red x).1
  have h : (vertexCotangent red x).dualMap = e.symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    apply hi
    rw [vertexCotangent_dual, LinearEquiv.coe_coe, ← he, LinearEquiv.apply_symm_apply]
  rw [← LinearMap.dualMap_bijective_iff, h]
  exact e.symm.bijective

theorem theoremC_vertex_compatibility :
    ∃! u : CotangentSpace (Stalk (groupOne red x)) ≃ₗ[K] CotangentSpace (Stalk (lieOrigin red x)),
      (∀ w, (cotangentPiece K (maximalIdeal (Stalk (lieOrigin red x))) (u w)).val =
        vertexReduction red x (cotangentPiece K (maximalIdeal (Stalk (groupOne red x))) w).val) ∧
      (∀ v, groupAtOne red x (u.dualMap v) = lieAtZero red x v) ∧
      ∀ p : Tangent (maximalIdeal (Stalk (lieOrigin red x))) →ₐ[K] K,
        direction (p.comp (vertexReduction red x)) = u.dualMap (direction p) := by
  let u := LinearEquiv.ofBijective _ (vertexCotangent_bijective red x)
  refine ⟨u, ⟨vertexCotangent_symbol red x, vertexCotangent_dual red x, ?_⟩, ?_⟩
  · intro p
    apply LinearMap.ext
    intro w
    exact congrArg p (vertexCotangent_symbol red x w).symm
  · intro f hf
    apply LinearEquiv.ext
    intro w
    apply (cotangentPiece K (maximalIdeal (Stalk (lieOrigin red x)))).injective
    exact Subtype.ext ((hf.1 w).trans (vertexCotangent_symbol red x w).symm)

end
end SchemeMarked

#print axioms SchemeMarked.vertexCotangent_symbol
#print axioms SchemeMarked.vertexCotangent_linear
#print axioms SchemeMarked.vertexCotangent_dual
#print axioms SchemeMarked.vertexCotangent_bijective
#print axioms SchemeMarked.theoremC_vertex_compatibility
