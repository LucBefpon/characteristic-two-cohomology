import CharTwo.SymbolConeOrbit
import CharTwo.SymbolSectionSquares
import CharTwo.CupInvariant

/-!
# Frobenius descent on the whole punctured section ring

The global class evaluated on the tangent orbit is an inverse pullback
of a matrix coefficient of the canonical cone action. Infinitesimal
invariance of the global class puts that coefficient in the relative
squares. The principal-cover lemma then applies to all regular sections.
-/
namespace CharTwo.AffineGroup.Arc
open Symbol Vertex
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [IsReduced A] {G : AffineGroup K A} (c : G.Arc K) (s : G.Smooth)

theorem cone_matrix (inj : Function.Injective G.regular) (a : G.Cone) :
    G.σ (c.orbit.coneVelocity a) =
      Representation.coeff (G.coneAction s).rep c.coneVelocity.toLinearMap a := by
  apply inj
  funext g
  rw [regular_apply,← Point.inv_eval,c.cone_point,← G.cone_act s,AlgebraAction.act_apply]
  exact (Representation.coeff_eval (G.coneAction s).rep c.coneVelocity.toLinearMap
    (Dual.ofLin G g.eval.toLinearMap) a).symm

include s in
theorem global_squares (inj : Function.Injective G.regular) (x : G.polyD.H) :
    c.orbit.polyEv x ∈ squares K A := by
  obtain ⟨b,rfl⟩ := G.comparison.surjective x
  have h := G.evalH_coeffs s b c.coneVelocity.toLinearMap
  rw [← c.cone_matrix s inj] at h
  have he := map_mem_squares G.σ h
  rw [G.involutive,G.evalH_compare] at he
  exact he

include s in
theorem section_squares (inj : Function.Injective G.regular) (ht : c.tangent ≠ 0)
    (y : Puncture G.polyD) : c.evSections ht y ∈ squares K A := by
  unfold evSections
  refine SectionPull.pull_squares (K := K) (A := A) (R := G.polyD.H) (ι := G.Index) _ _ _ ?_ _
  exact c.global_squares s inj

end
end CharTwo.AffineGroup.Arc
