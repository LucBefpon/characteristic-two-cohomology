import PhaseTwo.ManuscriptEarlyStabilizerFormula

/-! # Stabilizer test and differential of a matrix coefficient of the adjoint action -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.Local.Jet

variable [CharP K 2] [Algebra.FiniteType K A]

theorem scheme_test (g : G.Point R) (v : G.lie) :
    g ∈ (G.adjoint.schemeStabilizer (G.model.atVector v)).points R ↔
      action g (G.scalarLie R v) = G.scalarLie R v := by
  have hv : G.vector ((Algebra.ofId K R).comp (G.model.atVector v)) = G.scalarLie R v := by
    ext b
    rw [G.vector_apply,AlgHom.comp_apply,G.linearJet_apply,Restricted.atVector_linear]
    rfl
  rw [← SubgroupEquations.range,AlgebraAction.schemeStabilizer_test,← G.vector_injective.eq_iff,
    G.adjoint_point,hv]
  rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem action_coeff (g : G.Point R) (v : G.lie) (a : A) :
    g.eval (G.σ (G.adj G.generic (G.scalarLie A v) a)) = action g (G.scalarLie R v) a := by
  have h := action_extend g⁻¹.eval G.generic⁻¹ v a
  rw [map_inv,extend_generic,inv_inv,Point.inv_eval] at h
  change g.eval (G.σ (G.adj G.generic⁻¹⁻¹ (G.scalarLie A v) a)) = _ at h
  rwa [inv_inv] at h

theorem action_derivative (s : G.Smooth) (v w : G.lie) (a : A) :
    w.val.lin (G.σ (G.adj G.generic (G.scalarLie A v) a)) =
      (G.model.ad v w).val.lin a := by
  obtain ⟨g,hg,hw⟩ := tangent_jet G s w
  have he := action_extend g.eval G.generic⁻¹ v a
  rw [map_inv,extend_generic] at he
  change g.eval (G.adj G.generic⁻¹⁻¹ (G.scalarLie A v) a) =
    G.adj g⁻¹⁻¹ (G.scalarLie _ v) a at he
  rw [inv_inv,inv_inv] at he
  have h := (adj_terms G g hg v).2
  rw [hw,← model_ad] at h
  rw [Cartier.tangent_inv,← h,← hw,term_apply,term_apply,AlgHom.toLinearMap_apply,he]

end
end PhaseTwo.Manuscript.Stabilizer
