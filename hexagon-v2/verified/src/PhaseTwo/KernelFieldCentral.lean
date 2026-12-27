import PhaseTwo.KernelFieldEmbedding

/-! # Central canonical lines inside both scheme stabilizers over any field -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000


open CharTwo.AstraSprint Polynomial
open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G) {φ : (additiveLine K).Hom G}
    (hφ : Canonical red x φ)
open DLine
include hφ

theorem central_lie : Fixes x (value φ 1) ↔ Centralizes φ (LieStab red x) := by
  constructor
  · intro h R _ _ g hg p
    let L := AlgebraicClosure K
    let i : R →ₐ[K] L ⊗[K] R := Algebra.TensorProduct.includeRight
    let u := (G.restrictPoint L (L ⊗[K] R)).symm (Point.extend i g)
    have hu : G.restrictPoint L _ u = Point.extend i g := MulEquiv.apply_symm_apply _ _
    let := (Geometric.reductions (R := L) red).1
    have hs : u ∈ (LieStab (red.extendField L) (extendNull red L x)).points (L ⊗[K] R) := by
      apply (stabilizer_point (G.scalarCone_extends L red.smooth)
        (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (extendNull_apply red L x) u).mpr
      rw [hu]
      exact (LieStab red x).extend i g hg
    have hp := (pair_extend L red x _).mpr (value_one red x hφ)
    have hf := (fixes_closed _ _ _ hp).mp ((fixes_extend L red x _).mpr h)
    have hc := (DLine.centralizes_lie _ _).mpr (DLine.central_line _ _ hf) _ u hs (linePoint L (i (p.eval X)))
    have eq := congrArg (G.restrictPoint L (L ⊗[K] R)) hc
    rw [map_mul,map_mul,map_inv,hu,line_compare red x hφ (L := L) i (p.eval X),
      ← map_inv,← map_mul,← map_mul] at eq
    rw [← linePoint_eval p]
    exact Point.ext (AlgHom.ext fun a => (Scalar.Extends.original K L R).injective
      (congrArg (fun v : G.Point (L ⊗[K] R) => v.eval a) eq))
  intro h
  apply ((tests red (value_one red x hφ)).out 8 1).mp
  intro R _ _ g hg
  apply (involution_stabilizer_test _ _ red.smooth g).mpr
  exact h R g hg (base R (linePoint K (1 : K)))

theorem central_group : Fixes x (value φ 1) ↔ Centralizes φ (GroupStab red (value φ 1)) := by
  constructor
  · intro h R _ _ g hg
    apply (central_lie red x hφ).mp h R g
    rw [stabilizers_of_fixes red (value_one red x hφ) h R]
    exact hg
  intro h
  apply ((tests red (value_one red x hφ)).out 9 1).mp
  intro R _ _ g hg
  have he := h.tangent g hg (LineField.unit K)
  rw [LineField.derivative red x hφ] at he
  exact (cone_stabilizer_test red.smooth _ _ g).mpr he

theorem line_embeddings (hx : x.val ≠ 0) : List.TFAE [
    Fixes x (value φ 1), LineTest x φ,
    ∀ t, Fixes x (value φ t), ∃ t, t ≠ 0 ∧ Fixes x (value φ t),
    Centralizes φ (LieStab red x), Centralizes φ (GroupStab red (value φ 1)),
    EmbedsCentrally φ (LieStab red x), EmbedsCentrally φ (GroupStab red (value φ 1))] := by
  tfae_have 1 ↔ 2 := line_test red x hφ
  tfae_have 3 ↔ 1 := value_all red x hφ
  tfae_have 1 → 4 := fun h => ⟨1,one_ne_zero,h⟩
  tfae_have 4 → 1 := by
    rintro ⟨t,ht,h⟩
    exact (value_test red x hφ ht).mp h
  tfae_have 1 ↔ 5 := central_lie red x hφ
  tfae_have 1 ↔ 6 := central_group red x hφ
  tfae_have 7 ↔ 5 := embedding_criterion φ _ (line_closed red x hφ hx) (line_in_lie red x hφ _ _)
  tfae_have 8 ↔ 6 := embedding_criterion φ _ (line_closed red x hφ hx) (line_in_group red φ _ _)
  tfae_finish

end
end PhaseTwo.KernelField

