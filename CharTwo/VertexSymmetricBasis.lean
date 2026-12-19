import CharTwo.VertexSymmetricPieces

/-!
# Comparison with a second polynomial presentation

This specializes the universal comparison to an arbitrary second Lie
basis. Both differentials here are the original restricted-cochain
constructions, computed in their respective bases.
-/

namespace CharTwo.AffineGroup
open MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A ι : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) [Fintype ι]
    (b : Module.Basis ι K G.lie)

abbrev basisModel : G.Cochains (MvPolynomial ι K) := (G.modelOf b).symmetric

omit [Algebra.FiniteType K A] in
theorem basisModel_linear (ℓ : Module.Dual K G.lie) :
    (G.basisModel b).linear ℓ = (G.modelOf b).linear ℓ := rfl

theorem basisModel_D : (G.modelOf b).D = (G.basisModel b).D := by
  have h : ∀ D E : Differential K (MvPolynomial ι K), D.d = E.d → D = E := by
    rintro ⟨D,hD⟩ ⟨E,hE⟩ e
    change D = E at e
    subst E
    rfl
  exact h _ _ (Cochains.basis_d (G := G) b)

theorem polynomialModel_D : G.polynomialModel.D = G.polyD :=
  (G.basisModel_D G.lieBasis).symm

theorem polynomial_initial (s : G.Smooth) {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    G.polynomialModel.initial s a ha = G.initial s a ha :=
  G.polynomialModel.change_self (G.initial s a ha)

theorem basisModel_change (x : G.Q) :
    (G.basisModel b).fromQ x = G.model.basisEquiv (G.modelOf b) x :=
  DFunLike.congr_fun (G.model.symmetric_change (G.modelOf b)) x

/-- The known change of variables agrees with the universal isomorphism. -/
def basisChain : Local.ChainEquiv G.polyD (G.modelOf b).D where
  e := G.model.basisEquiv (G.modelOf b)
  chain x := by
    rw [G.basisModel_D b, ← G.basisModel_change b, ← G.basisModel_change b]
    exact (G.basisModel b).D_fromQ x

theorem basisChain_linear (ℓ : Module.Dual K G.lie) :
    (G.basisChain b).e (G.model.linear ℓ) = (G.modelOf b).linear ℓ :=
  G.model.changeTo_linear _ ℓ

theorem basisChain_degree (q : ℕ) (x : G.Q) :
    (G.basisChain b).e x ∈ homogeneousSubmodule ι K q ↔
      x ∈ homogeneousSubmodule G.Index K q := by
  rw [← (G.modelOf b).symmetric_part, ← G.polynomial_part]
  exact (G.basisModel_change b x) ▸ G.polynomialModel.change_mem (G.basisModel b)

theorem basisChain_coneDegree (q : ℕ) (x : G.Cone) :
    (G.basisChain b).cone x ∈ (homogeneousSubmodule ι K q).map
      (G.modelOf b).D.restrict.toLinearMap ↔ x ∈ G.coneDegree q :=
  (G.basisChain b).cone_mem (G.basisChain_degree b q) x

theorem basisChain_cohomology (q : ℕ) (x : G.polyD.H) :
    (G.basisChain b).cohomology x ∈ (G.modelOf b).D.piece (homogeneousSubmodule ι K q) ↔
      x ∈ G.polyD.piece (homogeneousSubmodule G.Index K q) :=
  (G.basisChain b).piece_mem (G.basisChain_degree b q) x

theorem basisChain_initial (s : G.Smooth) {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    (G.basisChain b).e (G.initial s a ha) =
      ((G.basisModel b).initialIso s q
        (Symbol.layerClass K (Symbol.adic G.m) q a ha)).val :=
  (G.basisModel_change b _).symm.trans ((G.basisModel b).initialIso_class s ha).symm

end
end CharTwo.AffineGroup
