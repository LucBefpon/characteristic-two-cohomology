import CharTwo.SymbolSchemeWeights

/-!
# The full quantifiers over maximal tori and Borel subgroups

For every rank the two formulations give equivalent spaces of input
pairs. A reductive group has at least one such pair, and Theorem B
holds for every one, including rank zero. The pair is not required to
come with an opposite, a height, or any root data.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) (r : ℕ)

def SchemePairs :=
  {p : G.SplitMap r × G.SubgroupEquations //
    p.1.ClosedImmersion ∧ p.1.Maximal ∧ p.2.SchemeBorel ∧ p.1.InSubgroup p.2}

def PointPairs :=
  {p : G.Torus r × Subgroup (G.Point K) // p.1.Maximal ∧ G.Borel p.2 ∧ p.1.τ.range ≤ p.2}

def pairEquiv : G.SchemePairs r ≃ G.PointPairs r where
  toFun p :=
    let hf := p.property.1
    ⟨(hf.torus,p.val.2.points K),hf.maximal_iff.mp p.property.2.1,
      (p.val.2.schemeBorel_iff_ground.mp p.property.2.2.1).2,p.property.2.2.2 K⟩
  invFun q := by
    let H : {H : Subgroup (G.Point K) // G.Borel H} := ⟨q.val.2,q.property.2.1⟩
    let U := (G.borelEquiv).symm H
    refine ⟨(q.val.1.splitMap,U.val),q.val.1.splitMap_closed,
      q.val.1.splitMap_maximal.mpr q.property.1,U.property,?_⟩
    apply (q.val.1.splitMap_closed.contained_iff U.val).mpr
    have he : U.val.points K = q.val.2 := congrArg Subtype.val (G.borelEquiv.apply_symm_apply H)
    rw [q.val.1.splitMap_ground,he]
    exact q.property.2.2
  left_inv p := by
    let U : {U : G.SubgroupEquations // U.SchemeBorel} := ⟨p.val.2,p.property.2.2.1⟩
    exact Subtype.ext (Prod.ext p.property.1.recover
      (congrArg Subtype.val (G.borelEquiv.symm_apply_apply U)))
  right_inv q := by
    let H : {H : Subgroup (G.Point K) // G.Borel H} := ⟨q.val.2,q.property.2.1⟩
    exact Subtype.ext (Prod.ext q.val.1.recover_chart
      (congrArg Subtype.val (G.borelEquiv.apply_symm_apply H)))

end
end CharTwo.AffineGroup

namespace CharTwo
open AffineGroup
set_option autoImplicit false

theorem AffineGroup.scheme_pair_exists {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A)
    (red : G.Reductive) : ∃ r, Nonempty (G.SchemePairs r) := by
  obtain ⟨F⟩ := (root_data_existence K G red).1
  exact ⟨F.rank,⟨(G.pairEquiv F.rank).symm
    ⟨(F.T,F.plus),F.maximal,F.positive,by
      change F.T.τ.range ≤ F.plus
      rw [←F.opposite]
      exact inf_le_left⟩⟩⟩

/-- Theorem B with only the prescribed scheme-theoretic input data. -/
def TheoremBOnSchemePairs : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.SchemeCriterion),
    (∃ r, Nonempty (G.SchemePairs r)) ∧
    ∀ {r : ℕ} (f : G.SplitMap r) (hf : f.ClosedImmersion) (hm : f.Maximal)
      (U : G.SubgroupEquations) (hu : U.SchemeBorel), f.InSubgroup U →
        f.WeightsAt (G.reductive_iff_scheme.mpr h) hf hm hu

theorem theoremBOnSchemePairs : TheoremBOnSchemePairs := by
  intro K _ _ _ A _ _ _ G h
  have red := G.reductive_iff_scheme.mpr h
  exact ⟨G.scheme_pair_exists red,fun {_} f hf hm _ hu he => f.scheme_weights_at red hf hm hu he⟩

end CharTwo
