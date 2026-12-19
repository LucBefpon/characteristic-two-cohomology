import CharTwo.VertexCupDuality
import CharTwo.VertexTrivialCharacter

/-!
# The equivariant canonical formula and the remaining clauses of Theorem B

A symmetric homogeneous free presentation computes the canonical module
of the original cup ring. Its generator is automatically fixed under
the same root groups and big cell as in the two-sided comparison.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.CohomologicalComparison

open Vertex Canonical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {s : G.Smooth} (hc : d.CohomologicalComparison s)

include hc in
theorem canonical_of_presentation (h : G.Reductive) (r : d.RootGroups) (B : BigCell d.weights)
    {σ J : Type} [Fintype σ] [Fintype J] {n : ℕ} {w : J → ℕ}
    {a : σ → d.Cartan} {b : J → d.Cartan}
    (P : Free.Presentation K d.degreePart n w a b)
    {j : J} {τ : J ≃ J} (he : w j = (n-1)*Fintype.card σ)
    (ht : ∀ i, w i + w (τ i) = w j) :
    G.CanonicalShift (Fintype.card σ) := by
  obtain ⟨u,v,Q⟩ := hc.presentation h P
  obtain ⟨e,hw⟩ := (hc.duality_of_presentation h Q he ht).1
  exact ⟨e,hw,r.canonical_invariant B h hw⟩

variable [Algebra.FiniteType K d.Cartan]

include hc in
theorem canonical (h : G.Reductive) (r : d.RootGroups) (B : BigCell d.weights)
    (hex : d.Expansion) (hp : Free.RegularPairing K d.degreePart)
    (hd : ringKrullDim d.Cartan = d.D) : G.CanonicalShift d.D := by
  obtain ⟨e,hw⟩ := (hc.duality h hex hp hd).1
  exact ⟨e,hw,r.canonical_invariant B h hw⟩

include hc in
theorem theoremBAt (h : G.Reductive) (r : d.RootGroups) (B : BigCell d.weights)
    (hex : d.Expansion) (hp : Free.RegularPairing K d.degreePart)
    (hd : ringKrullDim d.Cartan = d.D) (ht : d.WeightConclusion (G.tateUntwist s))
    (hu : d.WeightConclusion (G.cupUntwist s)) : d.TheoremBAt s := by
  obtain ⟨dh,dt⟩ := hc.dimensions h hex ht.height.some
  exact ⟨dh.trans hd,dt.trans hd,ht,hu,hc,hc.character hex,hc.canonical h r B hex hp hd⟩

end CharTwo.AffineGroup.Flag.Data.CohomologicalComparison
