import CharTwo.VertexCupPresentation
import CharTwo.VertexDuality
import CharTwo.VertexDualBelow

/-!
# Local cohomology of the cup algebra from the graded comparison

This is the graded algebra part of the canonical-module formula including
the exact shift. The resolution and its local cohomology are those used
in the statement of Theorem B, on the original cup algebra.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.CohomologicalComparison

open Vertex Canonical
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {s : G.Smooth} (hc : d.CohomologicalComparison s)

include hc in
theorem duality_of_presentation (h : G.Reductive) {σ B : Type} [Fintype σ] [Fintype B]
    {n : ℕ} {w : B → ℕ} {u : σ → G.H} {v : B → G.H}
    (P : Free.Presentation K (fun q z => z ∈ G.cupDegree q) n w u v)
    {b : B} {τ : B ≃ B} (he : w b = (n-1)*Fintype.card σ)
    (ht : ∀ j, w j + w (τ j) = w b) :
    (∃ e : Omega G.cupGrading (Fintype.card σ) (Fintype.card σ), Generates e) ∧
      ∀ k, k ≠ Fintype.card σ → ∀ j, Subsingleton (LocalCohomology G.cupGrading k j) := by
  let := hc.domain h
  have hp : (w b : ℤ) + Fintype.card σ = (n : ℤ) * Fintype.card σ := by
    rw [he,Nat.cast_mul,Nat.cast_sub P.pos,Nat.cast_one,sub_mul,one_mul,sub_add_cancel]
  refine ⟨Duality.canonical (U := G.cupGrading) P G.internalGrading ht hp,fun k hk _ => ?_⟩
  rcases lt_or_gt_of_ne hk with h | h
  · exact Duality.vanish_below P G.internalGrading h
  exact Duality.vanish_above P G.internalGrading h

include hc in
theorem duality [Algebra.FiniteType K d.Cartan] (h : G.Reductive)
    (hex : d.Expansion) (hp : Free.RegularPairing K d.degreePart)
    (hd : ringKrullDim d.Cartan = d.D) :
    (∃ e : Omega G.cupGrading d.D d.D, Generates e) ∧
      ∀ k, k ≠ d.D → ∀ j, Subsingleton (LocalCohomology G.cupGrading k j) := by
  obtain ⟨n,σ,B,hσ,hB,w,u,v,P,hd',b,τ,he,ht⟩ := hc.symmetric_basis h hex hp
  have ht' : d.D = Fintype.card σ := by exact_mod_cast hd.symm.trans hd'
  rw [ht']
  exact hc.duality_of_presentation h P he ht

end CharTwo.AffineGroup.Flag.Data.CohomologicalComparison
