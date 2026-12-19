import CharTwo.VertexDualityPolynomial
import CharTwo.VertexDualBelow

/-!
# The local side of the comparison, from the normalization alone

Both canonical modules are computed from the same homogeneous polynomial
basis. No canonical shift or equivariant generator is needed as input.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    {σ B : Type} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    {W : IndexedAlgebra K R ℤ}
    {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {Y : G.AlgebraAction R} (h : Graded W Y) (hd : G.separating)
    (hy : CentralTrivial Y) (h0 : ∀ x ∈ W.space 0, ∃ c : K, x = c • (1 : R))
    (hc : CharacterFree G) {D : ℕ}
    [CharP K 2] [IsDomain R] (N : Internal W) (F : Normalization W D)

open Vertex

include N F in
theorem Normalization.local_dual :
    (∃ z : Omega W D D, Generates z) ∧
    (∀ k, k ≠ D → ∀ j, Subsingleton (LocalCohomology W k j)) := by
  obtain ⟨d,σ,B,hσ,hB,w,r,g,b,τ,F,rfl,he,ht⟩ := F
  have hp : (w b : ℤ) + Fintype.card σ = (d : ℤ) * Fintype.card σ := by
    rw [he,Nat.cast_mul,Nat.cast_sub F.pos,Nat.cast_one,sub_mul,one_mul,sub_add_cancel]
  refine ⟨Duality.canonical (U := W) F N ht hp,fun k hk _ => ?_⟩
  rcases lt_or_gt_of_ne hk with e | e
  · exact Duality.vanish_below F N e
  exact Duality.vanish_above F N e

include N F hy h0 hc in
theorem Normalization.fixed : h.FixedGenerator D D := by
  obtain ⟨z,hz⟩ := (F.local_dual N).1
  refine ⟨z,hz,fun k => ?_⟩
  by_cases hn : z = 0
  · rw [hn,map_zero]
  obtain ⟨χ,hχ,htr⟩ := hz.character hn h0 h
  rw [hχ,hc χ (fun t ht => htr t (hy t ht)),one_smul]

include N F hy h0 hc hd in
theorem Normalization.comparison : PolynomialComparison h D :=
  polynomial_comparison h hd hy h0 hc N F (F.fixed h hy h0 hc N) (F.local_dual N).2

end
end CharTwo.Canonical.Ambient
