import CharTwo.SymbolPairInputs
import CharTwo.SymbolPairActions
import CharTwo.SymbolPairCharacters

/-!
# Independence of the indexing and the characters in Theorem B

A positive-pair preserving isomorphism acts by pullback on characters.
An arbitrary isomorphism can first be adjusted by an inner automorphism
of the target. The resulting identification is independent of this choice.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

namespace Alignment

variable {i} {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (b : F.Data) (d : J.Data) (s : G.Reductive) (t : H.Reductive)

include c in
omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem rank : F.rank = J.rank := by
  simpa only [Flag.P,Lattice,Module.finrank_pi,Fintype.card_fin] using c.e.finrank_eq.symm

/-- The common numerical data and the two sides of the character formula.
The maps themselves are defined without a choice of decomposition of a
filtered module. -/
structure Comparison : Prop where
  rank : F.rank = J.rank
  roots : d.roots.image c.e = b.roots
  simple : (Flag.Data.simpleRoots (F := J) d.roots).image c.e =
    Flag.Data.simpleRoots (F := F) b.roots
  coroot : ∀ a ∈ d.roots, b.coroot (c.e a) = c.co (d.coroot a)
  longest : ∀ a, b.w₀ (c.e a) = c.e (d.w₀ a)
  dominant : ∀ a, b.Dominant (c.e a) ↔ d.Dominant a
  gamma : ∀ a, c.e a ∈ b.Γ ↔ a ∈ d.Γ
  lambda : ∀ a, c.e a ∈ b.Λ ↔ a ∈ d.Λ
  cascade : d.cascade.image c.e = b.cascade
  η : b.η = c.co d.η
  twiceRho : b.twiceRho = c.co d.twiceRho
  height : ∀ a, b.height (c.e a) = d.height a
  degree : ∀ a, b.degree (c.e a) = d.degree a
  dimension : b.N = d.N ∧ b.r = d.r ∧ b.D = d.D
  ext : ∀ q, c.characterRing (d.extChar t q) = b.extChar s q
  cup : ∀ q, c.characterRing (d.cupChar t q) = b.cupChar s q
  sections : ∀ l, c.characterRing (d.nablaChar t l) = b.nablaChar s (c.lambdaEquiv b d t l)
  ext_series : c.series (Formal.sum (d.extChar t) id Formal.locallyFinite_id) =
    Formal.sum (b.extChar s) id Formal.locallyFinite_id
  section_series : c.series (Formal.sum (d.nablaChar t) d.charDegree (d.charDegree_finite t)) =
    Formal.sum (b.nablaChar s) b.charDegree (b.charDegree_finite s)

theorem comparison : c.Comparison b d s t :=
  ⟨c.rank,c.roots b d,c.simpleRoots b d,fun _ ha => c.coroot b d ha,c.longest b d t,
    c.dominant b d,c.gamma b d t,c.lambda b d t,c.cascade b d t,c.η b d t,c.twiceRho b d,
    c.height b d,c.degree b d t,⟨c.N b d,c.r b d t,c.D b d t⟩,c.ext_character b d s t,
    c.cup_character b d s t,c.section_character b d s t,c.ext_series b d s t,c.section_series b d s t⟩

end Alignment

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (s : G.Reductive) (t : H.Reductive)
    {r l : ℕ} (p : G.SchemePairs r) (q : H.SchemePairs l)

/-- The result for two arbitrary scheme inputs, including the full
statement of Theorem B on each side and the reindexed character identity. -/
theorem compare_pairs :
    let F := p.flag s
    let J := q.flag t
    let c := i.matching t F J
    p.Transport s q t (i.adjusted t F J) ∧ Nonempty F.Data ∧ Nonempty J.Data ∧
      ∀ (b : F.Data) (d : J.Data),
        b.WeightsAndDegrees s ∧ d.WeightsAndDegrees t ∧ c.Comparison b d s t :=
  ⟨p.adjusted_transport s q t i,p.has_data s,q.has_data t,
    fun b d => ⟨b.weights_and_degrees s,d.weights_and_degrees t,
      (i.matching t _ _).comparison b d s t⟩⟩

/-- If the original presentation change carries the prescribed subgroups
to one another, pull back by this very morphism, without an adjustment. -/
theorem compare_preserved (h : i.Preserves (p.flag s) (q.flag t)) :
    p.Transport s q t i ∧ ∃ c : i.Alignment (p.flag s) (q.flag t),
      i.pullWeights t (p.flag s) (q.flag t) = c.e ∧
      ∀ (b : (p.flag s).Data) (d : (q.flag t).Data), c.Comparison b d s t := by
  obtain ⟨c⟩ := h.align t
  exact ⟨p.transport s q t c,c,i.pullWeights_direct t _ _ c,fun b d => c.comparison b d s t⟩

end
end CharTwo.AffineGroup.Isomorphism
