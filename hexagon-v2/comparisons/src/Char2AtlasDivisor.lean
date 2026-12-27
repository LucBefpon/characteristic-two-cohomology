import Char2AtlasAction

/-! The topological codimension-one condition gives the exact release
divisor condition on every chart meeting the divisor. -/
namespace Char2Atlas
open TopologicalSpace PrimeSpectrum
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (Divisor)
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {T : ι → Subalgebra K E} {Z : Set Y}

/-- An irreducible proper closed subset with no intermediate irreducible
closed subset between it and the ambient irreducible space. -/
structure PrimeDivisor (Z : Set Y) : Prop where
  closed : IsClosed Z
  irreducible : IsIrreducible Z
  proper : Z ≠ Set.univ
  maximal : ∀ W : Set Y, IsClosed W → IsIrreducible W → Z ⊆ W → W ≠ Set.univ → W ⊆ Z

namespace Affine
variable {B : Subalgebra K E} (c : Affine L B)

theorem prime (h : IsIrreducible Z) (hne : (Z ∩ c.domain).Nonempty) :
    (c.idealOf Z).IsPrime :=
  isIrreducible_iff_vanishingIdeal_isPrime.mp (h.preimage c.emb hne)

theorem specialization (p q : PrimeSpectrum B) :
    c.pt p ∈ closure ({c.pt q} : Set Y) ↔ q.asIdeal ≤ p.asIdeal := by
  have h := c.emb.isEmbedding.closure_eq_preimage_closure_image ({q} : Set (PrimeSpectrum B))
  rw [Set.image_singleton] at h
  change p ∈ c.pt ⁻¹' closure ({c.pt q} : Set Y) ↔ _
  rw [← h, ← le_iff_mem_closure]
  rfl

theorem proper_ideal_ne_bot [PreirreducibleSpace Y] (hc : IsClosed Z) (hne : Z ≠ Set.univ) :
    c.idealOf Z ≠ ⊥ := by
  have hn : Zᶜ.Nonempty := Set.nonempty_compl.mpr hne
  have hg := c.generic_in (V := ⟨Zᶜ, hc.isOpen_compl⟩) hn
  intro h
  exact hg ((c.locus hc ⊥).mpr (h ▸ bot_le))

theorem divisor [PreirreducibleSpace Y] (h : PrimeDivisor Z) (hne : (Z ∩ c.domain).Nonempty) :
    Divisor (c.idealOf Z) := by
  refine ⟨c.prime h.irreducible hne, c.proper_ideal_ne_bot h.closed h.proper, ?_⟩
  intro Q hQ hneQ hle
  let q : PrimeSpectrum B := ⟨Q, hQ⟩
  let W := closure ({c.pt q} : Set Y)
  have hW : W ≠ Set.univ := by
    intro he
    have hg : c.pt ⊥ ∈ W := he.symm ▸ Set.mem_univ _
    exact hneQ (bot_unique ((c.specialization ⊥ q).mp hg))
  have hZW : Z ⊆ W := by
    refine (subset_closure_inter_of_isPreirreducible_of_isOpen
      h.irreducible.2 c.domain.isOpen hne).trans (closure_minimal ?_ isClosed_closure)
    rintro y ⟨hy, p, rfl⟩
    exact (c.specialization p q).mpr (hle.trans ((c.locus h.closed p).mp hy))
  have hq := h.maximal W isClosed_closure (isIrreducible_iff_closure.mpr
    isIrreducible_singleton) hZW hW (subset_closure (Set.mem_singleton (c.pt q)))
  exact (c.locus h.closed q).mp hq

end Affine

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

namespace Action
variable (α : Action X L)

theorem invariant_mono {H H' : Subgroup (G.Point K)} (h : α.Invariant H Z)
    (hle : H' ≤ H) : α.Invariant H' Z :=
  fun g hg => h g (hle hg)

theorem tested_divisor [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (d : F.Data)
    [∀ y, IsLocalRing (L y)] [PreirreducibleSpace Y]
    [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}
    (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (hZ : PrimeDivisor Z) (h : α.Invariant F.plus Z) : Tested d X c Z := by
  intro y hy
  obtain ⟨i, hi⟩ := cover y
  have he := (c i).locus hZ.closed
  have ht : F.T.τ.range ≤ F.plus := by rw [← F.opposite]; exact inf_le_left
  have hu : F.T.rising d.twiceRho ≤ F.plus := by
    rw [(d.halves red).1]
    exact F.T.rising_half _
  exact ⟨i, hi, (c i).idealOf Z, .inr ⟨(c i).divisor hZ ⟨y, hy, hi⟩,
    α.stable_on_chart sep cover (α.invariant_mono h ht) i _ he,
    α.stable_on_chart sep cover (α.invariant_mono h hu) i _ he⟩, he⟩

end Action
end
end Char2Atlas
