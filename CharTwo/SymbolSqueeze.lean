import CharTwo.SymbolSectionCount

/-!
# From two-sided layers to the intrinsic comparison

The orbit injection, both rank estimates, and the compatibility of
the filtrations are derived here. There is no assumption about the
order filtration on the Tate ring, or about initial forms on a
kernel or a cokernel.
-/
namespace CharTwo
open Symbol
noncomputable section
set_option autoImplicit false

theorem Symbol.Layers.equal_rank {K A S : Type} [Field K] [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] {W : ℕ → Ideal A} [Filtration W] {f : Gr W →ₐ[K] S}
    (L : Layers K f) (sep : ∀ x, (∀ n, x ∈ W n) → x = 0) (inj : Function.Injective f)
    (n : ℕ) : Module.finrank K (L.target n) = Module.finrank K (L.source n) := by
  let := L.finiteSource n
  let := L.finiteTarget n
  obtain ⟨hf,hr⟩ := comap_range_bound f.toLinearMap inj (L.target n)
  refine Nat.le_antisymm (L.upper n) ?_
  have hs : f.toLinearMap.range ⊓ L.target n ≤ L.target n := inf_le_right
  exact (rank_bound sep (L.source n) ((L.target n).comap f.toLinearMap) (L.compatible n)).trans
    (hr.trans (Submodule.finrank_mono hs))

namespace AffineGroup.Arc
open Vertex

variable {K A Λ : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [IsDomain A] {G : AffineGroup K A} {c : G.Arc K}
  {W : Weights K (G.Point K) Λ} {r : Doubled W} {ht : c.tangent ≠ 0}
  [IsReduced ↥(Puncture G.polyD)]

/-- All the finite subspaces appearing in the two-sided comparison,
with no dimension or injectivity hypothesis. -/
def heightLayers (smooth : G.Smooth) (dom : Function.Injective c.orbit.coneVelocity)
    (perfect : ∀ x : K, ∃ z, z^2 = x) (b : TwoSided r) (h : b.At (c.specialize 1))
    (u : Upper c ht r) (sq : ∀ x, c.evSections ht x ∈ squares K A) :
    Layers K (c.orbit.sectionMap smooth dom) where
  source := b.source
  target := c.target ht u.d
  finiteSource n := (h.size perfect (c.specialize_inv 1) n).1
  finiteTarget n := (u.count dom b perfect sq n).1
  exhaust := c.target_exhaust ht u.d
  compatible := c.target_compatible ht u.d dom b smooth
  upper n := (u.count dom b perfect sq n).2.trans_eq (h.size perfect (c.specialize_inv 1) n).2.symm

theorem section_bijective (smooth : G.Smooth) (dom : Function.Injective c.orbit.coneVelocity)
    (perfect : ∀ x : K, ∃ z, z^2 = x) (b : TwoSided r) (h : b.At (c.specialize 1))
    (u : Upper c ht r) (sq : ∀ x, c.evSections ht x ∈ squares K A) :
    Function.Bijective (c.orbit.sectionMap smooth dom) := by
  obtain ⟨i,hi⟩ := c.coeff_nonzero ht
  exact c.orbit.lower_bijective smooth (c.orbit.threshold_detect dom) (h.orbit_injective perfect)
    hi (heightLayers smooth dom perfect b h u sq)

theorem target_size (smooth : G.Smooth) (dom : Function.Injective c.orbit.coneVelocity)
    (perfect : ∀ x : K, ∃ z, z^2 = x) (b : TwoSided r) (h : b.At (c.specialize 1))
    (u : Upper c ht r) (sq : ∀ x, c.evSections ht x ∈ squares K A) (n : ℕ) :
    Module.finrank K (c.target ht u.d n) =
      ∑ m ∈ Finset.range n, ∑ i, Module.finrank K (G.Induced W (r.half m i)) := by
  let L := heightLayers smooth dom perfect b h u sq
  exact (L.equal_rank (fun _ hx => c.orbit.separated (h.orbit_injective perfect) hx)
    (section_bijective smooth dom perfect b h u sq).1 n).trans (h.size perfect (c.specialize_inv 1) n).2

/-- The intrinsic symbol equivalence, constructed from the explicit
two-sided quotient decompositions and orbit conditions. -/
def symbolIsoOfTower (smooth : G.Smooth) (dom : Function.Injective c.orbit.coneVelocity)
    (perfect : ∀ x : K, ∃ z, z^2 = x) (b : TwoSided r) (h : b.At (c.specialize 1))
    (u : Upper c ht r) (sq : ∀ x, c.evSections ht x ∈ squares K A)
    (high : SectionHigh G.polyD) : G.SymbolIso smooth :=
  c.orbit.symbolIso smooth dom (h.orbit_injective perfect)
    (Classical.choose_spec (c.coeff_nonzero ht))
    (heightLayers smooth dom perfect b h u sq) high

end AffineGroup.Arc
end
end CharTwo
