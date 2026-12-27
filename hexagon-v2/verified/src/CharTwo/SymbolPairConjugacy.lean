import CharTwo.SymbolPairData
import CharTwo.VertexTorusAdjust

/-!
# Simultaneous conjugacy of a maximal torus and a positive Borel

First match the Borels. Both tori now lie in the same connected Borel,
so a second conjugation in this Borel matches the tori and preserves
the Borel. Uniqueness of the opposite then matches the negative Borels.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

/-- Conditions on the pair in the manuscript. No condition on the
opposite Borel, chart, root data or indexing set is required. -/
structure Preserves (F : G.Flag) (J : H.Flag) : Prop where
  torus : ∀ x, x ∈ F.T.τ.range ↔ i.hom.point x ∈ J.T.τ.range
  positive : ∀ x, x ∈ F.plus ↔ i.hom.point x ∈ J.plus

/-- The integral character comparison is contravariant in the isomorphism. -/
structure Alignment (F : G.Flag) (J : H.Flag) where
  chart : J.ChartChange (i.moveFlag F)

variable {i} {F : G.Flag} {J : H.Flag}

namespace Alignment

variable (c : i.Alignment F J)

abbrev e : J.P ≃ₗ[ℤ] F.P := c.chart.e

theorem unique [Infinite K] (b : i.Alignment F J) : c = b := by
  have := c.chart.unique b.chart
  cases c
  cases b
  exact congrArg Alignment.mk this

theorem pull (t : TorusPoints K F.rank) :
    i.hom.point (F.T.τ t) = J.T.τ (pullPoints K c.e.toLinearMap t) := c.chart.pull t

theorem push (u : TorusPoints K J.rank) :
    J.T.τ u = i.hom.point (F.T.τ (pullPoints K c.e.symm.toLinearMap u)) := c.chart.push u

include c

theorem torus (x : G.Point K) : i.hom.point x ∈ J.T.τ.range ↔ x ∈ F.T.τ.range := by
  rw [c.chart.torus,i.move_range]

theorem positive (x : G.Point K) : i.hom.point x ∈ J.plus ↔ x ∈ F.plus := by
  rw [c.chart.positive,i.move_plus]

theorem negative (x : G.Point K) : i.hom.point x ∈ J.minus ↔ x ∈ F.minus := by
  rw [c.chart.negative,i.move_minus]

theorem preserves : i.Preserves F J :=
  ⟨fun x => (c.torus x).symm,fun x => (c.positive x).symm⟩

end Alignment

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]

theorem Preserves.align (h : i.Preserves F J) (red : H.Reductive) :
    Nonempty (i.Alignment F J) := by
  have tor : J.T.τ.range = (i.moveFlag F).T.τ.range := by
    ext y
    rw [← i.hom_point y,i.move_range,← h.torus]
  have pos : J.plus = (i.moveFlag F).plus := by
    ext y
    rw [← i.hom_point y,i.move_plus,← h.positive]
  obtain ⟨a⟩ := Flag.ChartChange.exists_of_subgroups (F := J) (E := i.moveFlag F) red tor pos
  exact ⟨⟨a⟩⟩

theorem simultaneous (red : H.Reductive) (E J : H.Flag) :
    ∃ g : H.Point K, (inner g).Preserves E J := by
  let := red.domain
  obtain ⟨g,hg⟩ := E.positive.conjugate J.positive
  have hle := E.T.moved_le g (H := J.plus) fun x hx => (hg x).mp (E.torus_plus hx)
  obtain ⟨h,hh,ht⟩ := (Torus.maximalIn (Torus.moved_maximal E.maximal g) hle).conjugacy
    (Torus.maximalIn J.maximal J.torus_plus) red.smooth J.positive.1.1 J.positive.1.2.1
  have hn : h ∈ Subgroup.normalizer (J.plus : Set (H.Point K)) := Subgroup.le_normalizer hh
  refine ⟨g*h,fun x => ?_,fun x => ?_⟩
  · change _ ↔ (conjugate _).point _ ∈ _
    rw [E.T.moved_mem g,ht,conjugate_at,mul_inv_rev]
    simp only [mul_assoc]
  · change _ ↔ (conjugate _).point _ ∈ _
    rw [hg,Subgroup.mem_normalizer_iff''.mp hn _,conjugate_at,mul_inv_rev]
    simp only [mul_assoc]

theorem inner_alignment (red : H.Reductive) (E J : H.Flag) :
    ∃ g : H.Point K, Nonempty ((inner g).Alignment E J) := by
  obtain ⟨g,h⟩ := simultaneous red E J
  exact ⟨g,h.align red⟩

variable (i)

theorem adjust (red : H.Reductive) (F : G.Flag) (J : H.Flag) :
    ∃ g : H.Point K, Nonempty ((i.thenIso (inner g)).Alignment F J) := by
  obtain ⟨g,h⟩ := simultaneous red (i.moveFlag F) J
  have e : (i.thenIso (inner g)).Preserves F J :=
    ⟨fun x => (i.move_range F x).symm.trans (h.torus _),
      fun x => (i.move_plus F x).symm.trans (h.positive _)⟩
  exact ⟨g,e.align red⟩

end
end CharTwo.AffineGroup.Isomorphism
