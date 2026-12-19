import CharTwo.SymbolPairScheme
import CharTwo.SymbolPairCoherence

/-!
# Simultaneous conjugacy for the original inputs to Theorem B

The pairs need not come with an opposite, any identification of the
ranks, or a choice of indexing data. The same conjugating element
works over every test algebra.
-/
namespace CharTwo.AffineGroup.SchemePairs
noncomputable section
set_option autoImplicit false
open Isomorphism
variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B} {r l : ℕ}
    (p : G.SchemePairs r) (s : G.Reductive) (q : H.SchemePairs l) (t : H.Reductive)

include s in
/-- The scheme opposite is unique, including among presentations of
the Borel by arbitrary systems of equations. -/
theorem opposite_unique :
    ∃! V : G.SubgroupEquations, V.SchemeBorel ∧ p.val.1.Opposite p.val.2 V :=
  SplitMap.existsUnique_opposite p.property.1 p.property.2.1 s p.property.2.2.1 p.property.2.2.2

def opposite : G.SubgroupEquations := (p.opposite_unique s).exists.choose

theorem opposite_spec :
    (p.opposite s).SchemeBorel ∧ p.val.1.Opposite p.val.2 (p.opposite s) :=
  (p.opposite_unique s).exists.choose_spec

abbrev flag : G.Flag :=
  SplitMap.flag p.property.1 p.property.2.1 p.property.2.2.1 (p.opposite_spec s).1
    ((p.opposite_spec s).2 K)

theorem flag_torus : (p.flag s).T.splitMap = p.val.1 := p.property.1.recover

theorem has_data : Nonempty (p.flag s).Data := (p.flag s).data_exists s

theorem weights (d : (p.flag s).Data) :
    d.IndexConventions s ∧ d.InputTests s p.val.1 ∧ d.WeightsAndDegrees s :=
  ⟨d.index_conventions s,d.input_tests s (p.flag_torus s),d.weights_and_degrees s⟩

variable {i : G.Isomorphism H}

structure Transport (p : G.SchemePairs r) (s : G.Reductive) (q : H.SchemePairs l)
    (t : H.Reductive) (i : G.Isomorphism H) : Prop where
  torus : ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R),
    i.hom.point x ∈ (q.val.1.hom R).range ↔ x ∈ (p.val.1.hom R).range
  positive : ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R),
    i.hom.point x ∈ q.val.2.points R ↔ x ∈ p.val.2.points R
  negative : ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R),
    i.hom.point x ∈ (q.opposite t).points R ↔ x ∈ (p.opposite s).points R

theorem transport (c : i.Alignment (p.flag s) (q.flag t)) : p.Transport s q t i := by
  refine ⟨fun R _ _ x => ?_,fun R _ _ x => ?_,fun R _ _ x => ?_⟩
  · rw [← p.flag_torus s,← q.flag_torus t]
    exact c.test_torus_range x
  · let := p.property.2.2.1.1.1
    let := q.property.2.2.1.1.1
    rw [p.val.2.points_eq_hull R,q.val.2.points_eq_hull R]
    exact i.hull_range c.positive x
  · let := (p.opposite_spec s).1.1.1
    let := (q.opposite_spec t).1.1.1
    rw [(p.opposite s).points_eq_hull R,(q.opposite t).points_eq_hull R]
    exact i.hull_range c.negative x

theorem transport_iff : p.Transport s q t i ↔ i.Preserves (p.flag s) (q.flag t) := by
  constructor
  · exact fun h => ⟨fun x => (h.torus K x).symm,fun x => (h.positive K x).symm⟩
  intro h
  obtain ⟨c⟩ := h.align t
  exact p.transport s q t c

theorem transport_chart (c : i.Alignment (p.flag s) (q.flag t))
    (R : Type) [CommRing R] [Algebra K R] (v : Fin r → Rˣ) :
    q.val.1.hom R (c.torusChange R v) = i.hom.point (p.val.1.hom R v) := by
  rw [← p.flag_torus s,← q.flag_torus t]
  exact c.test_torus v

theorem conjugacy (q : G.SchemePairs l) :
    ∃ g : G.Point K, p.Transport s q s (inner g) := by
  obtain ⟨g,⟨c⟩⟩ := inner_alignment s (p.flag s) (q.flag s)
  exact ⟨g,p.transport s q s c⟩

theorem adjusted_transport (i : G.Isomorphism H) :
    p.Transport s q t (i.adjusted t (p.flag s) (q.flag t)) :=
  p.transport s q t (i.matching t _ _)

end
end CharTwo.AffineGroup.SchemePairs
