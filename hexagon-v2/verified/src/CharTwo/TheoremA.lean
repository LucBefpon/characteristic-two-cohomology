import CharTwo.BarGroupResolution
import CharTwo.ConeGrading
import CharTwo.GradedActions
import CharTwo.Gorenstein
import CharTwo.SmoothNormal
import CharTwo.TateSeparation

/-!
# Theorem A of the manuscript and the arbitrary-field corollary

This file specifies the targets without assuming a comparison, a choice of
orbit, any root data, or a presentation of the group by matrices. The
original rings, actions, comparison maps and all gradings are fixed before
the propositions are formed.

The assembly lemma separates the outstanding mathematical obligations
from the conclusions already forced by the constructions.
-/
namespace CharTwo
noncomputable section
open Symbol
set_option autoImplicit false

structure RingConclusion (K R : Type) [Field K] [CommRing R] [Algebra K R] : Prop where
  finite : Algebra.FiniteType K R
  domain : IsDomain R
  normal : IsIntegrallyClosed R
  gorenstein : Gorenstein R

namespace AffineGroup
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] {G : AffineGroup K A}

/-- A bijective morphism of rational algebras onto the first-kernel
invariants, with their induced coaction and the Lie-invariant description. -/
structure InvariantComparison (X : G.AlgebraAction B) (Y : G.AlgebraAction C)
    (f : B →ₐ[K] Y.firstInvariants) : Prop where
  bijective : Function.Bijective f
  lie : Y.firstInvariants = Y.lieInvariants
  rational : ∃ Z : G.AlgebraAction Y.firstInvariants,
    Z.Equivariant Y Y.firstInvariants.val ∧ X.Equivariant Z f

variable [CharP K 2] [Algebra.FiniteType K A]

theorem invariantComparison_of_bijective {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] Y.firstInvariants} (h : Function.Bijective f)
    (e : X.Equivariant Y (Y.firstInvariants.val.comp f)) : InvariantComparison X Y f := by
  have stable : ∀ u : G.Dual, ∀ z : Y.firstInvariants,
      Y.rep.action u z.val ∈ Y.firstInvariants.val.range := by
    intro u z
    obtain ⟨b, rfl⟩ := h.2 z
    exact ⟨f (X.rep.action u b), (AlgebraAction.Equivariant.on_rep e u b).symm⟩
  obtain ⟨Z, he⟩ := AlgebraAction.exists_of_injective Y Y.firstInvariants.val
    (fun _ _ h => Subtype.ext h) stable
  refine ⟨h, Y.first_eq_lie, Z, he, AlgebraAction.equivariant_action.mpr ?_⟩
  intro u b
  apply Subtype.ext
  exact (AlgebraAction.Equivariant.on_rep he u (f b)).symm.trans
    (AlgebraAction.Equivariant.on_rep e u b)

variable (G)

/-- Evaluation and symbols for a single group. The field and the group are
quantified in `TheoremA`. Both the formula on *every* representative and
the k-algebra equivalence are fields of `SymbolIso`. -/
structure TheoremAAt (s : G.Smooth) : Prop where
  cohomology : InvariantComparison G.cupAction (G.coneAction s) (G.evalHFirst s)
  tate : InvariantComparison G.tateAction (G.involutionAction s) (G.evalTFirst s)
  degree : ∀ x q, G.evalH x ∈ G.coneDegree q ↔ x ∈ G.Hq q
  graded_action : ∀ (q : ℕ) (x : G.H), x ∈ G.Hq q →
    ∀ u : G.Dual, G.cupAction.rep.action u x ∈ G.Hq q
  filtered_action : ∀ (q : ℕ) (x : G.T), x ∈ G.F q →
    ∀ u : G.Dual, G.tateAction.rep.action u x ∈ G.F q
  separated : (⨅ n, G.F n) = ⊥
  multiplicative : ∀ p q, G.F p * G.F q ≤ G.F (p+q)
  symbols : ∃ e : G.SymbolIso s,
    (∀ q x, e.equiv x ∈ G.Hq q ↔ x ∈ grade K G.F q) ∧
    ∃ X : G.AlgebraAction G.GrT, G.InducedGrAction X ∧ X.Equivariant G.cupAction e.equiv.toAlgHom
  cohomology_ring : RingConclusion K G.H
  tate_ring : RingConclusion K G.T
  cohomology_frobenius : Representation.FactorsFrobenius G.cupAction.rep
  tate_frobenius : Representation.FactorsFrobenius G.tateAction.rep

variable [Algebra.FiniteType K B] {J : AffineGroup K B} {G}

/-- These three commuting squares cover all homomorphisms, including
nonseparable morphisms and changes of central form. -/
structure NaturalComparisons (s : G.Smooth) (t : J.Smooth) (f : G.Hom J) : Prop where
  cohomology : ∀ x, G.evalHFirst s (f.pullH x) = f.pullNFirst s t (J.evalHFirst t x)
  tate : ∀ x, G.evalTFirst s (f.pullT x) = f.pullIFirst s t (J.evalTFirst t x)
  symbols : ∀ (e : G.SymbolIso s) (e' : J.SymbolIso t) x, e.equiv (f.pullGrT x) = f.pullH (e'.equiv x)

theorem naturalComparisons (s : G.Smooth) (t : J.Smooth) (f : G.Hom J) :
    NaturalComparisons s t f :=
  ⟨f.evalHFirst_natural s t, f.evalTFirst_natural s t, fun e e' => e.natural e' f⟩

/-- The remaining inputs to the single-group assembly. -/
structure AInputs (G : AffineGroup K A) (s : G.Smooth) : Prop where
  cohomology_surjects : Function.Surjective (G.evalHFirst s)
  tate_surjects : Function.Surjective (G.evalTFirst s)
  symbols : Nonempty (G.SymbolIso s)
  cohomology_domain : IsDomain G.H
  tate_domain : IsDomain G.T
  cohomology_normal : IsIntegrallyClosed G.H
  tate_normal : IsIntegrallyClosed G.T
  cohomology_gorenstein : Gorenstein G.H
  tate_gorenstein : Gorenstein G.T

theorem AInputs.assemble {s : G.Smooth} (h : G.AInputs s) : G.TheoremAAt s := by
  let := h.cohomology_domain
  let := h.tate_domain
  obtain ⟨e⟩ := h.symbols
  refine ⟨?_, ?_, G.evalH_graded_iff (G.evalH_injective_iff.mpr inferInstance),
    fun _ _ => G.cup_graded s, fun _ _ => G.tate_filtered s, G.F_separated, G.F_mul,
    ⟨e, fun _ _ => e.graded, e.rational⟩,
    ⟨G.H_finiteType, h.cohomology_domain, h.cohomology_normal, h.cohomology_gorenstein⟩,
    ⟨G.T_finiteType, h.tate_domain, h.tate_normal, h.tate_gorenstein⟩,
    G.cup_factors s, G.tate_factors s⟩
  · exact invariantComparison_of_bijective
      ⟨(G.evalHFirst_injective s).mpr inferInstance, h.cohomology_surjects⟩ (G.evalH_rational s)
  · exact invariantComparison_of_bijective
      ⟨(G.evalTFirst_injective s).mpr inferInstance, h.tate_surjects⟩ (G.evalT_rational s)

end AffineGroup

/-- Full scope over one field. No assumptions on isogeny type or root system. -/
structure TheoremAOver (K : Type) [Field K] [CharP K 2] : Prop where
  at_group : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive), G.TheoremAAt h.smooth
  natural : ∀ {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}
    (h : G.Reductive) (h' : J.Reductive) (f : G.Hom J), AffineGroup.NaturalComparisons h.smooth h'.smooth f

/-- Theorem A, `introduction.tex`, Evaluation and symbols. -/
def TheoremA : Prop := ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K], TheoremAOver K

/-- Corollary on arbitrary fields, `orbits.tex`, cor:field. -/
def TheoremAFields : Prop := ∀ (K : Type) [Field K] [CharP K 2], TheoremAOver K

theorem TheoremAOver.of_inputs {K : Type} [Field K] [CharP K 2]
    (build : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A) (h : G.Reductive), G.AInputs h.smooth) : TheoremAOver K :=
  ⟨fun G h => (build G h).assemble, fun h h' f => AffineGroup.naturalComparisons h.smooth h'.smooth f⟩

theorem TheoremAFields.closed (h : TheoremAFields) : TheoremA := fun K _ _ _ => h K

end
end CharTwo
