import CharTwo.DirectComparison

/-!
# Evaluation and symbols on the direct sum of order quotients

This version uses self-Ext for H and the external direct sum over
all integers for the associated graded ring. The three representative
formulas and the three naturality squares are in DirectComparison.
-/
namespace CharTwo.Direct
noncomputable section
open AffineGroup Symbol Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}

/-- The equivalences are rational with the actions inherited from the
two coordinate algebras and the action on successive order quotients. -/
structure Equivariance {s : G.Smooth} (e : Maps G s) : Prop where
  cup : ∃ X : G.AlgebraAction (G.coneAction s).firstInvariants,
    X.Equivariant (G.coneAction s) (G.coneAction s).firstInvariants.val ∧
      RationalIso G.extAction X e.cup
  tate : ∃ X : G.AlgebraAction (G.involutionAction s).firstInvariants,
    X.Equivariant (G.involutionAction s) (G.involutionAction s).firstInvariants.val ∧
      RationalIso G.tateAction X e.tate
  symbol : ∃! X : G.AlgebraAction G.OrderSum, G.OrderInduced X ∧ RationalIso X G.extAction e.symbol ∧
    Representation.QuotientAction G.orderQuotient X.rep G.tateAction.rep G.orderSpace
      (fun i => (G.higherOrder i).mkQ)
  polynomial : ∀ q x, (e.cup x).val ∈ G.coneDegree q ↔ x ∈ G.FirstExtq q
  order : ∀ (q : ℕ) x, e.symbol x ∈ G.FirstExtq q ↔ x ∈ G.orderSummand q

/-- All group hypotheses belong outside this statement. -/
structure AAt (G : AffineGroup K A) (s : G.Smooth) : Prop where
  maps : ∃! _ : Maps G s, True
  comparison : ∀ e : Maps G s, Equivariance e
  cone : (G.coneAction s).firstInvariants = (G.coneAction s).lieInvariants
  involutions : (G.involutionAction s).firstInvariants = (G.involutionAction s).lieInvariants
  representative : ∀ j x, x ∈ G.orderAt j ↔ ∃ a : fixedRing G.σ.toRingHom,
    a.val ∈ G.m ^ j.toNat ∧ Symbol.cls G.σ.toRingHom a = x
  nonpositive : ∀ j : ℤ, j ≤ 0 → G.orderAt j = ⊤
  separated : (⨅ j, G.orderAt j) = ⊥
  product : ∀ i j, G.orderAt i * G.orderAt j ≤ G.orderAt (i+j)
  cohomology_ring : NormalGorensteinDomain K G.FirstExt
  tate_ring : NormalGorensteinDomain K G.T
  ext_frobenius : ∃! X : G.frobeniusTwist.AlgebraAction G.FirstExt,
    G.extAction.Over X G.relativeFrobenius (AlgHom.id K G.FirstExt)
  tate_frobenius : ∃! X : G.frobeniusTwist.AlgebraAction G.T,
    G.tateAction.Over X G.relativeFrobenius (AlgHom.id K G.T)

theorem comparison (h : G.Reductive) : AAt G h.smooth := by
  have a := h.evaluation_and_symbols
  have r := a.properties h.maps
  have t := a.filtration
  refine ⟨⟨maps h,trivial,fun e _ => unique h e⟩,?_,r.cone_lie,r.involution_lie,
    t.representative,t.nonpositive,t.separated,t.product,a.cohomology_ring,a.tate_ring,
    a.actions.ext_factor,a.actions.tate_factor⟩
  intro e
  rw [unique h e]
  obtain ⟨b,hb,_⟩ := h.directOrder
  have he := h.orderSumSymbol_unique b hb.initial
  subst b
  exact ⟨r.cup_rational,r.tate_rational,hb.action,r.cup_graded,hb.degree⟩

structure AOver (K : Type) [Field K] [CharP K 2] : Prop where
  at_group : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive), AAt G h.smooth
  natural : ∀ {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}
    (h : G.Reductive) (k : J.Reductive) (f : G.Hom J)
    (e : Maps G h.smooth) (d : Maps J k.smooth), Natural f e d

/-- Evaluation and symbols in the article's original scope. -/
theorem theoremA (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] : AOver K :=
  ⟨fun _ => comparison, natural⟩

/-- The arbitrary-field corollary, separately. -/
theorem theoremAFields (K : Type) [Field K] [CharP K 2] : AOver K :=
  ⟨fun _ => comparison, natural⟩

end
end CharTwo.Direct

