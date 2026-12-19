import CharTwo

/-!
# Statement regression check against introduction.tex and cor:field

This is a separate client of the integrated library. Its input hypotheses
are written out here, independently of the assembly lemmas. The maps are
algebra equivalences with displayed formulas, and no morphism, ring
property, opposite Borel or indexing datum is an extra existence axiom.
The declaration and axiom transcripts are saved with each replay.
-/
namespace Article
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CharTwo CharTwo.AffineGroup CharTwo.Symbol Frontier.Tate CharTwo.Canonical
open scoped TensorProduct

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {J : AffineGroup K B}

/-- The two clauses about the algebras themselves. -/
def ringProperties (K R : Type) [Field K] [CommRing R] [Algebra K R] : Prop :=
  Algebra.FiniteType K R ∧ IsDomain R ∧ IsIntegrallyClosed R ∧
    IsNoetherianRing R ∧ ∃ n : ℕ, InjDimLE R n R

def factors (G : AffineGroup K A) {R : Type} [CommRing R] [Algebra K R]
    (X : G.AlgebraAction R) : Prop :=
  ∃! Y : G.frobeniusTwist.AlgebraAction R, X.Over Y G.relativeFrobenius (AlgHom.id K R)

/-- Theorem A at G, with H defined by injective self-extensions. -/
def evaluation (G : AffineGroup K A) (s : G.Smooth) : Prop :=
  (G.coneAction s).firstInvariants = (G.coneAction s).lieInvariants ∧
  (G.involutionAction s).firstInvariants = (G.involutionAction s).lieInvariants ∧
  (∃ (c : G.FirstExt ≃ₐ[K] (G.coneAction s).firstInvariants)
     (t : G.T ≃ₐ[K] (G.involutionAction s).firstInvariants)
     (b : G.GrT ≃ₐ[K] G.FirstExt)
     (C : G.AlgebraAction (G.coneAction s).firstInvariants)
     (T : G.AlgebraAction (G.involutionAction s).firstInvariants)
     (Y : G.AlgebraAction G.GrT),
    C.Equivariant (G.coneAction s) (G.coneAction s).firstInvariants.val ∧
    T.Equivariant (G.involutionAction s) (G.involutionAction s).firstInvariants.val ∧
    G.InducedGrAction Y ∧ RationalIso G.extAction C c ∧ RationalIso G.tateAction T t ∧
    RationalIso Y G.extAction b ∧
    (∀ z : G.polyD.cycles,
      (c (G.extComparison.symm (G.polyD.cls z))).val = G.polyD.restrict z.val) ∧
    (∀ a : fixedRing G.σ.toRingHom,
      (t (Symbol.cls G.σ.toRingHom a)).val = Inversion.restrict G.σ a.val) ∧
    (∀ q (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
      G.extComparison (b (G.fixedSymbol a ha)) = G.polyD.cls (G.initialCycle s a ha)) ∧
    (∀ q x, (c x).val ∈ G.coneDegree q ↔ x ∈ G.FirstExtq q) ∧
    (∀ q x, b x ∈ G.FirstExtq q ↔ x ∈ grade K G.F q)) ∧
  (∀ j x, x ∈ G.orderAt j ↔ ∃ a : fixedRing G.σ.toRingHom,
      a.val ∈ G.m ^ j.toNat ∧ Symbol.cls G.σ.toRingHom a = x) ∧
  (∀ j : ℤ, j ≤ 0 → G.orderAt j = ⊤) ∧ (⨅ j, G.orderAt j) = ⊥ ∧
  (∀ i j, G.orderAt i * G.orderAt j ≤ G.orderAt (i+j)) ∧
  (∀ j x, x ∈ G.orderAt j → ∀ u, G.tateAction.rep.action u x ∈ G.orderAt j) ∧
  ringProperties K G.FirstExt ∧ ringProperties K G.T ∧
  factors G G.extAction ∧ factors G G.tateAction

theorem A_fields (h : G.Reductive) : evaluation G h.smooth := by
  have a := verifiedStatements.main.evaluation.comparison K G h
  obtain ⟨e,_,_⟩ := a.maps
  have he := a.properties e
  obtain ⟨C,hC,ec⟩ := he.cup_rational
  obtain ⟨T,hT,et⟩ := he.tate_rational
  obtain ⟨Y,hY,eb⟩ := he.symbol_rational
  have f := a.filtration
  have c := a.cohomology_ring.toRingConclusion
  have t := a.tate_ring.toRingConclusion
  exact ⟨he.cone_lie,he.involution_lie,
    ⟨e.cup,e.tate,e.symbol,C,T,Y,hC,hT,hY,ec,et,eb,e.cycle,e.fixed,e.initial,
      he.cup_graded,he.symbol_graded⟩,
    f.representative,f.nonpositive,f.separated,f.product,f.stable,
    ⟨c.finite,c.domain,c.normal,c.gorenstein⟩,⟨t.finite,t.domain,t.normal,t.gorenstein⟩,
    a.actions.ext_factor,a.actions.tate_factor⟩

theorem main_A : ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
    {R : Type} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (H : AffineGroup k R) (h : H.Reductive), evaluation H h.smooth :=
  fun _ _ _ _ _ _ _ _ _ h => A_fields h

/-- The formulas commute with every morphism, for every choice of maps
satisfying the three formulas. Existence and uniqueness are separate. -/
theorem natural (h : G.Reductive) (k : J.Reductive) (f : G.Hom J) :
    (∃! _ : G.DerivedMaps h.smooth, True) ∧ (∃! _ : J.DerivedMaps k.smooth, True) ∧
    ∀ (e : G.DerivedMaps h.smooth) (d : J.DerivedMaps k.smooth),
      (∀ x, e.cup (f.pullExt x) = f.pullNFirst h.smooth k.smooth (d.cup x)) ∧
      (∀ x, e.tate (f.pullT x) = f.pullIFirst h.smooth k.smooth (d.tate x)) ∧
      (∀ x, e.symbol (f.pullGrT x) = f.pullExt (d.symbol x)) := by
  have a := verifiedStatements.main.evaluation
  refine ⟨(a.comparison K G h).maps,(a.comparison K J k).maps,fun e d => ?_⟩
  have n := a.natural K h k f e d
  exact ⟨n.cup,n.tate,n.symbol⟩

/-- Smoothness and every conclusion of A follow from one geometric
group test, including over imperfect fields. -/
theorem intrinsic (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    (h : (G.extendField L).IntrinsicCriterion) : ∃ s : G.Smooth, evaluation G s :=
  ⟨_,A_fields ((G.reductive_iff_intrinsic_closure L).mpr h)⟩

variable [IsAlgClosed K] {F : G.Flag}

/-- The same assertion is used for the two inverse twists.
All test points, including those with nilpotent coefficients, occur
in the invariants, weight space, filtration and action tests. -/
def algebra (h : G.Reductive) (d : F.Data)
    {R : Type} [CommRing R] [Algebra K R] (X : G.AlgebraAction R) : Prop :=
  (∃ e : d.upperInvariants X ≃ₐ[K] AddMonoidAlgebra K d.Λ,
    ∀ (a : F.P) (x : d.upperInvariants X), x.val ∈ d.schemeWeight X.rep a ↔
      ∀ i : d.Λ, i.val ≠ a → (e x).coeff i = 0) ∧
  (∀ m, IsGreatest (d.belowHeight X.rep m) (d.W X.rep m)) ∧
  (∃ (e : d.GrW X ≃ₐ[K] d.Cartan) (Y : G.AlgebraAction (d.GrW X)) (Z : G.AlgebraAction d.Cartan),
    (d.heightFiltration X).Induced X Y ∧ d.Translates Z ∧ RationalIso Y Z e ∧
    ∀ m z, e z ∈ d.cartanPiece d.height m ↔ z ∈ (d.heightFiltration X).grade m) ∧
  ∃ J : d.GoodFiltration X, J.Rational (G.separating_of_smooth h.smooth)

theorem algebra_of_weights (h : G.Reductive) (d : F.Data)
    {R : Type} [CommRing R] [Algebra K R] (X : G.AlgebraAction R)
    (r : d.SchemeWeights h X) : algebra h d X := by
  obtain ⟨e⟩ := r.upper
  obtain ⟨f,Y,Z,i,t,u,_⟩ := r.height
  refine ⟨⟨e.equiv,?_⟩,d.W_greatest_scheme X.rep (G.separating_of_smooth h.smooth),
    ⟨f.equiv,Y,Z,i,t,rationalIso_of_equivariant u,f.height⟩,r.good⟩
  intro a x
  rw [d.schemeWeight_eq]
  exact (d.weight_test X.rep a x.val).trans (e.weight a x)

/-- Simultaneous gradings on one and the same equivariant map. -/
def placement (h : G.Reductive) (d : F.Data) : Prop :=
  let X := G.extUntwist h.smooth
  ∃ (e : d.GrW X ≃ₐ[K] d.Cartan) (Y : G.AlgebraAction (d.GrW X)) (Z : G.AlgebraAction d.Cartan),
    (d.heightFiltration X).Induced X Y ∧ d.Translates Z ∧ RationalIso Y Z e ∧
    (∀ m z, e z ∈ d.cartanPiece d.height m ↔ z ∈ (d.heightFiltration X).grade m) ∧
    ∀ (q : ℕ) z, e z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X (Untwist.sub (G.FirstExtq q)) z

/-- This is on the original algebra. Multiplication by the invariant
generator in degree D identifies H_i with the degree i+D component. -/
def canonical (G : AffineGroup K A) (D : ℕ) : Prop :=
  ∃ (w : Omega G.extGrading D D) (M : Module G.FirstExt (sections G.extGrading D))
    (_ : IsScalarTower K G.FirstExt (sections G.extGrading D))
    (e : G.FirstExt ≃ₗ[G.FirstExt] sections G.extGrading D)
    (Y : G.Representation (sections G.extGrading D)),
    Generates w ∧ SectionMultiplication M ∧
    (∀ x i, (e x).val (i+D) = omegaMul (G.extInternal.projection i x) w) ∧
    (e 1).val D = w ∧ (∀ j, j ≠ (D : ℤ) → (e 1).val j = 0) ∧
    (∀ g z j, (Y.onPoints g z).val j = G.extAction_graded.omegaAction D j g (z.val j)) ∧
    Y.coact (e 1) = e 1 ⊗ₜ[K] (1 : A) ∧
    Representation.TestMap G.extAction.rep Y (e.restrictScalars K).toLinearMap ∧
    Representation.TestMap Y G.extAction.rep (e.restrictScalars K).symm.toLinearMap

/-- Theorem B, with the cohomology algebra again taken to be self-Ext. -/
def weights (h : G.Reductive) (d : F.Data) : Prop :=
  ringKrullDim G.FirstExt = (d.N + d.r : ℕ) ∧ ringKrullDim G.T = (d.N + d.r : ℕ) ∧
  algebra h d (G.tateUntwist h.smooth) ∧ algebra h d (G.extUntwist h.smooth) ∧
  placement h d ∧
  (∀ i : d.Λ, (d.charDegree i : ℤ) = Lattice.pair i.val (∑ b ∈ d.cascade, d.coroot b)) ∧
  (∀ i : d.Λ, Module.Finite K (d.nabla i.val)) ∧
  (∀ q, Module.Finite K (Untwist.sub (G.FirstExtq q))) ∧
  Formal.sum (d.extChar h) id Formal.locallyFinite_id =
    Formal.sum (d.nablaChar h) d.charDegree (d.charDegree_finite h) ∧
  canonical G d.D

theorem main_B (h : G.Reductive) (d : F.Data) : weights h d := by
  have b := (verifiedStatements.main.weights.at_flag K G h F d).2
  have f := verifiedStatements.series K G h F d
  obtain ⟨e,Y,Z,hy,hz,r,_,he⟩ := b.cohomological
  exact ⟨b.ext_dimension,b.tate_dimension,algebra_of_weights h d _ b.tate,
    algebra_of_weights h d _ b.ext,⟨e.equiv,Y,Z,hy,hz,r,e.height,he⟩,
    f.exponent,b.character.finite_sections,b.character.finite_degree,f.ext_formula,
    (verifiedStatements.main.graded.all_flags K G h F d).2.2⟩

/-- Given precisely the maximal torus and the positive Borel, obtain
the opposite and verify the conclusions for *all* choices of indexing
data. The first conjunct supplies a pair even if none was given. -/
theorem at_pair (h : G.SchemeCriterion) :
    (∃ r, Nonempty (G.SchemePairs r)) ∧
    ∀ {r : ℕ} (f : G.SplitMap r) (hf : f.ClosedImmersion) (hm : f.Maximal)
      (U : G.SubgroupEquations) (hu : U.SchemeBorel), f.InSubgroup U →
      ∃! V : G.SubgroupEquations, ∃ (hv : V.SchemeBorel) (e : f.Opposite U V),
        let H := SplitMap.flag hf hm hu hv (e K)
        U.ideal ⊔ V.ideal = RingHom.ker f.pull.toRingHom ∧ Nonempty H.Data ∧
          ∀ d : H.Data, d.IndexConventions (G.reductive_iff_scheme.mpr h) ∧
            d.InputTests (G.reductive_iff_scheme.mpr h) f ∧
            weights (G.reductive_iff_scheme.mpr h) d := by
  obtain ⟨pairs,hp⟩ := verifiedStatements.pairs K G h
  refine ⟨pairs,?_⟩
  intro r f hf hm U hu ht
  obtain ⟨V,⟨hv,e,hs,hd,hb⟩,unique⟩ := hp f hf hm U hu ht
  have g := G.reductive_iff_scheme.mpr h
  refine ⟨V,⟨hv,e,hs,hd,fun d => ⟨(hb d).1,(hb d).2.1,main_B g d⟩⟩,?_⟩
  rintro W ⟨hw,ew,he,hdw,hw'⟩
  exact unique W ⟨hw,ew,he,hdw,fun d => ⟨(hw' d).1,(hw' d).2.1,
    (verifiedStatements.main.weights.at_flag K G g _ d).2⟩⟩

/-- Nonvacuity at the group, flag and induced-module levels. -/
theorem choices (h : G.Reductive) :
    Nonempty G.Flag ∧ ∀ H : G.Flag, Nonempty H.Data ∧ ∀ d : H.Data,
      weights h d ∧ ∀ a : H.P,
        d.RationalInduction h a (Hull.incl H.minus) (d.lowerCharacter h a) := by
  obtain ⟨hex,hd⟩ := verifiedStatements.main.weights.existence K G h
  exact ⟨hex,fun H => ⟨hd H,fun d => ⟨main_B h d,
    fun a => ((verifiedStatements.sections K G h H d).1 a).2⟩⟩⟩

end
end Article

#print Article.ringProperties
#print Article.factors
#print Article.evaluation
#check @Article.main_A
#check @Article.A_fields
#check @Article.natural
#check @Article.intrinsic
#print Article.algebra
#print Article.placement
#print Article.canonical
#print Article.weights
#check @Article.main_B
#check @Article.at_pair
#check @Article.choices
#print axioms Article.main_A
#print axioms Article.A_fields
#print axioms Article.natural
#print axioms Article.intrinsic
#print axioms Article.main_B
#print axioms Article.at_pair
#print axioms Article.choices

