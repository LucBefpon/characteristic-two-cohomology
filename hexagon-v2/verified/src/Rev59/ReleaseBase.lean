import CharTwo

/-!
# Revision-specific statement map — PUBLIC `v1.0.1` BASE LIBRARY (`CharTwo`)

Imports **exclusively** the base library `CharTwo` from `characteristic-two-cohomology` `v1.0.1`
(`fe7417b63474fbeb801fcc67e7f492a2a83713c7`, 1,985 base modules).
Separating `Rev59.ReleaseBase` from `Rev59.ReleaseOnly` mirrors `verification/README.md`'s
boundary between the base library and the 28 extension modules (`Extension`, `ExtensionA204`,
`Extension2C`), and keeps base typeclass synthesis fast and clean.
-/
namespace Rev59.Release
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CharTwo CharTwo.AffineGroup CharTwo.Symbol Frontier.Tate CharTwo.Canonical
open scoped TensorProduct

section BaseTheoremA

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {G : AffineGroup K A} {J : AffineGroup K B}

/-- Base ring properties as stated in `audit/Statements.lean` (omits strong `F`-regularity,
which is included directly in `EvaluationBase` via `FamilyFields.ArbitraryFieldSplitting` and
separately for `[IsAlgClosed K]` via `strongRings`). -/
def RingPropertiesBase (K R : Type) [Field K] [CommRing R] [Algebra K R] : Prop :=
  Algebra.FiniteType K R ∧ IsDomain R ∧ IsIntegrallyClosed R ∧
    IsNoetherianRing R ∧ ∃ n : ℕ, InjDimLE R n R

def ActionFactorsFrobenius (G : AffineGroup K A) {R : Type} [CommRing R] [Algebra K R]
    (X : G.AlgebraAction R) : Prop :=
  ∃! Y : G.frobeniusTwist.AlgebraAction R, X.Over Y G.relativeFrobenius (AlgHom.id K R)

/-- Theorem A base evaluation, symbols, filtration, ring properties, very strong `F`-regularity
(without `F`-finiteness), and Frobenius factoring over an ARBITRARY field of characteristic 2.
Note: identification of `F` with order at `1` on `k[I]` (`involutionMaximal^q`) is added in
`Rev59.Release.theoremA_core_arbitrary_field` via `Extension.IntrinsicOrder`. -/
def EvaluationBase (G : AffineGroup K A) (s : G.Smooth) : Prop :=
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
  (∀ i j, G.orderAt i * G.orderAt j ≤ G.orderAt (i + j)) ∧
  (∀ j x, x ∈ G.orderAt j → ∀ u, G.tateAction.rep.action u x ∈ G.orderAt j) ∧
  RingPropertiesBase K G.FirstExt ∧ RingPropertiesBase K G.T ∧
  FamilyFields.ArbitraryFieldSplitting G ∧
  ActionFactorsFrobenius G G.extAction ∧ ActionFactorsFrobenius G G.tateAction

/-- **Theorem A base package over an ARBITRARY field of characteristic 2** (`v1.0.1` base). -/
theorem theoremA_base_arbitrary_field (h : G.Reductive) : EvaluationBase G h.smooth := by
  have a := verifiedStatements.main.evaluation.comparison K G h
  obtain ⟨e, _, _⟩ := a.maps
  have he := a.properties e
  obtain ⟨C, hC, ec⟩ := he.cup_rational
  obtain ⟨T, hT, et⟩ := he.tate_rational
  obtain ⟨Y, hY, eb⟩ := he.symbol_rational
  have f := a.filtration
  have c := a.cohomology_ring.toRingConclusion
  have t := a.tate_ring.toRingConclusion
  exact ⟨he.cone_lie, he.involution_lie,
    ⟨e.cup, e.tate, e.symbol, C, T, Y, hC, hT, hY, ec, et, eb, e.cycle, e.fixed, e.initial,
      he.cup_graded, he.symbol_graded⟩,
    f.representative, f.nonpositive, f.separated, f.product, f.stable,
    ⟨c.finite, c.domain, c.normal, c.gorenstein⟩,
    ⟨t.finite, t.domain, t.normal, t.gorenstein⟩,
    FamilyFields.arbitraryFieldSplitting G h,
    a.actions.ext_factor, a.actions.tate_factor⟩

/-- **Theorem A strong `F`-regularity (with `F`-finiteness) over `[IsAlgClosed K]`** (`v1.0.1` base). -/
theorem theoremA_strong_F_regular_algClosed [IsAlgClosed K] (h : G.Reductive) :
    Singularities G.FirstExt ∧ Singularities G.T ∧ Singularities G.tateRees ∧
      ∀ P : PrimeSpectrum (Polynomial K), Singularities (Family.fiberAt G.tateRees P) :=
  strongRings K G h

/-- **Theorem A naturality of evaluation and symbol comparisons** (`v1.0.1` base). -/
theorem theoremA_natural (h : G.Reductive) (k : J.Reductive) (f : G.Hom J) :
    (∃! _ : G.DerivedMaps h.smooth, True) ∧ (∃! _ : J.DerivedMaps k.smooth, True) ∧
    ∀ (e : G.DerivedMaps h.smooth) (d : J.DerivedMaps k.smooth),
      (∀ x, e.cup (f.pullExt x) = f.pullNFirst h.smooth k.smooth (d.cup x)) ∧
      (∀ x, e.tate (f.pullT x) = f.pullIFirst h.smooth k.smooth (d.tate x)) ∧
      (∀ x, e.symbol (f.pullGrT x) = f.pullExt (d.symbol x)) := by
  have a := verifiedStatements.main.evaluation
  refine ⟨(a.comparison K G h).maps, (a.comparison K J k).maps, fun e d => ?_⟩
  have n := a.natural K h k f e d
  exact ⟨n.cup, n.tate, n.symbol⟩

/-- **Theorem 7.6 (`thm:relative`, strictness, extended Rees comparison, very strong `F`-regularity)**
over an ARBITRARY field of characteristic 2 (`v1.0.1` base). -/
theorem theorem7_6_relative_arbitrary_field (h : G.Reductive) :
    h.RelativeAt ∧ FamilyFields.ArbitraryFieldSplitting G :=
  ⟨CharTwo.relativeTheorem K G h, FamilyFields.arbitraryFieldSplitting G h⟩

end BaseTheoremA

section BaseTheoremB

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

def AlgebraPackage (h : G.Reductive) (d : F.Data)
    {R : Type} [CommRing R] [Algebra K R] (X : G.AlgebraAction R) : Prop :=
  (∃ e : d.upperInvariants X ≃ₐ[K] AddMonoidAlgebra K d.Λ,
    ∀ (a : F.P) (x : d.upperInvariants X), x.val ∈ d.schemeWeight X.rep a ↔
      ∀ i : d.Λ, i.val ≠ a → (e x).coeff i = 0) ∧
  (∀ m, IsGreatest (d.belowHeight X.rep m) (d.W X.rep m)) ∧
  (∃ (e : d.GrW X ≃ₐ[K] d.Cartan) (Y : G.AlgebraAction (d.GrW X)) (Z : G.AlgebraAction d.Cartan),
    (d.heightFiltration X).Induced X Y ∧ d.Translates Z ∧ RationalIso Y Z e ∧
    ∀ m z, e z ∈ d.cartanPiece d.height m ↔ z ∈ (d.heightFiltration X).grade m) ∧
  ∃ J : d.GoodFiltration X, J.Rational (G.separating_of_smooth h.smooth)

def PlacementPackage (h : G.Reductive) (d : F.Data) : Prop :=
  let X := G.extUntwist h.smooth
  ∃ (e : d.GrW X ≃ₐ[K] d.Cartan) (Y : G.AlgebraAction (d.GrW X)) (Z : G.AlgebraAction d.Cartan),
    (d.heightFiltration X).Induced X Y ∧ d.Translates Z ∧ RationalIso Y Z e ∧
    (∀ m z, e z ∈ d.cartanPiece d.height m ↔ z ∈ (d.heightFiltration X).grade m) ∧
    ∀ (q : ℕ) z, e z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X (Untwist.sub (G.FirstExtq q)) z

def CanonicalPackage (G : AffineGroup K A) (D : ℕ) : Prop :=
  ∃ (w : Omega G.extGrading D D) (M : Module G.FirstExt (sections G.extGrading D))
    (_ : IsScalarTower K G.FirstExt (sections G.extGrading D))
    (e : G.FirstExt ≃ₗ[G.FirstExt] sections G.extGrading D)
    (Y : G.Representation (sections G.extGrading D)),
    Generates w ∧ SectionMultiplication M ∧
    (∀ x i, (e x).val (i + D) = omegaMul (G.extInternal.projection i x) w) ∧
    (e 1).val D = w ∧ (∀ j, j ≠ (D : ℤ) → (e 1).val j = 0) ∧
    (∀ g z j, (Y.onPoints g z).val j = G.extAction_graded.omegaAction D j g (z.val j)) ∧
    Y.coact (e 1) = e 1 ⊗ₜ[K] (1 : A) ∧
    Representation.TestMap G.extAction.rep Y (e.restrictScalars K).toLinearMap ∧
    Representation.TestMap Y G.extAction.rep (e.restrictScalars K).symm.toLinearMap

def WeightsPackage (h : G.Reductive) (d : F.Data) : Prop :=
  ringKrullDim G.FirstExt = (d.N + d.r : ℕ) ∧ ringKrullDim G.T = (d.N + d.r : ℕ) ∧
  AlgebraPackage h d (G.tateUntwist h.smooth) ∧ AlgebraPackage h d (G.extUntwist h.smooth) ∧
  PlacementPackage h d ∧
  (∀ i : d.Λ, (d.charDegree i : ℤ) = Lattice.pair i.val (∑ b ∈ d.cascade, d.coroot b)) ∧
  (∀ i : d.Λ, Module.Finite K (d.nabla i.val)) ∧
  (∀ q, Module.Finite K (Untwist.sub (G.FirstExtq q))) ∧
  Formal.sum (d.extChar h) id Formal.locallyFinite_id =
    Formal.sum (d.nablaChar h) d.charDegree (d.charDegree_finite h) ∧
  CanonicalPackage G d.D

private theorem algebraPackage_of_weights (h : G.Reductive) (d : F.Data)
    {R : Type} [CommRing R] [Algebra K R] (X : G.AlgebraAction R)
    (r : d.SchemeWeights h X) : AlgebraPackage h d X := by
  obtain ⟨e⟩ := r.upper
  obtain ⟨f, Y, Z, i, t, u, _⟩ := r.height
  refine ⟨⟨e.equiv, ?_⟩, d.W_greatest_scheme X.rep (G.separating_of_smooth h.smooth),
    ⟨f.equiv, Y, Z, i, t, rationalIso_of_equivariant u, f.height⟩, r.good⟩
  intro a x
  rw [d.schemeWeight_eq]
  exact (d.weight_test X.rep a x.val).trans (e.weight a x)

/-- **Theorem B (all clauses EXCEPT the good Levi kernel clause)** (`v1.0.1` base over `[IsAlgClosed K]`).
The good `L`-filtration on `ker(res)` (manuscript L319–320) is absent from `v1.0.1` and is proved
in `Rev59.Overlay.theoremB_levi_good_kernel_of_good` conditional only on `LeviGoodRestriction`. -/
theorem theoremB_core_algClosed (h : G.Reductive) (d : F.Data) : WeightsPackage h d := by
  have b := (verifiedStatements.main.weights.at_flag K G h F d).2
  have f := verifiedStatements.series K G h F d
  obtain ⟨e, Y, Z, hy, hz, r, _, he⟩ := b.cohomological
  exact ⟨b.ext_dimension, b.tate_dimension,
    algebraPackage_of_weights h d _ b.tate,
    algebraPackage_of_weights h d _ b.ext,
    ⟨e.equiv, Y, Z, hy, hz, r, e.height, he⟩,
    f.exponent, b.character.finite_sections, b.character.finite_degree, f.ext_formula,
    (verifiedStatements.main.graded.all_flags K G h F d).2.2⟩

end BaseTheoremB

end
end Rev59.Release
