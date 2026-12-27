import Applications
import EveCommonTransport

/-! One simultaneous choice for Lemma 8.1 and Theorem 8.6.
The group side at a dense involution is also compared with the Tate
presentation, using the actual composite from Tate through cup. -/
noncomputable section
namespace EveCommon
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen JointEight
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.ManuscriptEmbedding
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 190000

section Extensions
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {red : G.Reductive} {B : G.Flag} {d : B.Data} {X : G.AlgebraAction R}
    {j : R →ₐ[K] A} {C : R →+ R}

/-- The conclusion of JointEight.splitting_embedding with its source fixed. -/
def Extensions (m : SourceAndTargets red d X j C (splittingOnly X)) : Prop :=
  letI := m.choose
  let O := openSpec K (zariski (charts j))
  let ρ₀ := translatedOpen (FractionRing R) (onSource_spec m (FractionRing R)).choose
  FrobBridge.Canonical d ρ₀ (algebraMap K (O.obj ⊤)) (marked m) ∧
  ∀ (Y D : Type) [TopologicalSpace Y] [TopologicalSpace D] (P : LRS K Y) (M : LRS K D)
    [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]
    (b : Binary P (Spec K A) M) (a : LRS.Hom M P) (i : LRS.Hom O P)
    (aff : AffineOpens P), Separated P → i.IsOpenImmersion → TargetBridge.Equivariant X b a i →
    let h := aff.locally
    let g := h.generic
    ∃ (ρ : G.Point K → (absoluteSpace P ≅ absoluteSpace P)) (ψ : (absoluteSpace P).FromFrob),
      (∀ v, arrow i ≫ (ρ v).hom = (ρ₀ v).hom ≫ arrow i ∧
        ∀ t, arrow (g.slice h b a t v) = arrow (g.chartMap h t) ≫ (ρ v).hom) ∧
      (∀ φ, Along (arrow i) (marked m) φ ↔ φ = ψ) ∧
      FrobBridge.Canonical d ρ (algebraMap K (P.obj ⊤)) ψ ∧
      (∀ Z : Set Y, IsClosed Z → (∀ v : G.Point K, Set.MapsTo (atGroup b a v) Z Z) →
        Stable ψ Z) ∧
      (∀ Z : IrreducibleCloseds Y, Order.coheight Z = 1 →
        (∀ v ∈ B.plus, Set.MapsTo (atGroup b a v) (Z : Set Y) (Z : Set Y)) →
        Stable ψ (Z : Set Y))
end Extensions

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {B : G.Flag}
    {red : G.Reductive} {d : B.Data}

variable {C : Untwist K G.T →+ Untwist K G.T}
    {D : Untwist K G.H →+ Untwist K G.H}
    {P : coneM red →+ coneM red} {Q : involutionM red →+ involutionM red}
    {b : Base.Splits d (coneActionM red) P} {c : Base.Splits d (involutionActionM red) Q}

/-- The four operators carry all the ambient identities of simultaneous_sheaves. -/
def Ambient (red : G.Reductive) (d : B.Data)
    (C : Untwist K G.T →+ Untwist K G.T) (D : Untwist K G.H →+ Untwist K G.H)
    (P : coneM red →+ coneM red) (Q : involutionM red →+ involutionM red) : Prop :=
  OnCharts d (G.tateUntwist red.smooth) C ∧ OnCharts d (G.cupUntwist red.smooth) D ∧
  OnCharts d (coneActionM red) P ∧ OnCharts d (involutionActionM red) Q ∧
  PhaseTwo.RestrictionSplitting (G.coneAction red.smooth)
    (lieOperator (G.coneAction red.smooth) P) ∧
  PhaseTwo.RestrictionSplitting (G.involutionAction red.smooth)
    (lieOperator (G.involutionAction red.smooth) Q) ∧
  (∀ x : G.FirstExt,
    lieOperator (G.involutionAction red.smooth) Q
      (PhaseTwo.groupEvalLie red (PhaseTwo.splitting red x)) =
    PhaseTwo.groupEvalLie red (PhaseTwo.splitting red ((PhaseTwo.coneEvalLie red).symm
      (lieOperator (G.coneAction red.smooth) P (PhaseTwo.coneEvalLie red x))))) ∧
  (∀ r, D (cupMap red r) = cupMap red (C r)) ∧
  (∀ r, P (coneV red r) = coneV red (C r)) ∧
  (∀ r, Q (involutionV red r) = involutionV red (C r))

/-- Both OrbitAt proofs use the operators of the indicated RealizedPair.
The sources projected from the proofs are compared on the localized sheaves. -/
def PairAt {x : Null G} (s : RealizedPair red d D b c x) : Prop :=
  let z := s.choose_spec.choose_spec.choose_spec
  let hm := z.2.2.2.2.2.2.2.2.2.2.2.choose
  let L := lieAct red x
  let I := groupAction red x
  reduced I (groupPoint red x) = reduced L (atRep x.property) ∧
  ∃ (n : ℕ) (l : OrbitAt red d L (atRep x.property) n s.choose)
    (i : OrbitAt red d I (groupPoint red x) n s.choose_spec.choose),
    SourceCompatibility l.2.2.2.choose ∧ SourceCompatibility i.2.2.2.choose ∧
    Transport hm l.2.2.2.choose i.2.2.2.choose

theorem at_pair {x : Null G} (s : RealizedPair red d D b c x) : PairAt s := by
  -- The first three projections select V, W and e. The next block ends
  -- with Matched, the two bases, the two sources, Attached and Linked.
  have row := s.choose_spec.choose_spec.choose_spec
  have matching := row.2.2.2.2.2.2.2.2.2.2.2
  have bases := matching.choose_spec
  have marks := bases.choose_spec.choose_spec
  have l := marks.choose
  have i := marks.choose_spec.choose
  obtain ⟨hl,hg,hr,n,ql,qg⟩ := paired_quotients red d x
  exact ⟨hr,n,⟨hl,ql,bases.choose,l,orbit_embedding bases.choose l⟩,
    ⟨hg,qg,bases.choose_spec.choose,i,orbit_embedding bases.choose_spec.choose i⟩,
    source_compatibility l,source_compatibility i,transport matching.choose l i row.2.2.1⟩

section Overlap
variable (t : {v : G.Point K // v^2 = 1}) {n : ℕ}
    {W : Untwist K (groupRing red (psiPoint red t)) →+ Untwist K (groupRing red (psiPoint red t))}
    (m : SourceAndTargets red d (G.tateUntwist red.smooth) (tateRoot red t.property) C
      (splittingOnly (G.tateUntwist red.smooth)))
    (o : OrbitAt red d (groupAction red (psiPoint red t)) (groupPoint red (psiPoint red t))
      n W)

/-- At a dense involution, compare its two presentations over the original
mark in G. The equivalence is fixed by the composite via cup cohomology. -/
def Overlap : Prop :=
  let x := psiPoint red t
  ∃ e : Untwist K G.T ≃ₐ[K] Untwist K (groupRing red x),
    e.toAlgHom = (groupU red x).comp (cupMap red) ∧
    (∀ r, W (e r) = e (C r)) ∧
    ∃ hm : Matched (G.tateUntwist red.smooth) (firstUntwist (groupAction red x) red.smooth)
      (tateRoot red t.property) (groupRoot red x) e, Transport hm m o.2.2.2.choose

private theorem overlap
    (hc : ∀ r, D (cupMap red r) = cupMap red (C r))
    (hw : ∀ r, W (groupU red (psiPoint red t) r) = groupU red (psiPoint red t) (D r))
    (q : QuotientConclusion (G.involutionAction red.smooth) (involutionEval t.val t.property)
      (G.tateUntwist red.smooth) (tateRoot red t.property) d.f) : Overlap t m o := by
  let x := psiPoint red t
  let f := (groupU red x).comp (cupMap red)
  have ht : atE red x = involutionEval t.val t.property :=
    congrArg (fun v : {v : G.Point K // v^2 = 1} => involutionEval v.val v.property)
      (expPoint_psiPoint red t)
  have hr : (groupRoot red x).comp (involutionRestriction red x) =
      firstRoot red (G.involutionAction red.smooth) (atE red x) :=
    restrictionM_pull red (group_model red x)
  have hf : (groupRoot red x).comp f = tateRoot red t.property := by
    unfold f
    rw [← restriction_group,← AlgHom.comp_assoc,hr,ht,dense_pull]
  -- No density or invertibility premise is needed for this comparison.
  -- The actual Tate root is injective and factors through f.
  have inj : Function.Injective f := by
    intro r s h
    apply q.2.1
    rw [← hf]
    exact congrArg (groupRoot red x) h
  let e := AlgEquiv.ofBijective f ⟨inj,(groupU_surj red x).comp (cup_bijective red).2⟩
  have equiv : (G.tateUntwist red.smooth).Equivariant
      (firstUntwist (groupAction red x) red.smooth) e.toAlgHom := by
    apply AlgebraAction.equivariant_of_points (G.separating_of_smooth red.smooth)
    intro g r
    exact (groupU_equiv red x g (cupMap red r)).symm.trans
      (congrArg (groupU red x) (AlgebraAction.Equivariant.on_act (cup_equivariant red) g r))
  have hm := match_tests (e := e) hf equiv q.2.2.2.2.2.2.2.2.2.1
    o.2.1.2.2.2.2.2.2.2.2.2.1
  have he (r) : W (e r) = e (C r) :=
    (hw (cupMap red r)).trans (congrArg (groupU red x) (hc r))
  exact ⟨e,rfl,he,hm,transport hm m o.2.2.2.choose he⟩
end Overlap

/-- The source is chosen once for the mark. It carries both ambient
attachments, agrees with the group presentation, and works at every target. -/
def DenseAt (u : Base.Splits d (G.tateUntwist red.smooth) C)
    {marks : ∀ x, RealizedPair red d D b c x} (pairs : ∀ x, PairAt (marks x))
    (p : d.RootGroups) : Prop :=
  let X := G.tateUntwist red.smooth
  ∃ hn : p.n^2 = 1,
    let t : {v : G.Point K // v^2 = 1} := ⟨p.n,hn⟩
    let j := tateRoot red hn
    PhaseTwo.Trace.Chart p X (G.σ.comp j) ∧
    QuotientConclusion (G.involutionAction red.smooth) (involutionEval p.n hn) X j d.f ∧
    ∃ m : SourceAndTargets red d X j C (splittingOnly X),
      Attached (coneV red).symm.toAlgHom b u m ∧
      Attached (involutionV red).symm.toAlgHom c u m ∧
      SourceCompatibility m ∧
      Overlap t m (pairs (psiPoint red t)).2.choose_spec.choose_spec.choose ∧
      Extensions m

/-- Complete a dense row of the simultaneous choice without changing
its source or either of its two attachments. -/
theorem at_dense (u : Base.Splits d (G.tateUntwist red.smooth) C)
    (hc : ∀ r, D (cupMap red r) = cupMap red (C r))
    {marks : ∀ x, RealizedPair red d D b c x} (pairs : ∀ x, PairAt (marks x))
    (p : d.RootGroups) (hn : p.n^2 = 1)
    (chart : PhaseTwo.Trace.Chart p (G.tateUntwist red.smooth) (G.σ.comp (tateRoot red hn)))
    (m : SourceAndTargets red d (G.tateUntwist red.smooth) (tateRoot red hn) C
      (splittingOnly (G.tateUntwist red.smooth)))
    (links : Attached (coneV red).symm.toAlgHom b u m ∧
      Attached (involutionV red).symm.toAlgHom c u m) : DenseAt u pairs p := by
  let t : {v : G.Point K // v^2 = 1} := ⟨p.n,hn⟩
  have o := (pairs (psiPoint red t)).2.choose_spec.choose_spec.choose
  have hw := (marks (psiPoint red t)).choose_spec.choose_spec.choose_spec.2.1
  -- Proof irrelevance identifies the two proofs of p.n^2 = 1.
  have q := (tate_quotient red p).choose_spec.2.2.2
  exact ⟨hn,chart,q,m,links.1,links.2,source_compatibility m,
    overlap t m o hc hw q,splitting_embedding u m⟩

#print axioms at_pair
#print axioms at_dense
end EveCommon
end
