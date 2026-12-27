import JointEightTheorem
import FrobBridgeMain

/-! Dense application for Lemma 8.1.
The quotient comes from tate_quotient. The operator comes from the
dense branch of one simultaneous choice. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000

section
variable {K A R : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {C : R →+ R}

/-- The embedding argument for the splitting-only conclusion,
before specializing the coordinate algebra to Tate cohomology. -/
theorem splitting_embedding (tate : Base.Splits d X C)
    (m : SourceAndTargets red d X j C (splittingOnly X)) :
  letI := m.choose
  let O := openSpec K (zariski (charts j))
  let Q := FractionRing R
  let ρ₀ := translatedOpen Q (onSource_spec m Q).choose
  FrobBridge.Canonical d ρ₀ (algebraMap K (O.obj ⊤)) (marked m) ∧
  ∀ (Y D : Type) [TopologicalSpace Y] [TopologicalSpace D] (P : LRS K Y) (M : LRS K D)
    [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]
    (b : Binary P (Spec K A) M) (a : LRS.Hom M P) (i : LRS.Hom O P)
    (aff : AffineOpens P), Separated P → i.IsOpenImmersion → TargetBridge.Equivariant X b a i →
    let h := aff.locally
    let g := h.generic
    ∃ (ρ : G.Point K → (absoluteSpace P ≅ absoluteSpace P))
      (ψ : (absoluteSpace P).FromFrob),
      (∀ v, arrow i ≫ (ρ v).hom = (ρ₀ v).hom ≫ arrow i ∧
        ∀ t, arrow (g.slice h b a t v) = arrow (g.chartMap h t) ≫ (ρ v).hom) ∧
      (∀ φ, Along (arrow i) (marked m) φ ↔ φ = ψ) ∧
      FrobBridge.Canonical d ρ (algebraMap K (P.obj ⊤)) ψ ∧
      (∀ Z : Set Y, IsClosed Z → (∀ v : G.Point K, Set.MapsTo (atGroup b a v) Z Z) →
        Stable ψ Z) ∧
      (∀ Z : IrreducibleCloseds Y, Order.coheight Z = 1 →
        (∀ v ∈ B.plus, Set.MapsTo (atGroup b a v) (Z : Set Y) (Z : Set Y)) →
        Stable ψ (Z : Set Y)) := by
  let := m.choose
  intro O Q ρ₀
  refine ⟨marked_canonical Q m,?_⟩
  intro Y D _ _ P M _ _ _ b a i aff sep hi he h g
  let c := g.cover h
  let := local_of_cover c.charts c.cover
  obtain ⟨al,tw,fr,o,α,ψ,hc,mv,_,hall⟩ := at_embedding tate m aff sep hi he
  have ho : (hi.image : Set Y).Nonempty := target_nonempty hi.param.symm m.choose_spec.choose
  have t := hall Q
  refine ⟨translationOn g h α,actual g ψ,
    fun v => ⟨action_square g hi o hc ho h α mv he Q (onSource_spec m Q).choose v,
      translation_slice g h α mv hi o hc ho he v⟩,
    extension_iff g h m Q i t,actual_canonical g h α t.canonical,?_,?_⟩
  · intro Z hz hv
    apply actual_stable g h
    apply t.group Z hz
    intro v _
    rw [← funext (mv v)]
    exact hv v
  · intro Z hz hv
    apply actual_stable g h
    apply t.borel Z hz
    intro v hv'
    rw [← funext (mv v)]
    exact hv v hv'

#print axioms splitting_embedding
end

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {B : G.Flag}

/-- One Tate operator before the dense marks, then one localized splitting
before all targets, with both ideal tests on its actual extension. -/
theorem dense_embedding (red : G.Reductive) (d : B.Data) :
    let X := G.tateUntwist red.smooth
    ∃ (_ : d.RootGroups) (C : Untwist K G.T →+ Untwist K G.T) (_ : Base.Splits d X C),
      ∀ p : d.RootGroups, ∃ hn : p.n^2 = 1,
        let j := tateRoot red hn
        PhaseTwo.Trace.Chart p X (G.σ.comp j) ∧
        QuotientConclusion (G.involutionAction red.smooth) (involutionEval p.n hn) X j d.f ∧
        ∃ m : SourceAndTargets red d X j C (splittingOnly X),
          letI := m.choose
          let O := openSpec K (zariski (charts j))
          let Q := FractionRing (Untwist K G.T)
          let ρ₀ := translatedOpen Q (onSource_spec m Q).choose
          FrobBridge.Canonical d ρ₀ (algebraMap K (O.obj ⊤)) (marked m) ∧
          ∀ (Y D : Type) [TopologicalSpace Y] [TopologicalSpace D] (P : LRS K Y) (M : LRS K D)
            [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]
            (b : Binary P (Spec K A) M) (a : LRS.Hom M P) (i : LRS.Hom O P)
            (aff : AffineOpens P), Separated P → i.IsOpenImmersion → TargetBridge.Equivariant X b a i →
            let h := aff.locally
            let g := h.generic
            ∃ (ρ : G.Point K → (absoluteSpace P ≅ absoluteSpace P))
              (ψ : (absoluteSpace P).FromFrob),
              (∀ v, arrow i ≫ (ρ v).hom = (ρ₀ v).hom ≫ arrow i ∧
                ∀ t, arrow (g.slice h b a t v) = arrow (g.chartMap h t) ≫ (ρ v).hom) ∧
              (∀ φ, Along (arrow i) (marked m) φ ↔ φ = ψ) ∧
              FrobBridge.Canonical d ρ (algebraMap K (P.obj ⊤)) ψ ∧
              (∀ Z : Set Y, IsClosed Z → (∀ v : G.Point K, Set.MapsTo (atGroup b a v) Z Z) →
                Stable ψ Z) ∧
              (∀ Z : IrreducibleCloseds Y, Order.coheight Z = 1 →
                (∀ v ∈ B.plus, Set.MapsTo (atGroup b a v) (Z : Set Y) (Z : Set Y)) →
                Stable ψ (Z : Set Y)) := by
  let s := FrobBridge.coordinated red d
  let p₀ := s.choose
  let C := s.choose_spec.choose
  have hs := s.choose_spec.choose_spec.choose_spec
  have tate := (FrobBridge.ambient_choices red p₀ hs.1).1
  refine ⟨p₀,C,tate,fun p => ?_⟩
  have h := hs.2.2.2.1 p
  -- The two proofs of p.n ^ 2 = 1 are propositionally irrelevant.
  have geom := (QuotAtlas.tate_quotient red p).choose_spec.2.2.2
  exact ⟨h.choose,h.choose_spec.1,geom,h.choose_spec.2,
    splitting_embedding tate h.choose_spec.2⟩

#print axioms dense_embedding
end JointEight
end
