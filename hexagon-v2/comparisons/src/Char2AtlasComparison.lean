import Char2AtlasBaseAction
import Char2AtlasNormal
import Char2AtlasReducedSplitting
import Char2AtlasGlobalSections

/-!
Comparison at the release interface. The geometric input has no Atlas.Embedding,
ClosedStable, BClosed, field splitting, or action on the target as a premise.
All spaces for a fixed field use the same splitting on Spec R.
-/
namespace Char2Atlas
open TopologicalSpace
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
open PhaseTwo.ManuscriptEmbedding.Atlas (Splitting Closures Global)
noncomputable section
set_option autoImplicit false

variable {K E Y A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {C : R →+ R}

section Field
variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {L : Y → Subalgebra K E} {O : Opens Y}

/-- The actual sheaf comparison on a given space. The uniqueness clause
requires agreement only on the common open. -/
structure Compatible (d : F.Data) (C : R →+ R) (D : E →+ E)
    (τ : Operator (Base.rings K R E) 1) [∀ y, IsLocalRing (L y)]
    (o : Identification L (Base.rings K R E) O) (α : Action X L) (σ : Operator L 1) : Prop where
  canonical : α.Canonical d σ
  retract : ∀ U (s : Sec L U), σ.app U (s ^ 2) = s
  values : ∀ U (s : Sec L U) (x : U), (σ.app U s).val x = D (s.val x)
  base : ∀ r, σ.app O (baseOn o.regular le_rfl r) = baseOn o.regular le_rfl (C r)
  extendsOn : o.Intertwines σ τ
  unique : ∀ σ' : Operator L 1, o.Intertwines σ' τ → σ' = σ
  group : ∀ Z, IsClosed Z → α.Invariant ⊤ Z → Preserves σ Z
  borel : ∀ Z, PrimeDivisor Z → α.Invariant F.plus Z → Preserves σ Z
  quotient : ∀ Z, Preserves σ Z ↔ ∃! υ : Reduced.Splitting L Z, υ.Induced σ

end Field

variable [CharP K 2] [Algebra.FiniteType K A]

/-- Hypotheses of the concrete geometric comparison, factored out to use
the same quantifiers in the splitting and orbit clauses. -/
def Every (red : G.Reductive) (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (P : ∀ (Y : Type) [TopologicalSpace Y] (L : Y → Subalgebra K E)
      [∀ y, IsLocalRing (L y)] (O : Opens Y),
      Identification L (Base.rings K R E) O → Action X L → Prop) : Prop :=
  ∀ (Y ι : Type) [TopologicalSpace Y] [PreirreducibleSpace Y] (L : Y → Subalgebra K E)
    (T : ι → Subalgebra K E) [∀ i, IsFractionRing (T i) E] [∀ i, Algebra.FiniteType K (T i)]
    [∀ i, IsIntegrallyClosed (T i)] (c : ∀ i, Affine L (T i))
    (cover : ∀ y : Y, ∃ i, y ∈ (c i).domain) (O : Opens Y)
    (o : Identification L (Base.rings K R E) O), (O : Set Y).Nonempty →
    letI := local_of_cover c cover
    letI := productDomain red E
    ClosedDiagonal c → (∀ i, Product.Extends X L (T i)) →
    ∃ α : Action X L, (∀ β : Action X L, β = α) ∧ P Y L O o α

/-- The order of the quantifiers makes the base sheaf map uniform across
all the embeddings, all their charts, and every closed subset considered. -/
def Simultaneous (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction R) (C : R →+ R) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    ∃ D : E →+ E, Extension C D ∧ RationalCanonical d X D ∧
    ∃ τ : Operator (Base.rings K R E) 1, (Base.action X E).Canonical d τ ∧
      (∀ U (s : Sec (Base.rings K R E) U) (x : U), (τ.app U s).val x = D (s.val x)) ∧
      (∀ r, τ.app ⊤ (baseOn (Base.regular K R E) le_rfl r) =
        baseOn (Base.regular K R E) le_rfl (C r)) ∧
      Every red X E (fun _ _ L _ _ o α => ∃ σ : Operator L 1, Compatible d C D τ o α σ)

def OrbitResults (red : G.Reductive) (X : G.AlgebraAction R) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    Every red X E (fun Y _ L _ _ _ α =>
      (∀ Z, IsClosed Z → IsIrreducible Z → α.Invariant ⊤ Z → NormalAlong L Z) ∧
      (∀ y, NormalAlong L (α.orbitClosure y)) ∧ (CompactSpace Y → GlobalSections L))

variable [IsAlgClosed K]

theorem simultaneous (red : G.Reductive) (h : Splitting d X C) :
    Simultaneous red d X C := by
  intro E _ _ _ _ _
  obtain ⟨D, he, hd, hg⟩ := glue_splitting h E
  refine ⟨D, he, hd, Base.splitting K he, Base.canonical he hd, Base.splitting_apply K he,
    Base.splitting_base K he, ?_⟩
  intro Y ι _ _ L T _ _ _ c cover O o ho
  let := local_of_cover c cover
  let := productDomain red E
  intro sep ext
  obtain ⟨α⟩ := action_of_product sep cover ext
  have test := fun i => α.embedding sep cover o.orbitOpen ho i (ext i)
  obtain ⟨σ, hn, hv, hz, _⟩ := hg Y ι L T c cover test
  have hi := o.intertwines hv (Base.splitting_apply K he)
  exact ⟨α, fun β => β.unique α sep cover, σ, α.canonical cover hd hv,
    fun _ s => σ.retraction hn s, hv, o.orbitOpen.agrees_base he hv, hi,
    fun _ h' => o.unique ho h' hi,
    fun Z hc ha => hz Z (α.tested_group sep cover hc ha),
    fun Z hp ha => hz Z (α.tested_divisor red d sep cover hp ha),
    fun _ => Reduced.preserves_iff (representatives c cover) hn⟩

theorem orbit_results (red : G.Reductive) (hc : Closures X) (hg : Global X) :
    OrbitResults red X := by
  intro E _ _ _ _ _ Y ι _ _ L T _ _ _ c cover O o ho
  let := local_of_cover c cover
  let := productDomain red E
  intro sep ext
  obtain ⟨α⟩ := action_of_product sep cover ext
  have test := fun i => α.embedding sep cover o.orbitOpen ho i (ext i)
  exact ⟨α, fun β => β.unique α sep cover, fun _ => α.normal_of_invariant hc sep cover test,
    α.normal_orbitClosure red hc sep cover test, fun _ =>
    global_sections cover ho.choose (glue_global hg c cover test)⟩

end
end Char2Atlas
