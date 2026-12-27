import FrobBridgeCoherence
import FrobBridgeCuts
import FrobBridgeIdealMaps
import FrobBridgeImmersion

/-! Simultaneous compatibility for a fixed map on the supplied sheaf.
The formulas give a family on every stable reduced support. They do not
choose independent operators for different closed subsets. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas Space
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

def IdealRetraction {X : Space} {Z : Set X.pts} {ψ : X.FromFrob} (k : Stable ψ Z) : Prop :=
  ((push X.absolute).map (X.inclusion Z) ≫ ψ = onIdeal k ≫ X.inclusion Z) ∧
  (pullIdeal X.absolute (W := Z) (Z := Z) (fun _ hx => hx) ≫ onIdeal k =
    𝟙 (X.idealModule Z))

def IdealAlong {X Y : Space} {W : Set X.pts} {Z : Set Y.pts} (f : X ⟶ Y)
    (i : Set.MapsTo f.pt W Z) {σ : X.FromFrob} {ψ : Y.FromFrob}
    (l : Stable σ W) (k : Stable ψ Z) : Prop :=
  onIdeal k ≫ pullIdeal f i =
    (push Y.absolute).map (pullIdeal f i) ≫ (exchange f).hom.app (X.idealModule W) ≫
      (push f).map (onIdeal l)

variable {K E Y ι : Type} [Field K] [CharP K 2] [Field E] [Algebra K E]
    [TopologicalSpace Y] {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T) [∀ y, IsLocalRing (P.stalks y)]
    {ψ : P.FMap} {Z W : Set Y} (hz : IsClosed Z) (h : ψ.Stable Z)

def onClosed : (Closed.space (representatives a.charts a.cover) hz).FromFrob :=
  Closed.induced _ hz ((realize_stable a ψ Z).mpr h)

theorem onClosed_spec (hn : unit (supplied a).absolute ≫ givenEquiv a ψ =
    𝟙 (supplied a).structureModule) :
    let D := Closed.space (representatives a.charts a.cover) hz
    IdealRetraction ((supplied_stable a ψ Z).mpr h) ∧
    (unit D.absolute ≫ onClosed a hz h = 𝟙 D.structureModule) ∧
    Along (closedIn a hz) (onClosed a hz h) (givenEquiv a ψ) ∧
    ∀ τ : D.FromFrob, Along (closedIn a hz) τ (givenEquiv a ψ) → τ = onClosed a hz h := by
  let r := representatives a.charts a.cover
  have ha := Closed.induced_along r hz ((realize_stable a ψ Z).mpr h)
  exact ⟨⟨rfl,ideal_retract hn _⟩,Closed.induced_retract r hz _
      (realize_normal a ψ ((retract_iff_one _).mp hn)),
    (closed_along a hz ψ _).mpr ha,
    fun τ ht => Along.unique (Closed.lifts r hz) ((closed_along a hz ψ τ).mp ht) ha⟩

theorem onClosed_nested (hw : IsClosed W) (i : W ⊆ Z) (k : ψ.Stable W) :
    Along (Closed.subspace (representatives a.charts a.cover) hz hw i)
      (onClosed a hw k) (onClosed a hz h) :=
  Closed.nested _ hz hw i _ _

variable {R Q : Type} [CommRing R] [Algebra K R] [Field Q] [Algebra K Q]
    [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    {U : Set R} {σ : Operator (openRings K Q U) 1} (F : RingedMap P.stalks (openRings K Q U))

/-- On every stable closed support, the same immersion square holds both
on the ideals and on the reduced subspaces. -/
theorem immersion_cut (ho : Topology.IsOpenEmbedding F.pt) (hi : StalkIso F)
    (ha : Along (immersion a F) (sourceEquiv σ) (givenEquiv a ψ)) :
    letI := Base.localRings K R Q
    let s := open_reps K Q U
    let hw := hz.preimage F.cont
    let f := immersion a F
    let k := (supplied_stable a ψ Z).mpr h
    ∃ l : Preserves σ (F.pt ⁻¹' Z),
      IdealAlong f (fun _ hx => hx) ((atlas_stable s σ _).mpr l) k ∧
      Along (Closed.restriction (representatives a.charts a.cover) s hz hw F (fun _ hx => hx))
        (Closed.induced s hw l) (onClosed a hz h) := by
  let := Base.localRings K R Q
  intro s hw f k
  have l := given_cut s a F ho hi (σ := σ) ha h
  exact ⟨l,along_ideal f (fun _ hx => hx) ha ((atlas_stable s σ _).mpr l) k,
    given_cut_along s a F hz ho hi (σ := σ) ha h⟩

#print axioms onClosed_spec
#print axioms onClosed_nested
#print axioms immersion_cut

end
end FrobBridge
