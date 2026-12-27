import JointEightSource

/-! The diagram and uniqueness refer to the arrow on the original
localization sheaf, before introducing either generic field. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {K R Y A : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [TopologicalSpace Y] {P : LRS K Y} (g : Generic P)

/-- The section rings are those of P, with its original stalks. -/
def actual : g.sheaf.FMap ≃ (absoluteSpace P).FromFrob where
  toFun ψ := ofSections _ ψ.app (fun l s => ψ.natural l s) ψ.linear
  invFun ψ := ⟨sectionsOf ψ,fun l s => ψ.natural l s,sectionsOf_linear ψ⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (h : LocallyFT P)

theorem target_along (ψ : g.sheaf.FMap) :
    Along (targetIso g h).hom (givenEquiv (g.cover h) ψ) (actual g ψ) :=
  (along_iff _ _ _).mpr fun _ _ => rfl

theorem target_lifts : LocalLift (targetIso g h).hom :=
  fun U s x => ⟨U,x.property,le_rfl,s,P.id U s⟩

variable [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {red : G.Reductive} {B : G.Flag} {d : B.Data} {X : G.AlgebraAction R}
    {j : R →ₐ[K] A} {C : R →+ R} {H : Further X} (m : SourceAndTargets red d X j C H)
    (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    (i : LRS.Hom (openSpec K (zariski (charts j))) P)

theorem marked_inverse :
    Along (sourceIso K Q (charts j)).inv (marked m) (sourceEquiv (onSource m Q)) := by
  have hl : LocalLift (sourceIso K Q (charts j)).hom := by
    intro U s x
    change Opens (zariski (charts j)) at U
    exact ⟨U,x.property,le_rfl,(openCompare K Q (U := charts j) U).symm s,
      ((openCompare K Q (U := charts j) U).apply_symm_apply s).symm⟩
  apply Along.cancel hl _ (marked_along Q m)
  rw [Iso.inv_hom_id]
  exact (along_iff _ _ _).mpr fun _ _ => rfl

theorem original_iff (ψ : g.sheaf.FMap) :
    Along (arrow i) (marked m) (actual g ψ) ↔
      Along (immersion (g.cover h) (i.toRinged Q g h))
        (sourceEquiv (onSource m Q)) (givenEquiv (g.cover h) ψ) := by
  constructor
  · intro e
    have a := (marked_along Q m).comp e
    rw [immersion_square Q g h i] at a
    exact Along.cancel (target_lifts g h) a (target_along g h ψ)
  · intro e
    have a := e.comp (target_along g h ψ)
    rw [← immersion_square Q g h i] at a
    have b := (marked_inverse m Q).comp a
    rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp] at b
    exact b

variable [Algebra R g.E] [IsScalarTower K R g.E] [IsFractionRing R g.E]
    [∀ y, IsLocalRing (g.sheaf.stalks y)] {O : Opens Y} {o : g.sheaf.Patch R O}
    {α : Action X g.sheaf.stalks} {δ : g.E →+ g.E} {τ : Operator (Base.rings K R g.E) 1}
    {ψ : g.sheaf.FMap}

theorem extension_iff
    (t : AtTarget (g.cover h) (i.toRinged Q g h) (onSource m Q) o d α C δ τ ψ)
    (φ : (absoluteSpace P).FromFrob) :
    Along (arrow i) (marked m) φ ↔ φ = actual g ψ := by
  obtain ⟨w,rfl⟩ := (actual g).surjective φ
  rw [original_iff g h m Q i]
  constructor
  · intro hw
    exact congrArg (actual g) ((givenEquiv (g.cover h)).injective (t.unique _ hw))
  · intro e
    rw [(actual g).injective e]
    exact t.along

/-- The operator selected by the section identity of AffineOpens.embedding
is the AtTarget operator, even if the two source fields Q and E differ.
The coordinate splitting and the actual immersion have to agree. -/
theorem same_target
    (t : AtTarget (g.cover h) (i.toRinged Q g h) (onSource m Q) o d α C δ τ ψ)
    (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (σ : Operator (openRings K E (charts j)) 1)
    (hs : ∀ r, σ.app ⊤ (openCoord K E (charts j) r) = openCoord K E (charts j) (C r))
    (φ : g.sheaf.FMap) (e : ∀ (V : Opens Y) (s : P.obj V),
      i.onSections E V (φ.app V s) = σ.app (preimage i.cont V) (i.onSections E V s)) :
    φ = ψ := by
  have eq : σ = onSource m E := sourceEquiv.injective (onSource_unique m E (sourceEquiv σ) hs)
  subst σ
  apply (actual g).injective
  apply (extension_iff g h m Q i t _).mp
  rw [original_iff g h m E i]
  let : IrreducibleSpace Y := { toNonempty := ⟨g.η⟩, toPreirreducibleSpace := inferInstance }
  exact (immersion_iff _ _ _ _).mpr ((pulls_original i g h φ _).mpr e)

#print axioms same_target
#print axioms actual
#print axioms marked_inverse
#print axioms original_iff
#print axioms extension_iff
end JointEight
end
