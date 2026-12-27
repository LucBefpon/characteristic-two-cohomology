import FrobBridgeGivenCanonical
import FrobBridgeDivisor
import FrobBridgeImmersion

/-! Keep the full supplied-sheaf result on the same extension which
commutes with the given immersion. The competitor is any module map. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas Space
open CharTwo CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R E Q Y ι : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field Q] [Algebra K Q] [Algebra R Q]
    [IsScalarTower K R Q] [IsFractionRing R Q] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [TopologicalSpace Y] {O : Opens Y} {U : Set R}
    {G : AffineGroup K A} {B : G.Flag} {d : B.Data} {X : G.AlgebraAction R}
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    [∀ y, IsLocalRing (P.stalks y)] (a : P.Cover T) (F : RingedMap P.stalks (openRings K Q U))

structure AtTarget (σ : Operator (openRings K Q U) 1) (o : P.Patch R O) (d : B.Data)
    (α : Action X P.stalks) (C : R →+ R) (D : E →+ E)
    (τ : Operator (Base.rings K R E) 1) (ψ : P.FMap) : Prop where
  result : GivenSheaf.Result a o d α C D τ ψ
  along : Along (immersion a F) (sourceEquiv σ) (givenEquiv a ψ)
  unique : ∀ ψ' : (supplied a).FromFrob, Along (immersion a F) (sourceEquiv σ) ψ' →
    ψ' = givenEquiv a ψ
  canonical : Canonical d (givenTranslation a α) (algebraMap K (P.obj ⊤)) (givenEquiv a ψ)
  group : ∀ Z, IsClosed Z → α.Invariant ⊤ Z → Stable (givenEquiv a ψ) Z
  borel : ∀ Z : IrreducibleCloseds Y, Order.coheight Z = 1 →
    α.Invariant B.plus (Z : Set Y) → Stable (givenEquiv a ψ) (Z : Set Y)

theorem atTarget [IsDomain R] [PreirreducibleSpace Y] {o : P.Patch R O}
    {α : Action X P.stalks} {C : R →+ R} {D : E →+ E}
    {τ : Operator (Base.rings K R E) 1} {ψ : P.FMap}
    (hs : StalkIso F) (ho : (O : Set Y) = Set.range F.pt)
    (he : ∀ r, F.app O (a.equiv O (o.coord r)) = restrict le_top (openCoord K Q U r))
    (σ : Operator (openRings K Q U) 1)
    (hσ : ∀ r, σ.app ⊤ (openCoord K Q U r) = openCoord K Q U (C r))
    (hr : GivenSheaf.Result a o d α C D τ ψ) : AtTarget a F σ o d α C D τ ψ := by
  have eq := along_coordinates a F hs ho (e := o.coord) he σ hσ
  refine ⟨hr,(eq _).mpr hr.base,?_,(given_canonical_iff a α ψ).mpr hr.canonical,
    fun Z hz hv => (supplied_stable a ψ Z).mpr (hr.group Z hz hv),
    fun Z hz hv => (supplied_stable a ψ Z).mpr
      (hr.borel Z ((divisor_iff_coheight Z).mpr hz) hv)⟩
  intro ψ' h'
  exact (givenEquiv a).symm.injective (hr.unique ((givenEquiv a).symm ψ') ((eq ψ').mp h'))

#print axioms atTarget

end
end FrobBridge
