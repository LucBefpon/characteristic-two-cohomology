import QuotAtlasEquivalence

/-! Identity and composition laws for the comparison. -/
namespace QuotAtlas
open TopologicalSpace Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K R S T E Q D X Y Z : Type} [Field K] [Field E] [Algebra K E]
    [Field Q] [Algebra K Q] [Field D] [Algebra K D]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {L : X → Subalgebra K E} {M : Y → Subalgebra K Q} {N : Z → Subalgebra K D}

def unitMap (L : X → Subalgebra K E) : RingedMap L L where
  pt := id
  cont := continuous_id
  app U := AlgHom.id K (Sec L U)
  natural _ _ := rfl
  localOnGerms _ _ _ _ h := h

/-- The contravariance is already built into the atlas RingedMap type. -/
def compose (F : RingedMap L M) (H : RingedMap M N) : RingedMap L N where
  pt := F.pt ∘ H.pt
  cont := F.cont.comp H.cont
  app V := (H.app (preimage F.cont V)).comp (F.app V)
  natural i s := (H.natural (preimage_le F.cont i) (F.app _ s)).trans
    (congrArg (H.app _) (F.natural i s))
  localOnGerms V x h s k :=
    F.localOnGerms V (H.pt x) h s (H.localOnGerms _ x h _ k)

def idTest (P : Target K) : Morphism P P where
  app x := x
  nat _ _ := rfl

variable [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing S] [Algebra K S] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]
    [CommRing T] [Algebra K T] [Algebra T D] [IsScalarTower K T D] [IsFractionRing T D]
    {U : Set R} {V : Set S} {W : Set T}

theorem formulas_ext {m n : Morphism (represented K V) (represented K U)}
    (h : ∀ r, onFunctions m (restrictGlobal K U r) = onFunctions n (restrictGlobal K U r)) :
    m = n := by
  apply Morphism.ext
  intro B _ _ x
  exact Subtype.ext (AlgHom.ext fun r => congrArg (evaluateTest x) (h r))

theorem toTests_unit : toTests (unitMap (openRings K E U)) = idTest (represented K U) := by
  apply formulas_ext
  intro r
  apply (onQuotient E U).injective
  exact pull_functions (unitMap (openRings K E U)) _

theorem toTests_comp (F : RingedMap (openRings K E U) (openRings K Q V))
    (H : RingedMap (openRings K Q V) (openRings K D W)) :
    toTests (compose F H) = (toTests F).comp (toTests H) := by
  apply formulas_ext
  intro r
  apply (onQuotient D W).injective
  let a := restrictGlobal K U r
  change onQuotient D W (onFunctions (toTests (compose F H)) a) =
    onQuotient D W (onFunctions (toTests H) (onFunctions (toTests F) a))
  rw [pull_functions,pull_functions,pull_functions]
  rfl

#print axioms toTests_unit
#print axioms toTests_comp

end
end QuotAtlas
