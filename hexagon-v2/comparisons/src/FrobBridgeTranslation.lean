import FrobBridgeAtlas
import QuotAtlasComposition

/-! Translation by a point of the group is an automorphism of the
locally ringed space. Multiplication in the root formula is applied
before the coefficient map by pushing forward multiplication on O. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas Space
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (translate)
open PhaseTwo.ManuscriptEmbedding.ChartModel (translate_mul translate_one)
noncomputable section
set_option autoImplicit false

namespace Space
variable {X : Space}

def times (X : Space) (t : X.obj ⊤) : X.structureModule ⟶ X.structureModule where
  app U := show X.obj U →ₗ[X.obj U] X.obj U from {
    toFun s := X.res (show U ≤ ⊤ from le_top) t * s
    map_add' _ _ := mul_add _ _ _
    map_smul' r s := mul_left_comm _ r s }
  natural := by
    intro U V i s
    change X.obj U at s
    change X.res i (X.res (show U ≤ ⊤ from le_top) t * s) =
      X.res (show V ≤ ⊤ from le_top) t * X.res i s
    rw [map_mul,X.res_comp]

def sum (σ τ : X.FromFrob) : X.FromFrob where
  app U := σ.app U + τ.app U
  natural := by
    intro U V i s
    change X.obj U at s
    change X.res i (sectionsOf σ U s + sectionsOf τ U s) =
      sectionsOf σ V (X.res i s) + sectionsOf τ V (X.res i s)
    rw [map_add]
    exact congrArg₂ (· + ·) (σ.natural i s) (τ.natural i s)

def pencil (σ τ : X.FromFrob) (t : X.obj ⊤) : X.FromFrob :=
  sum σ ((push X.absolute).map (X.times t) ≫ τ)

theorem pencil_apply (σ τ : X.FromFrob) (t : X.obj ⊤) (U : Opens X.pts) (s : X.obj U) :
    sectionsOf (pencil σ τ t) U s =
      sectionsOf σ U s + sectionsOf τ U (X.res le_top t * s) := rfl
end Space

variable {K E A R Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {L : Y → Subalgebra K E}
    (α : Action X L)

def move (g : G.Point K) : RingedMap L L where
  pt := α.move g
  cont := α.cont g
  app := α.pullSection g
  natural i s := α.pull_natural g i s
  localOnGerms := by
    intro U y h s hu
    change IsUnit (α.stalkEquiv g y (germ L ⟨α.move g y,h⟩ s)) at hu
    have he := hu.map (α.stalkEquiv g y).symm
    rw [AlgEquiv.symm_apply_apply] at he
    exact he

theorem move_mul (g h : G.Point K) : compose (move α h) (move α g) = move α (g * h) := by
  apply RingedMap.ext (funext fun y => (α.mul g h y).symm)
  intro U s x hx hy
  change translate X E g (translate X E h (s.val ⟨α.move h (α.move g x),hx⟩)) =
    translate X E (g * h) (s.val ⟨α.move (g * h) x,hy⟩)
  rw [← translate_mul]
  exact congrArg (fun y => translate X E (g * h) (s.val y)) (Subtype.ext (α.mul g h x).symm)

theorem move_one : move α 1 = unitMap L := by
  apply RingedMap.ext (funext α.one)
  intro U s x hx hy
  change translate X E 1 (s.val ⟨α.move 1 x,hx⟩) = s.val ⟨x,hy⟩
  rw [translate_one]
  exact congrArg s.val (Subtype.ext (α.one x))

theorem conjugate_pull (g : G.Point K) (σ : Operator L 1) (U : Opens Y) (s : Sec L U) :
    α.conjugateAt g σ (α.pre g U) (α.pullSection g U s) = α.pullSection g U (σ.app U s) := by
  have i : α.pre g⁻¹ (α.pre g U) ≤ U := by
    intro x h
    change α.move g (α.move g⁻¹ x) ∈ U at h
    rwa [α.back] at h
  have he : α.pullSection g⁻¹ _ (α.pullSection g U s) = restrict i s := by
    apply sec_ext
    intro x
    change translate X E g⁻¹ (translate X E g
      (s.val ⟨α.move g (α.move g⁻¹ x.val),x.property⟩)) = s.val ⟨x.val,i x.property⟩
    rw [←translate_mul,inv_mul_cancel,translate_one]
    exact congrArg s.val (Subtype.ext (α.back _ _))
  unfold Action.conjugateAt
  rw [he,←σ.natural]
  rfl

variable [CharP K 2] [∀ y, IsLocalRing (L y)]

def translation (r : Representatives L) (g : G.Point K) : atlas L r ≅ atlas L r where
  hom := forgetMap r r (move α g)
  inv := forgetMap r r (move α g⁻¹)
  hom_inv_id := by
    have he := move_mul α g g⁻¹
    rw [mul_inv_cancel,move_one] at he
    exact congrArg (forgetMap r r) he
  inv_hom_id := by
    have he := move_mul α g⁻¹ g
    rw [inv_mul_cancel,move_one] at he
    exact congrArg (forgetMap r r) he

#print axioms Space.pencil_apply
#print axioms move_mul
#print axioms move_one
#print axioms conjugate_pull
#print axioms translation

end
end FrobBridge
