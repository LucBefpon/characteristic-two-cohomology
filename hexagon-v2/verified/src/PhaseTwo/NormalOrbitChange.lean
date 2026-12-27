import PhaseTwo.NormalOrbitRows
import PhaseTwo.IsotypicPair
import PhaseTwo.HeightScalar

/-! # The actual base change of ordinary height quotients -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B} {m : ℤ}
    [Field E] [Algebra K E] [CharP E 2]
open HeightField HeightKernel Isotypic

def identity (G : AffineGroup K A) : G.Isomorphism G := ⟨Hom.id G,Hom.id G,rfl,rfl⟩

def boundMap (red : G.Reductive) (X : G.AlgebraAction B) (E : Type) [Field E] [Algebra K E]
    [CharP E 2] (m : ℤ) :
    E ⊗[K] bound red X m ≃ₗ[E] bound (red.extendField E) (action E X) m :=
  restrictSpace (Scalar.Extends.original K E B) _ _
    (height_scalar _ (action_scalar E X) red m)

theorem boundMap_val (x : E ⊗[K] bound red X m) :
    (boundMap red X E m x).val = (bound red X m).subtype.baseChange E x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,Submodule.coe_add,hx,hy,map_add]
  | tmul c x =>
    rw [boundMap,restrictSpace_tmul,LinearMap.baseChange_tmul,← Scalar.smul_one]
    rfl

variable (v : LayerPair red X m) (w : LayerPair (red.extendField E) (action E X) m)

theorem level_transport (u : G.Dual) (x : bound red X m) :
    w.level.action ((identity (G.extendField E)).inv.dual (upperDual E u))
        (boundMap red X E m ((1:E) ⊗ₜ[K] x)) =
      boundMap red X E m ((1:E) ⊗ₜ[K] v.level.action u x) := by
  apply Subtype.ext
  rw [w.act_level,boundMap_val,boundMap_val,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
  change _ = (1:E) ⊗ₜ[K] (v.level.action u x).val
  rw [v.act_level]
  exact upper_action (Scalar.Extends.original K E B) (action_scalar E X) u x.val

structure Comparison (v : LayerPair red X m)
    (w : LayerPair (red.extendField E) (action E X) m) where
  change : Change (identity (G.extendField E)) v.layer w.layer
  project : ∀ c : E, ∀ x : bound red X m, change.e (c ⊗ₜ[K] HeightKernel.project _ _ x) =
    HeightKernel.project _ _ (boundMap red X E m (c ⊗ₜ[K] x))

def comparison : Comparison v w := by
  let h := Scalar.Extends.original K E B
  have ht := height_scalar h (action_scalar E X) red
  have hp : bound red X (m-1) ≤ bound red X m := (height red X).mono (by omega)
  let e := Classical.choose (piece_scalar h (ht (m-1)) (ht m) hp)
  have he := Classical.choose_spec (piece_scalar h (ht (m-1)) (ht m) hp)
  refine ⟨⟨e,?_⟩,he⟩
  intro u z
  obtain ⟨x,rfl⟩ := project_onto (bound red X (m-1)) (bound red X m) z
  have e' (y : bound red X m) : e ((1:E) ⊗ₜ[K] project _ _ y) =
      project _ _ (boundMap red X E m ((1:E) ⊗ₜ[K] y)) := he 1 y
  rw [e',w.act_project,v.act_project,e',level_transport v w u x]

end PhaseTwo.NormalOrbit
