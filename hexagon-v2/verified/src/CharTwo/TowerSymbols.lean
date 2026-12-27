import CharTwo.TowerGroup
import CharTwo.ScalarGraded

/-!
# Field towers on both sides of the order filtration

Pullback by the associativity isomorphism cancels two successive
extensions. The assertion holds on Tate classes and on their associated
graded rings, starting with representatives of arbitrary order.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
  (L M : Type) [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open Symbol Frontier.Tate

theorem tower_tate (x : G.T) :
    (G.towerIso L M).tate ((G.extendField L).scalarT M (G.scalarT L x)) = G.scalarT M x := by
  obtain ⟨a,rfl⟩ := cls_surjective _ x
  rw [scalarT_cls,scalarT_cls,scalarT_cls]
  let f := (G.towerIso L M).hom
  let b := (G.extendField L).scalarFixed M (G.scalarFixed L a)
  change cls _ (mapFixed f.pull.toRingHom f.inv b) = _
  apply congrArg (cls (G.extendField M).σ.toRingHom)
  apply Subtype.ext
  change (G.towerIso L M).hom.pull ((1 : M) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] a.val)) = (1 : M) ⊗ₜ[K] a.val
  rw [towerIso_pull,one_smul]

theorem tower_graded (x : G.GrT) :
    (G.towerIso L M).graded ((G.extendField L).scalarGrT M (G.scalarGrT L x)) =
      G.scalarGrT M x := by
  induction x using gr_induction G.F with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]
  | hom n a ha =>
    have h (y : ((G.extendField L).extendField M).GrT) :
        (G.towerIso L M).graded y = (G.towerIso L M).hom.pullGrT y := rfl
    rw [h]
    unfold scalarGrT
    rw [Scalar.graded_term,Scalar.graded_term,Scalar.graded_term,Hom.pullGrT_term]
    exact term_congr _ (G.tower_tate L M a)

end
end CharTwo.AffineGroup

