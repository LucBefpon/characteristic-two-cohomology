import PhaseTwo.CartanStarNatural
import PhaseTwo.CartanStarOrbit

/-! # Changing the positive pair and the splitting field in a common comparison field -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isomorphism
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (red : G.Reductive)
    {F : ((G.extendField E).extendField L).Flag} {F' : ((G.extendField M).extendField L).Flag}
    (d : F.Data) (d' : F'.Data)


def bridge (G : AffineGroup K A) (E M L : Type)
    [Field E] [Field M] [Field L] [Algebra K E] [Algebra K M] [Algebra K L]
    [Algebra E L] [Algebra M L] [IsScalarTower K E L] [IsScalarTower K M L] :
    ((G.extendField E).extendField L).Isomorphism ((G.extendField M).extendField L) :=
  (G.towerIso E L).reverse.thenIso (G.towerIso M L)

omit [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] in
theorem bridge_move (σ : L ≃ₐ[K] L) (x : ((G.extendField E).extendField L).Point L) :
    (bridge G E M L).hom.point ((move G E σ).points x) =
      (move G M σ).points ((bridge G E M L).hom.point x) := by
  rw [move_point,move_point]
  change (G.towerIso M L).hom.point ((G.towerIso E L).inv.point
    ((G.towerIso E L).hom.point (Geometric.transfer G σ.toAlgHom ((G.towerIso E L).inv.point x)))) = (G.towerIso M L).hom.point
      (Geometric.transfer G σ.toAlgHom ((G.towerIso M L).inv.point
        ((G.towerIso M L).hom.point ((G.towerIso E L).inv.point x))))
  rw [(G.towerIso E L).inv_point,(G.towerIso M L).inv_point]

def compareWeights (F : ((G.extendField E).extendField L).Flag)
    (F' : ((G.extendField M).extendField L).Flag) : F'.P ≃ₗ[ℤ] F.P :=
  (bridge G E M L).pullWeights ((red.extendField M).extendField L) F F'

def compareLabels : d'.Λ ≃+ d.Λ :=
  let r := (red.extendField M).extendField L
  ((bridge G E M L).matching r F F').lambdaEquiv d d' r

theorem compare_val (j : d'.Λ) : (compareLabels red d d' j).val = compareWeights red F F' j.val := rfl

theorem compare_height (j : d'.Λ) : d.height (compareLabels red d d' j).val = d'.height j.val :=
  ((bridge G E M L).matching ((red.extendField M).extendField L) F F').height d d' j.val

theorem compare_based (σ : L ≃ₐ[K] L) (a : F'.P) :
    compareWeights red F F' (based red F' σ a) = based red F σ (compareWeights red F F' a) := by
  let r := (red.extendField E).extendField L
  let s := (red.extendField M).extendField L
  obtain ⟨g,⟨c⟩⟩ := inner_alignment r ((move G E σ).flag F) F
  obtain ⟨k,⟨b⟩⟩ := inner_alignment s ((move G M σ).flag F') F'
  rw [based_eq red F c,based_eq red F' b]
  exact compare_alignments _ _ _ (bridge_move σ) r s c b a

end
end PhaseTwo.CartanStar
