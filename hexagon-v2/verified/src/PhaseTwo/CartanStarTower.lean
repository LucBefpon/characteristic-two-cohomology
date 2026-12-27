import PhaseTwo.GaloisActionRational
import PhaseTwo.HeightConjugate
import CharTwo.TowerGroup

/-! # Geometric semilinear transport with an intermediate field -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open Algebra.TensorProduct GaloisAction
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
    {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}

/-- Transport from the original ground field, written on a two-step tensor product. -/
def lift (E : Type) [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    (σ : L ≃ₐ[K] L) : L ⊗[E] (E ⊗[K] R) ≃+* L ⊗[E] (E ⊗[K] R) :=
  let f := (cancelBaseChange K E L L R).toRingEquiv
  (f.trans (Algebra.TensorProduct.congr σ (AlgEquiv.refl : R ≃ₐ[K] R)).toRingEquiv).trans f.symm

theorem cancel_lift (σ : L ≃ₐ[K] L) (x : L ⊗[E] (E ⊗[K] R)) :
    cancelBaseChange K E L L R (lift E σ x) =
      permute σ (cancelBaseChange K E L L R x) :=
  (cancelBaseChange K E L L R).apply_symm_apply _

theorem lift_smul (σ : L ≃ₐ[K] L) (c : L) (x : L ⊗[E] (E ⊗[K] R)) :
    lift E σ (c • x) = σ c • lift E σ x := by
  apply (cancelBaseChange K E L L R).injective
  rw [cancel_lift,map_smul,permute_smul,map_smul,cancel_lift]

theorem lift_tmul (h : ∀ c, σ (algebraMap E L c) = algebraMap E L (τ c))
    (c : L) (x : E ⊗[K] R) : lift E σ (c ⊗ₜ[E] x) = σ c ⊗ₜ[E] permute τ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [TensorProduct.tmul_add,map_add,hx,hy,map_add,TensorProduct.tmul_add]
  | tmul b r =>
    apply (cancelBaseChange K E L L R).injective
    rw [cancel_lift,cancelBaseChange_tmul,permute_tmul,permute_tmul,cancelBaseChange_tmul,
      Algebra.smul_def,Algebra.smul_def,map_mul,h]

def move (G : AffineGroup K A) (E : Type) [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (σ : L ≃ₐ[K] L) :
    HeightConjugate.Move σ ((G.extendField E).extendField L) where
  coeff := lift E σ
  scalar c := by
    rw [Algebra.algebraMap_eq_smul_one,lift_smul,map_one,Algebra.algebraMap_eq_smul_one]
  points := let p := (G.towerIso E L).points L
            (p.symm.trans (HeightConjugate.action G σ).points).trans p
  eval g a := by
    let f := cancelBaseChange K E L L A
    let m := HeightConjugate.action G σ
    let x := (G.towerIso E L).inv.point g
    change (m.points x).eval (cancelBaseChange K E L L A (lift E σ a)) = _
    rw [cancel_lift]
    change (m.points x).eval (m.coeff (f a)) = _
    rw [m.eval]
    change σ (g.eval (f.symm (f a))) = _
    rw [AlgEquiv.symm_apply_apply]

theorem move_point (σ : L ≃ₐ[K] L) (g : ((G.extendField E).extendField L).Point L) :
    (move G E σ).points g =
      (G.towerIso E L).hom.point
        (Geometric.transfer G σ.toAlgHom ((G.towerIso E L).inv.point g)) := rfl

end
end PhaseTwo.CartanStar
