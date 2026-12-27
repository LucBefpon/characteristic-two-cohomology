import CharTwo.ChangeCoordinates
import CharTwo.ScalarGroup

/-!
# Iterated extension of the base field

For K → L → M, the comparison between the two resulting groups over M
is the identity on the original coordinates. It agrees on points with
successive restriction of scalars, including points with nilpotent
coefficients. No smoothness or separability is required.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
  (L M : Type) [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- Cancel the intermediate base change in the pullback. -/
def towerForward : (G.extendField M).Hom ((G.extendField L).extendField M) where
  pull := (cancelBaseChange K L M M A).toAlgHom
  product := by
    intro S _ _ x y
    let _ : Algebra K S := Algebra.compHom S (algebraMap K M)
    let _ : Algebra L S := Algebra.compHom S (algebraMap L M)
    let _ := IsScalarTower.of_compHom K M S
    let _ := IsScalarTower.of_compHom L M S
    let _ := IsScalarTower.to₁₂₄ K L M S
    let φ := ((G.extendField L).restrictPoint M S).trans (G.restrictPoint L S)
    let t (z : (G.extendField M).Point S) : ((G.extendField L).extendField M).Point S :=
      ⟨z.eval.comp (cancelBaseChange K L M M A).toAlgHom⟩
    have h (z : (G.extendField M).Point S) : φ (t z) = G.restrictPoint M S z := by
      apply Point.ext
      apply AlgHom.ext
      intro a
      change z.eval (cancelBaseChange K L M M A ((1 : M) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] a))) = _
      rw [cancelBaseChange_tmul,one_smul]
      rfl
    change t (x*y) = t x * t y
    apply φ.injective
    rw [map_mul,h,h,h,map_mul]

/-- The inverse map inserts a unit in the intermediate tensor factor. -/
def towerBackward : ((G.extendField L).extendField M).Hom (G.extendField M) where
  pull := (cancelBaseChange K L M M A).symm.toAlgHom
  product := by
    intro S _ _ x y
    let _ : Algebra K S := Algebra.compHom S (algebraMap K M)
    let _ : Algebra L S := Algebra.compHom S (algebraMap L M)
    let _ := IsScalarTower.of_compHom K M S
    let _ := IsScalarTower.of_compHom L M S
    let _ := IsScalarTower.to₁₂₄ K L M S
    let φ := ((G.extendField L).restrictPoint M S).trans (G.restrictPoint L S)
    let t (z : ((G.extendField L).extendField M).Point S) : (G.extendField M).Point S :=
      ⟨z.eval.comp (cancelBaseChange K L M M A).symm.toAlgHom⟩
    have h (z : ((G.extendField L).extendField M).Point S) : G.restrictPoint M S (t z) = φ z := by
      apply Point.ext
      apply AlgHom.ext
      intro a
      change z.eval ((cancelBaseChange K L M M A).symm ((1 : M) ⊗ₜ[K] a)) = _
      rw [cancelBaseChange_symm_tmul]
      rfl
    change t (x*y) = t x * t y
    apply (G.restrictPoint M S).injective
    rw [map_mul,h,h,h,map_mul]

def towerIso : (G.extendField M).Isomorphism ((G.extendField L).extendField M) where
  hom := G.towerForward L M
  inv := G.towerBackward L M
  left := Hom.ext (AlgHom.ext fun x => (cancelBaseChange K L M M A).apply_symm_apply x)
  right := Hom.ext (AlgHom.ext fun x => (cancelBaseChange K L M M A).symm_apply_apply x)

theorem towerIso_pull (c : M) (d : L) (a : A) :
    (G.towerIso L M).hom.pull (c ⊗ₜ[L] (d ⊗ₜ[K] a)) = (d • c) ⊗ₜ[K] a :=
  cancelBaseChange_tmul K L M M A c d a

theorem towerIso_point {S : Type} [CommRing S] [Algebra M S] [Algebra L S] [Algebra K S]
    [IsScalarTower K M S] [IsScalarTower K L S] [IsScalarTower L M S]
    (x : (G.extendField M).Point S) :
    G.restrictPoint L S ((G.extendField L).restrictPoint M S ((G.towerIso L M).hom.point x)) =
      G.restrictPoint M S x := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [restrictPoint_eval,restrictPoint_eval,Hom.point_eval,G.towerIso_pull,one_smul]
  rfl

end
end CharTwo.AffineGroup

