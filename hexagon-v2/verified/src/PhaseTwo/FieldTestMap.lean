import PhaseTwo.FieldTest
import CharTwo.VertexRationalExact

/-! # Transporting algebra maps between prescribed scalar extensions -/
namespace PhaseTwo.FieldTest
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K L B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {R : Type} [CommRing R] [Algebra L R]
variable {D E : Type} [CommRing D] [Algebra K D] [CommRing E] [Algebra L E]
    {k : D →+* E} (w : Scalar.Extends K L k)

def map (f : B →ₐ[K] D) : C →ₐ[L] E :=
  w.equiv.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id L L) f).comp h.equiv.symm.toAlgHom)

theorem map_apply (f : B →ₐ[K] D) (b : B) : map h w f (j b) = k (f b) := by
  change w.equiv (Algebra.TensorProduct.map (AlgHom.id L L) f (h.equiv.symm (j b))) = _
  rw [← h.equiv_one,AlgEquiv.symm_apply_apply,Algebra.TensorProduct.map_tmul]
  exact w.equiv_one _

theorem map_injective {f : B →ₐ[K] D} (hi : Function.Injective f) :
    Function.Injective (map h w f) := by
  let z := Algebra.TensorProduct.map (AlgHom.id L L) f
  have hz (x : L ⊗[K] B) : z x = f.toLinearMap.baseChange L x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul c b =>
      unfold z
      rw [Algebra.TensorProduct.map_tmul,LinearMap.baseChange_tmul]
      rfl
  have hinj : Function.Injective z := by
    intro x y e
    rw [hz,hz] at e
    exact Representation.injective_test L (f := f.toLinearMap) hi e
  exact w.equiv.injective.comp (hinj.comp h.equiv.symm.injective)

variable [Algebra K R] [IsScalarTower K L R]

theorem point_map (f : B →ₐ[K] D) (p : E →ₐ[L] R) :
    h.point (p.comp (map h w f)) = (w.point p).comp f := by
  apply AlgHom.ext
  intro b
  rw [Scalar.Extends.point_apply,AlgHom.comp_apply,map_apply]
  rfl

end
end PhaseTwo.FieldTest
