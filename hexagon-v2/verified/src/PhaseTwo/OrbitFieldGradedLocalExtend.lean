import PhaseTwo.OrbitFieldGradedLocalTower

/-! # Extending and restricting actual algebra morphisms in a field tower -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open HeightField
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

def extend (L : Type) [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    (f : E ⊗[K] A →ₐ[E] E ⊗[K] B) : L ⊗[K] A →ₐ[L] L ⊗[K] B :=
  up_extends.equiv.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id L L) f).comp up_extends.equiv.symm.toAlgHom)

theorem extend_up (f : E ⊗[K] A →ₐ[E] E ⊗[K] B) (x : E ⊗[K] A) :
    extend L f (up K E L _ x) = up K E L _ (f x) := by
  let a := up_extends (K := K) (E := E) (L := L) (A := A)
  let b := up_extends (K := K) (E := E) (L := L) (A := B)
  change b.equiv (Algebra.TensorProduct.map (AlgHom.id L L) f (a.equiv.symm _)) = _
  rw [← a.equiv_one,a.equiv.symm_apply_apply,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
    b.equiv_one]

theorem restrict_exists (v : L ⊗[K] A →ₐ[L] L ⊗[K] B)
    (hz : ∀ x : E ⊗[K] A, ∃ y, v (up K E L _ x) = up K E L _ y) :
    ∃ u : E ⊗[K] A →ₐ[E] E ⊗[K] B, ∀ x, v (up K E L _ x) = up K E L _ (u x) := by
  choose f hf using hz
  have hi := (up_extends (K := K) (E := E) (L := L) (A := B)).injective
  refine ⟨{
    toFun := f
    map_zero' := hi (by rw [← hf,map_zero,map_zero,map_zero])
    map_one' := hi (by rw [← hf,map_one,map_one,map_one])
    map_add' x y := hi (by rw [← hf,map_add,map_add,map_add,hf,hf])
    map_mul' x y := hi (by rw [← hf,map_mul,map_mul,map_mul,hf,hf])
    commutes' c := hi (by rw [← hf,up_extends.scalar,up_extends.scalar,AlgHom.commutes])
  },hf⟩

end
end PhaseTwo.OrbitFieldGradedLocal
