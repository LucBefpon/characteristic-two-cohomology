import PhaseTwo.CoverHopfDef

/-! # Injectivity into products and triple products under scalar extension -/

namespace PhaseTwo.CoverHopf
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {R S B C : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing B] [Algebra L B] [Algebra K B] [IsScalarTower K L B]
    [CommRing C] [Algebra L C] [Algebra K C] [IsScalarTower K L C]
    {i : R →ₐ[K] B} {j : S →ₐ[K] C}


/-- Scalar extension commutes with tensor products, in the explicit
coordinate presentation used for the descended coproduct. -/
theorem tensor_extends (h : Scalar.Extends K L i.toRingHom)
    (k : Scalar.Extends K L j.toRingHom) :
    Scalar.Extends K L (Scalar.tmap L i j).toRingHom := by
  let a := (Algebra.TensorProduct.assoc K K L L R S).symm
  let b := (cancelBaseChange K L L (L ⊗[K] R) S).symm
  let c := Algebra.TensorProduct.congr h.equiv k.equiv
  refine ⟨(a.trans b).trans c,?_⟩
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.tmul_add,map_add,map_add,hx,hy]
  | tmul r s =>
    have ha : a (1 ⊗ₜ[K] (r ⊗ₜ[K] s)) = ((1 : L) ⊗ₜ[K] r) ⊗ₜ[K] s := by
      apply a.symm.injective
      rw [AlgEquiv.symm_apply_apply]
      exact (assoc_tmul K K L (T := L) (1 : L) r s).symm
    have hb : b (((1 : L) ⊗ₜ[K] r) ⊗ₜ[K] s) =
        ((1 : L) ⊗ₜ[K] r) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] s) := by
      apply b.symm.injective
      rw [AlgEquiv.symm_apply_apply]
      change _ = cancelBaseChange K L L (L ⊗[K] R) S _
      rw [cancelBaseChange_tmul,one_smul]
    change c (b (a ((1 : L) ⊗ₜ[K] (r ⊗ₜ[K] s)))) = Scalar.tmap L i j (r ⊗ₜ[K] s)
    rw [ha,hb,Scalar.tmap_tmul]
    change h.equiv (1 ⊗ₜ[K] r) ⊗ₜ[L] k.equiv (1 ⊗ₜ[K] s) = _
    rw [h.equiv_one,k.equiv_one]
    rfl

theorem square (h : Scalar.Extends K L i.toRingHom) :
    Scalar.Extends K L (tensor (L := L) i).toRingHom :=
  tensor_extends h h

theorem triple (h : Scalar.Extends K L i.toRingHom) :
    Function.Injective (Scalar.tmap L i (tensor (L := L) i)) :=
  (tensor_extends h (square h)).injective


end
end PhaseTwo.CoverHopf
