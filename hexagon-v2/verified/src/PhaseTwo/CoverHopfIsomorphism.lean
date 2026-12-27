import PhaseTwo.CoverHopfGroup

/-! # The scalar extension of the descended group is the given group -/

namespace PhaseTwo.CoverHopf
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B R : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {i : R →ₐ[K] B}


section Isomorphisms
variable {C : Type} [CommRing C] [Algebra L C] {Z : AffineGroup L C}

def isoOfComul (f : C ≃ₐ[L] B)
    (h : ∀ c, Y.Δ (f c) = Algebra.TensorProduct.map f.toAlgHom f.toAlgHom (Z.Δ c)) :
    Y.Isomorphism Z where
  hom := Hom.ofComul f.toAlgHom h
  inv := Hom.ofComul f.symm.toAlgHom fun b => by
    obtain ⟨c,rfl⟩ := f.surjective b
    change Z.Δ (f.symm (f c)) = _
    rw [AlgEquiv.symm_apply_apply,h]
    generalize Z.Δ c = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,← hx,← hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul]
      exact (congrArg₂ (fun x y : C => x ⊗ₜ[L] y)
        (f.symm_apply_apply x) (f.symm_apply_apply y)).symm
  left := Hom.ext (AlgHom.ext (fun b => f.apply_symm_apply b))
  right := Hom.ext (AlgHom.ext (fun c => f.symm_apply_apply c))

end Isomorphisms

namespace Data
variable (d : Data π i)

theorem extends_one (r : R) : d.extends_.equiv (1 ⊗ₜ[K] r) = i r := d.extends_.equiv_one r

theorem extends_tensor (z : R ⊗[K] R) :
    Algebra.TensorProduct.map d.extends_.equiv.toAlgHom d.extends_.equiv.toAlgHom
      (Scalar.tensor K L R R z) = tensor (L := L) i z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    rw [Scalar.tensor_tmul,Algebra.TensorProduct.map_tmul,tensor_tmul]
    exact congrArg₂ (fun x y : B => x ⊗ₜ[L] y) (d.extends_one x) (d.extends_one y)

def iso : Y.Isomorphism (d.group.extendField L) :=
  isoOfComul d.extends_.equiv fun x => by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul c r =>
      rw [← Scalar.smul_one,map_smul,map_smul,map_smul,map_smul,
        d.group.extendField_Δ,d.extends_one,d.extends_tensor]
      exact congrArg (c • ·) (d.delta_apply r).symm

theorem iso_pull (r : R) : d.iso.hom.pull (1 ⊗ₜ[K] r) = i r := d.extends_one r

theorem commute : (d.cover.scalarExtension L).comp d.iso.hom = π := by
  apply Hom.ext
  apply Scalar.ext L
  intro a
  rw [Hom.comp_pull,Hom.scalarExtension_pull,d.iso_pull,d.cover_pull]

end Data


end
end PhaseTwo.CoverHopf
