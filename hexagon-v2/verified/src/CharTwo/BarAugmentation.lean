import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! The augmentation ideal as a nonunital algebra. The construction does
not require the augmented algebra to be commutative. -/

namespace CharTwo.Bar

noncomputable section
variable {K : Type*} [Field K] {A B C : Type*}
  [Ring A] [Ring B] [Ring C] [Algebra K A] [Algebra K B] [Algebra K C]

def augmentationIdeal (ε : A →ₐ[K] K) : NonUnitalSubalgebra K A where
  carrier := {x | ε x = 0}
  zero_mem' := map_zero ε
  add_mem' {x y} hx hy := (map_add ε x y).trans (by rw [show ε x = 0 from hx, show ε y = 0 from hy, zero_add])
  smul_mem' c {x} hx := (map_smul ε c x).trans (by rw [show ε x = 0 from hx, smul_zero])
  mul_mem' {x y} hx _ := (map_mul ε x y).trans (by rw [show ε x = 0 from hx, zero_mul])

@[simp] theorem mem_augmentationIdeal (ε : A →ₐ[K] K) (a : A) :
    a ∈ augmentationIdeal ε ↔ ε a = 0 := Iff.rfl

variable {ε : A →ₐ[K] K} {η : B →ₐ[K] K} {θ : C →ₐ[K] K}

def augmentationMap (f : A →ₐ[K] B) (hf : ∀ a, η (f a) = ε a) :
    augmentationIdeal ε →ₙₐ[K] augmentationIdeal η where
  toFun a := ⟨f a, (hf a).trans a.property⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.val b.val)
  map_smul' c a := Subtype.ext (map_smul f c a.val)
  map_mul' a b := Subtype.ext (map_mul f a.val b.val)

@[simp] theorem augmentationMap_apply (f : A →ₐ[K] B) (hf : ∀ a, η (f a) = ε a)
    (a : augmentationIdeal ε) : (augmentationMap f hf a).val = f a := rfl

@[simp] theorem augmentationMap_id (ε : A →ₐ[K] K) :
    augmentationMap (ε := ε) (η := ε) (AlgHom.id K A) (fun _ => rfl) =
      NonUnitalAlgHom.id K (augmentationIdeal ε) := rfl

theorem augmentationMap_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C)
    (hf : ∀ a, η (f a) = ε a) (hg : ∀ b, θ (g b) = η b) :
    augmentationMap (ε := ε) (η := θ) (g.comp f) (fun a => (hg (f a)).trans (hf a)) =
      (augmentationMap g hg).comp (augmentationMap f hf) := rfl


end
end CharTwo.Bar
