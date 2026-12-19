import CharTwo.UntwistPoints

/-!
# Tensor comparison for inverse scalar change

After restriction along relative Frobenius the two coactions agree
on every pure tensor, and on specializing to each rational point.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct AffineGroup Relative
variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}


namespace AffineGroup

open AlgebraAction
variable (G) (B : Type) [CommRing B] [Algebra K B]

def untwistTensor : Untwist K B ⊗[K] A →ₐ[K] Untwist K (B ⊗[K] Twist K A) :=
  productMap (Untwist.forward (includeLeft : B →ₐ[K] B ⊗[K] Twist K A))
    (G.untwistPoint _ (⟨includeRight⟩ : G.frobeniusTwist.Point (B ⊗[K] Twist K A))).eval

variable {B}

theorem untwistTensor_tmul (b : Untwist K B) (a : A) :
    G.untwistTensor B (b ⊗ₜ[K] a) = Untwist.of K _ (b.val ⊗ₜ[K] gen K A a) := by
  rw [untwistTensor,productMap_apply_tmul,Untwist.forward_apply,G.untwistPoint_eval,← map_mul]
  change Untwist.of K _ ((b.val ⊗ₜ[K] (1 : Twist K A)) * ((1 : B) ⊗ₜ[K] gen K A a)) = _
  rw [tmul_mul_tmul,mul_one,one_mul]

theorem untwistTensor_specialize (g : G.Point K) (t : Untwist K B ⊗[K] A) :
    specialize B g (liftRight B G.relativeFrobenius.pull (Untwist.val (G.untwistTensor B t))) =
      Untwist.val (specialize (Untwist K B) g t) := by
  induction t using TensorProduct.inductionOn with
  | add t r ht hr =>
    simp only [Untwist.val,map_add] at ht hr ⊢
    rw [ht,hr]
  | tmul b a =>
    rw [G.untwistTensor_tmul,Untwist.val_of,liftRight,Algebra.TensorProduct.map_tmul,
        G.relativeFrobenius_gen,specialize_simple,specialize_simple,Untwist.val_smul,map_pow]
    rfl

theorem untwistTensor_eval (p : B →ₐ[K] R) (g : G.frobeniusTwist.Point R)
    (t : Untwist K B ⊗[K] A) :
    Untwist.forward (productMap p g.eval) (G.untwistTensor B t) =
      productMap (Untwist.forward p) (G.untwistPoint R g).eval t := by
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,ht,hr]
  | tmul b a =>
    rw [G.untwistTensor_tmul,Untwist.forward_apply,Untwist.val_of,productMap_apply_tmul,
      productMap_apply_tmul,Untwist.forward_apply,G.untwistPoint_eval,map_mul]

variable (B : Type) [CommRing B] [Algebra K B]

theorem untwistTensor_surjective : Function.Surjective (G.untwistTensor B) := by
  intro t
  obtain ⟨t,rfl⟩ := (Untwist.of K (B ⊗[K] Twist K A)).surjective t
  apply (AlgHom.mem_range _).mp
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => rw [map_add]; exact (G.untwistTensor B).range.add_mem ht hr
  | tmul b y =>
    induction y using Relative.induction K A generalizing b with
    | hg a => exact ⟨Untwist.of K B b ⊗ₜ[K] a,G.untwistTensor_tmul _ _⟩
    | ha x y hx hy =>
      rw [TensorProduct.tmul_add,map_add]
      exact (G.untwistTensor B).range.add_mem (hx b) (hy b)
    | hs c y hy =>
      rw [← TensorProduct.smul_tmul]
      exact hy _

theorem untwistTensor_injective (hd : G.separating) :
    Function.Injective (G.untwistTensor B) := by
  intro t r h
  apply hd.specialize_ext
  intro g
  apply (Untwist.of K B).symm.injective
  change Untwist.val _ = Untwist.val _
  rw [← G.untwistTensor_specialize,← G.untwistTensor_specialize,h]

def untwistTensorEquiv (hd : G.separating) :
    Untwist K B ⊗[K] A ≃ₐ[K] Untwist K (B ⊗[K] Twist K A) :=
  AlgEquiv.ofBijective _ ⟨G.untwistTensor_injective B hd,G.untwistTensor_surjective B⟩

end AffineGroup
end
end CharTwo

