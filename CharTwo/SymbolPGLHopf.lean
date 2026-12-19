import CharTwo.SymbolPGLCoordinates
import CharTwo.GroupReconstruction

/-! # Restricting Hopf operations through an injective coordinate homomorphism -/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup Algebra.TensorProduct
open scoped TensorProduct

local notation "tmap" => Algebra.TensorProduct.map
local notation "tassoc" => Algebra.TensorProduct.assoc

variable {K U V W Y : Type} [Field K] [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
  [CommRing W] [Algebra K W] [CommRing Y] [Algebra K Y]

theorem tensor_injective {f : U →ₐ[K] V} {g : W →ₐ[K] Y}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (tmap f g) := by
  obtain ⟨p,hp⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨q,hq⟩ := g.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  apply Function.LeftInverse.injective (g := TensorProduct.map p q)
  intro z
  change TensorProduct.map p q (TensorProduct.map f.toLinearMap g.toLinearMap z) = z
  rw [←LinearMap.comp_apply,←TensorProduct.map_comp,hp,hq,TensorProduct.map_id,
    LinearMap.id_apply]

def hopfSub (H : AffineGroup K V) (p : U →ₐ[K] V) (hp : Function.Injective p)
    (δ : U →ₐ[K] U ⊗[K] U) (s : U →ₐ[K] U)
    (hδ : ∀ z, H.Δ (p z) = tmap p p (δ z))
    (hs : ∀ z, H.σ (p z) = p (s z)) : AffineGroup K U where
  Δ := δ
  ε := H.ε.comp p
  σ := s
  coassoc z := by
    apply tensor_injective hp (tensor_injective hp hp)
    calc
      _ = tassoc K K K V V V (tmap H.Δ (AlgHom.id K V) (H.Δ (p z))) := by
        rw [hδ]
        generalize δ z = t
        induction t using TensorProduct.inductionOn with
        | add t u ht hu => simp only [map_add,ht,hu]
        | tmul x y =>
          rw [map_tmul,map_tmul,map_tmul,hδ,AlgHom.id_apply,AlgHom.id_apply]
          generalize δ x = t
          induction t using TensorProduct.inductionOn with
          | add t u ht hu => simp only [map_add,TensorProduct.add_tmul,ht,hu]
          | tmul x y => simp only [map_tmul,assoc_tmul]
      _ = tmap (AlgHom.id K V) H.Δ (H.Δ (p z)) := H.coassoc _
      _ = _ := by
        rw [hδ]
        generalize δ z = t
        induction t using TensorProduct.inductionOn with
        | add t u ht hu => simp only [map_add,ht,hu]
        | tmul x y => simp only [map_tmul,AlgHom.id_apply,hδ]
  counit_left z := by
    apply hp
    conv_rhs => rw [← H.counit_left (p z),hδ]
    generalize δ z = t
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add,ht,hu]
    | tmul x y =>
      rw [map_tmul,productMap_apply_tmul,productMap_apply_tmul,map_mul,AlgHom.comp_apply,
        AlgHom.comp_apply,AlgHom.comp_apply]
      exact congrArg (· * p y) (p.commutes _)
  counit_right z := by
    apply hp
    conv_rhs => rw [← H.counit_right (p z),hδ]
    generalize δ z = t
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add,ht,hu]
    | tmul x y =>
      rw [map_tmul,productMap_apply_tmul,productMap_apply_tmul,map_mul,AlgHom.comp_apply,
        AlgHom.comp_apply,AlgHom.comp_apply]
      exact congrArg (p x * ·) (p.commutes _)
  antipode z := by
    apply hp
    rw [AlgHom.commutes,AlgHom.comp_apply,←H.antipode,hδ]
    generalize δ z = t
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add,ht,hu]
    | tmul x y => rw [map_tmul,productMap_apply_tmul,productMap_apply_tmul,hs,map_mul]; rfl

end
end CharTwo.PGL2
