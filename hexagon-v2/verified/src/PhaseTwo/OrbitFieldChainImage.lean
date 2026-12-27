import PhaseTwo.OrbitFieldChainRight

/-! # The scheme-theoretic image subgroup of an affine group homomorphism -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {H : AffineGroup K B} (f : G.Hom H)
local notation "tmap" => Algebra.TensorProduct.map


theorem tensor_injective {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p : B →ₐ[K] A} {q : C →ₐ[K] D} (hp : Function.Injective p) (hq : Function.Injective q) :
    Function.Injective (tmap p q) := by
  obtain ⟨u,hu⟩ := p.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hp)
  obtain ⟨v,hv⟩ := q.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hq)
  apply Function.LeftInverse.injective (g := TensorProduct.map u v)
  intro z
  change TensorProduct.map u v (TensorProduct.map p.toLinearMap q.toLinearMap z) = z
  rw [← LinearMap.comp_apply,← TensorProduct.map_comp,hu,hv,TensorProduct.map_id,LinearMap.id_apply]

abbrev imageIdeal : Ideal B := RingHom.ker f.pull.toRingHom

abbrev projection : B →ₐ[K] (B ⧸ imageIdeal f) := Ideal.Quotient.mkₐ K (imageIdeal f)

def factor : (B ⧸ imageIdeal f) →ₐ[K] A :=
  Ideal.Quotient.liftₐ (imageIdeal f) f.pull fun _ h => h

theorem factor_apply (b : B) : factor f (projection f b) = f.pull b := rfl

theorem factor_injective : Function.Injective (factor f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (imageIdeal f) x
  intro hb
  change Ideal.Quotient.mk (imageIdeal f) b = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hb

theorem image_comul (b : B) (hb : b ∈ imageIdeal f) :
    tmap (projection f) (projection f) (H.Δ b) = 0 := by
  apply tensor_injective (factor_injective f) (factor_injective f)
  have e (t : B ⊗[K] B) :
      tmap (factor f) (factor f) (tmap (projection f) (projection f) t) = tmap f.pull f.pull t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y => rw [map_tmul,map_tmul,map_tmul,factor_apply,factor_apply]
  rw [e,← f.comul,show f.pull b = 0 from hb,map_zero,map_zero]

theorem image_counit (b : B) (hb : b ∈ imageIdeal f) : H.ε b = 0 := by
  rw [← f.counit,show f.pull b = 0 from hb,map_zero]

theorem image_inv (b : B) (hb : b ∈ imageIdeal f) : projection f (H.σ b) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change f.pull (H.σ b) = 0
  rw [f.inv,show f.pull b = 0 from hb,map_zero]

def imageGroup : AffineGroup K (B ⧸ imageIdeal f) :=
  H.quotientGroup (projection f) (Ideal.Quotient.mkₐ_surjective _ _)
    (Ideal.Quotient.liftₐ _ ((tmap (projection f) (projection f)).comp H.Δ) (image_comul f))
    (Ideal.Quotient.liftₐ _ H.ε (image_counit f))
    (Ideal.Quotient.liftₐ _ ((projection f).comp H.σ) (image_inv f))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def imageInclusion : (imageGroup f).Hom H := Hom.ofComul (projection f) fun _ => rfl

theorem image_closed : (imageInclusion f).ClosedImmersion := Ideal.Quotient.mkₐ_surjective _ _

def schemeImage : H.SubgroupEquations := (image_closed f).equations

theorem schemeImage_ideal : (schemeImage f).ideal = imageIdeal f :=
  Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem

def dominant : G.Hom (imageGroup f) := Hom.ofComul (factor f) (by
  intro x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (imageIdeal f) x
  change G.Δ (f.pull b) = tmap _ _ (tmap (projection f) (projection f) (H.Δ b))
  rw [f.comul]
  generalize H.Δ b = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x y => rw [map_tmul,map_tmul,map_tmul,factor_apply,factor_apply])

theorem dominant_comp : (imageInclusion f).comp (dominant f) = f :=
  Hom.ext (AlgHom.ext (factor_apply f))

end
end PhaseTwo.OrbitFieldChain
