import PhaseTwo.CoverDatum

/-!
# The cocycle identity over the full triple tensor product
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

def tensorMap {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (L : Type) [Field L] [Algebra K L] (g : R →ₐ[K] S) :
    L ⊗[K] R →ₐ[L] L ⊗[K] S :=
  Algebra.TensorProduct.map (AlgHom.id L L) g

theorem tensorMap_tmul {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (L : Type) [Field L] [Algebra K L] (g : R →ₐ[K] S) (l : L) (x : R) :
    tensorMap L g (l ⊗ₜ[K] x) = l ⊗ₜ[K] g x :=
  Algebra.TensorProduct.map_tmul _ _ _ _

theorem specialize_smul (τ : L ≃ₐ[K] L) (c : L) (x : L ⊗[K] B) :
    specialize τ B (algebraMap L (L ⊗[K] B) c * x) =
      algebraMap L B (τ c) * specialize τ B x := by
  rw [map_mul]
  exact congrArg (· * _) (specialize_left τ c)

theorem twice_right (σ τ : L ≃ₐ[K] L) (z : L ⊗[K] B) :
    specialize τ B (specialize σ (L ⊗[K] B)
      (tensorMap L (includeRight : B →ₐ[K] L ⊗[K] B) z)) =
      specialize (σ.trans τ) B z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]
  | tmul l b =>
    rw [tensorMap_tmul,specialize_tmul,specialize_smul,includeRight_apply,specialize_right,
      specialize_tmul]
    rfl

namespace Datum
variable (d : Datum π)

theorem twice_action (σ τ : L ≃ₐ[K] L) (z : L ⊗[K] B) :
    specialize τ B (specialize σ (L ⊗[K] B)
      (tensorMap L (d.δ.restrictScalars K) z)) =
      (d.action τ).auto (specialize σ B z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add,map_add]
  | tmul l b =>
    rw [tensorMap_tmul,specialize_tmul,specialize_smul,AlgHom.restrictScalars_apply,d.eval,
      specialize_tmul,map_mul,(d.action τ).scalar]

theorem cocycle_over :
    ((tensorMap L (d.δ.restrictScalars K)).comp d.δ).comp π.pull =
      ((tensorMap L (includeRight : B →ₐ[K] L ⊗[K] B)).comp d.δ).comp π.pull := by
  rw [AlgHom.comp_assoc,AlgHom.comp_assoc,d.over]
  apply Algebra.TensorProduct.ext'
  intro l a
  rw [AlgHom.comp_apply,AlgHom.comp_apply,changed_tmul,tensorMap_tmul,tensorMap_tmul,
    AlgHom.restrictScalars_apply,d.base,includeRight_apply]

variable [Normal K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]

theorem cocycle (hπ : SchemeCover π) (hp : Etale.Certificate π.pull) (b : B) :
    tensorMap L (d.δ.restrictScalars K) (d.δ b) =
      tensorMap L (includeRight : B →ₐ[K] L ⊗[K] B) (d.δ b) := by
  refine DFunLike.congr_fun (unique_nil hp d.cocycle_over ?_) b
  intro x
  apply nil_detect
  intro σ
  rw [map_sub]
  apply nil_difference
  intro τ
  rw [AlgHom.comp_apply,AlgHom.comp_apply,d.twice_action,twice_right,d.eval,d.eval]
  exact action_mul hπ _ _ _ _

end Datum
end
end PhaseTwo.CoverField
