import PhaseTwo.CoverRange
import PhaseTwo.CoverCommutator

/-!
# Extending a multiplicative transfer to every test algebra

The extension field is allowed to be inseparable. Separation after
tensoring uses its vector space dual over the ground field. Applying
the result to the generic pair gives the multiplication law for arbitrary
test algebras, including the double scalar tensor product.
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
    {π : Y.Hom (H.extendField L)}

theorem tensor_detect {ι R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (p : ι → R →ₐ[K] S) (hp : ∀ x y : R, (∀ i, p i x = p i y) → x = y)
    {x y : L ⊗[K] R} (h : ∀ i, tensorMap L (p i) x = tensorMap L (p i) y) : x = y := by
  apply slice_ext
  intro u
  apply hp
  intro i
  rw [← slice_tensorMap,← slice_tensorMap,h]

variable {D : Type} [CommRing D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]

namespace Datum
variable (d : Datum π)

theorem transfer_map {E : Type} [CommRing E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    (x : Y.Point D) (p : D →ₐ[L] E) :
    Point.extend (tensorMap L (p.restrictScalars K)) (d.transfer x) =
      d.transfer (Point.extend p x) := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  change tensorMap L (p.restrictScalars K) ((d.transfer x).eval b) = _
  rw [transfer_eval,transfer_eval]
  generalize d.δ b = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul l a => rw [tensorMap_tmul,tensorMap_tmul,tensorMap_tmul]; rfl

theorem transfer_mul_of_sep (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y)
    (hD : Separated L D) (x y : Y.Point D) :
    d.transfer (x*y) = d.transfer x * d.transfer y := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  refine tensor_detect (fun p : D →ₐ[L] L => p.restrictScalars K) hD ?_
  intro p
  let q := tensorMap L (p.restrictScalars K)
  have he : Point.extend q (d.transfer (x*y)) =
      Point.extend q (d.transfer x * d.transfer y) := by
    unfold q
    rw [transfer_map,map_mul,map_mul,transfer_map,transfer_map,hm]
  exact congrArg (fun z => z.eval b) he

variable [Algebra.FiniteType L B] [IsAlgClosed L] [CharP L 2]

theorem perfect_transfer_mul (hπ : SchemeCover π)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y)
    (x y : Y.Point D) : d.transfer (x*y) = d.transfer x * d.transfer y := by
  let u : Y.Point (B ⊗[L] B) := ⟨includeLeft⟩
  let v : Y.Point (B ⊗[L] B) := ⟨includeRight⟩
  let p := productMap x.eval y.eval
  have hx : Point.extend p u = x := Point.ext (AlgHom.ext (product_left x.eval y.eval))
  have hy : Point.extend p v = y := Point.ext (AlgHom.ext (product_right x.eval y.eval))
  have h := d.transfer_mul_of_sep hm (separated_square (Y.separating_of_smooth hπ.reductive.smooth)) u v
  have he := congrArg (Point.extend (tensorMap L (p.restrictScalars K))) h
  rwa [transfer_map,map_mul,map_mul,transfer_map,transfer_map,hx,hy] at he

def perfect_transfer (hπ : SchemeCover π)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y) :
    Y.Point D →* Y.Point (L ⊗[K] D) where
  toFun := d.transfer
  map_mul' := d.perfect_transfer_mul hπ hm
  map_one' := by
    have h := d.perfect_transfer_mul hπ hm (1 : Y.Point D) 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)

end Datum
end
end PhaseTwo.CoverField
