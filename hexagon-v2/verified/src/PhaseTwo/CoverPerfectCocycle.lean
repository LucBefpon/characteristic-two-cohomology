import PhaseTwo.CoverPerfectTransfer

/-!
# The perfect group forces the full cocycle equation

The two composites are group homomorphisms over the same target. Their
agreement on the perfect group of geometric points forces equality on
the entire triple tensor product by two applications of scalar separation.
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

namespace Datum
variable (d : Datum π)

theorem perfect_left (x : Y.Point L) (b : B) :
    tensorMap L ((tensorMap L (x.eval.restrictScalars K)).restrictScalars K)
      (tensorMap L (d.δ.restrictScalars K) (d.δ b)) =
      (d.transfer (d.transfer x)).eval b := by
  rw [transfer_eval]
  generalize d.δ b = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul l a => rw [tensorMap_tmul,tensorMap_tmul,tensorMap_tmul]; rfl

theorem perfect_right (x : Y.Point L) (b : B) :
    tensorMap L ((tensorMap L (x.eval.restrictScalars K)).restrictScalars K)
      (tensorMap L (includeRight : B →ₐ[K] L ⊗[K] B) (d.δ b)) =
      (Point.extend (tensorMap L (includeRight : L →ₐ[K] L ⊗[K] L)) (d.transfer x)).eval b := by
  change _ = tensorMap L (includeRight : L →ₐ[K] L ⊗[K] L) ((d.transfer x).eval b)
  rw [transfer_eval]
  generalize d.δ b = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul l a =>
    rw [tensorMap_tmul,tensorMap_tmul,AlgHom.restrictScalars_apply,includeRight_apply,
      tensorMap_tmul,tensorMap_tmul,tensorMap_tmul,includeRight_apply]

theorem perfect_over (x : Y.Point L) :
    π.point (d.transfer (d.transfer x)) =
      π.point (Point.extend (tensorMap L (includeRight : L →ₐ[K] L ⊗[K] L)) (d.transfer x)) := by
  apply Point.ext
  apply AlgHom.ext
  intro z
  rw [Hom.point_eval,Hom.point_eval,← d.perfect_left,← d.perfect_right]
  exact congrArg (tensorMap L ((tensorMap L (x.eval.restrictScalars K)).restrictScalars K))
    (DFunLike.congr_fun d.cocycle_over z)

variable [Algebra.FiniteType L B] [IsAlgClosed L] [CharP L 2]

theorem perfect_twice (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y) (x : Y.Point L) :
    d.transfer (d.transfer x) =
      Point.extend (tensorMap L (includeRight : L →ₐ[K] L ⊗[K] L)) (d.transfer x) := by
  let f := d.perfect_transfer hπ hm (D := L)
  let g := d.perfect_transfer hπ hm (D := L ⊗[K] L)
  let t := tensorMap L (includeRight : L →ₐ[K] L ⊗[K] L)
  have he : g.comp f = (Point.extend t).comp f :=
    CoverCommutator.unique hπ.isogeny hperf d.perfect_over
  exact DFunLike.congr_fun he x

theorem perfect_cocycle (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y) (b : B) :
    tensorMap L (d.δ.restrictScalars K) (d.δ b) =
      tensorMap L (includeRight : B →ₐ[K] L ⊗[K] B) (d.δ b) := by
  apply tensor_detect (fun x : Y.Point L => (tensorMap L (x.eval.restrictScalars K)).restrictScalars K)
  · intro a c h
    apply tensor_detect (fun x : Y.Point L => x.eval.restrictScalars K) _ h
    exact fun _ _ ht => Y.separating_of_smooth hπ.reductive.smooth ht
  intro x
  rw [d.perfect_left,d.perfect_right,d.perfect_twice hπ hperf hm]

end Datum
end
end PhaseTwo.CoverField
