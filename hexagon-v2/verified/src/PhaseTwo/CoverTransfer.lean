import PhaseTwo.CoverFixed

/-!
# Transferring points of the covering group

Field evaluations of the tensor product recover the inverse action of
the scalar automorphisms. The étale uniqueness lemma then promotes the
multiplication law to the possibly nonreduced tensor product.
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

variable {D : Type} [CommRing D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]

theorem specialize_map (σ : L ≃ₐ[K] L) (p : B →ₐ[L] D) (z : L ⊗[K] B) :
    specialize σ D (tensorMap L (p.restrictScalars K) z) = p (specialize σ B z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul l b => rw [tensorMap_tmul,specialize_tmul,specialize_tmul,map_mul,p.commutes]; rfl

def test (σ : L ≃ₐ[K] L) (p : D →ₐ[L] L) : L ⊗[K] D →ₐ[L] L :=
  Scalar.extend L (σ.symm.toAlgHom.comp (p.restrictScalars K))

theorem test_apply (σ : L ≃ₐ[K] L) (p : D →ₐ[L] L) (z : L ⊗[K] D) :
    test σ p z = σ.symm (p (specialize σ D z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,map_add,map_add,map_add]
  | tmul l b =>
    rw [test,Scalar.extend_tmul,specialize_tmul,map_mul,p.commutes,
      Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,map_mul,σ.symm_apply_apply]
    rfl

def Separated (L D : Type) [Field L] [CommRing D] [Algebra L D] : Prop :=
  ∀ x y : D, (∀ p : D →ₐ[L] L, p x = p y) → x = y

namespace Datum
variable (d : Datum π)

def transfer (x : Y.Point D) : Y.Point (L ⊗[K] D) :=
  ⟨(tensorMap L (x.eval.restrictScalars K)).comp d.δ⟩

theorem transfer_eval (x : Y.Point D) (b : B) :
    (d.transfer x).eval b = tensorMap L (x.eval.restrictScalars K) (d.δ b) := rfl

theorem transfer_fixed (x : Y.Point D) (b : d.fixed) :
    (d.transfer x).eval (d.fixed.val b) = 1 ⊗ₜ[K] x.eval (d.fixed.val b) := by
  rw [transfer_eval,fixed_map,tensorMap_tmul]
  rfl

theorem transfer_base (x : Y.Point D) :
    H.restrictPoint L (L ⊗[K] D) (π.point (d.transfer x)) =
      Point.extend (includeRight : D →ₐ[K] L ⊗[K] D) (H.restrictPoint L D (π.point x)) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [H.restrictPoint_eval,Hom.point_eval,transfer_eval,d.base,tensorMap_tmul]
  rfl

theorem transfer_test (σ : L ≃ₐ[K] L) (p : D →ₐ[L] L) (x : Y.Point D) :
    Point.extend (test σ p) (d.transfer x) =
      (d.action σ).points.symm (Point.extend p x) := by
  let t := d.action σ
  apply Point.ext
  apply AlgHom.ext
  intro b
  change test σ p ((d.transfer x).eval b) = (t.points.symm (Point.extend p x)).eval b
  rw [test_apply,transfer_eval,specialize_map,d.eval]
  apply σ.injective
  rw [σ.apply_symm_apply,← t.eval,t.points.apply_symm_apply]
  rfl

variable [Normal K L]

omit [Algebra K B] [IsScalarTower K L B] in
theorem point_test_ext (hp : Etale.Certificate π.pull) (hD : Separated L D)
    {x y : Y.Point (L ⊗[K] D)} (he : π.point x = π.point y)
    (h : ∀ (σ : L ≃ₐ[K] L) (p : D →ₐ[L] L),
      Point.extend (test σ p) x = Point.extend (test σ p) y) : x = y := by
  apply Point.ext
  refine unique_nil hp (congrArg Point.eval he) ?_
  intro b
  apply nil_difference
  intro σ
  apply hD
  intro p
  apply σ.symm.injective
  rw [← test_apply,← test_apply]
  exact congrArg (fun x : Y.Point L => x.eval b) (h σ p)

def transferHom (hp : Etale.Certificate π.pull) (hD : Separated L D) :
    Y.Point D →* Y.Point (L ⊗[K] D) where
  toFun := d.transfer
  map_one' := by
    apply point_test_ext hp hD
    · apply (H.restrictPoint L (L ⊗[K] D)).injective
      rw [d.transfer_base,map_one,map_one,map_one,map_one,map_one]
    intro σ p
    rw [d.transfer_test,map_one,map_one,map_one]
  map_mul' x y := by
    apply point_test_ext hp hD
    · apply (H.restrictPoint L (L ⊗[K] D)).injective
      rw [d.transfer_base,map_mul,map_mul,map_mul,map_mul,map_mul,d.transfer_base,d.transfer_base]
    intro σ p
    rw [d.transfer_test,map_mul,map_mul,map_mul,d.transfer_test,d.transfer_test]

end Datum
end
end PhaseTwo.CoverField
