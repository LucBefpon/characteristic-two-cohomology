import PhaseTwo.CoverCocycle
import CharTwo.ScalarExtension

/-!
# Effective descent of the coordinate algebra

The scalar coefficients of each descent image are fixed by the cocycle.
The identity specialization reconstructs every element from those
coefficients. Applying the descent map proves their independence.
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

theorem slice_tensorMap {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (f : R →ₐ[K] S) (u : L →ₗ[K] K) (x : L ⊗[K] R) :
    slice u (tensorMap L f x) = f (slice u x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul l a => rw [tensorMap_tmul,slice_tmul,slice_tmul,map_smul]

namespace Datum
variable (d : Datum π)

def fixed : Subalgebra K B :=
  AlgHom.equalizer (d.δ.restrictScalars K) (includeRight : B →ₐ[K] L ⊗[K] B)

theorem mem (b : B) : b ∈ d.fixed ↔ d.δ b = 1 ⊗ₜ[K] b := Iff.rfl

theorem fixed_map (b : d.fixed) : d.δ (d.fixed.val b) = 1 ⊗ₜ[K] d.fixed.val b := b.property

theorem independent (s : Finset (Scalar.Idx K L)) (v : Scalar.Idx K L → d.fixed)
    (h : ∑ k ∈ s, Scalar.basis K L k • d.fixed.val (v k) = 0) (j) (hj : j ∈ s) :
    v j = 0 := by
  have he := congrArg d.δ h
  rw [map_sum,map_zero] at he
  simp only [map_smul,d.fixed_map] at he
  exact Subtype.ext ((Scalar.Extends.original K L B).independent s (fun k => d.fixed.val (v k))
    he hj)

variable [Normal K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]

theorem part_fixed (hπ : SchemeCover π) (hp : Etale.Certificate π.pull)
    (b : B) (u : L →ₗ[K] K) : slice u (d.δ b) ∈ d.fixed := by
  have h := congrArg (slice u) (d.cocycle hπ hp b)
  rw [slice_tensorMap,slice_tensorMap] at h
  exact h

theorem expand (hπ : SchemeCover π) (hp : Etale.Certificate π.pull) (b : B) :
    ∃ (s : Finset (Scalar.Idx K L)) (v : Scalar.Idx K L → d.fixed),
      ∑ k ∈ s, Scalar.basis K L k • d.fixed.val (v k) = b := by
  let v := fun k => (⟨_,d.part_fixed hπ hp b ((Scalar.basis K L).coord k)⟩ : d.fixed)
  obtain ⟨s,hs⟩ := Scalar.tensor_sum K L (d.δ b)
  have he := congrArg (specialize (AlgEquiv.refl : L ≃ₐ[K] L) B) hs
  rw [map_sum,d.law hπ] at he
  refine ⟨s,v,Eq.trans (Finset.sum_congr rfl fun k _ => ?_) he⟩
  rw [specialize_tmul,Algebra.smul_def]
  rfl

theorem extension (hπ : SchemeCover π) (hp : Etale.Certificate π.pull) :
    Scalar.Extends K L d.fixed.val.toRingHom := by
  apply Scalar.Extends.recognize _ _ d.independent
  · intro c
    exact (d.fixed.val.commutes c).trans (IsScalarTower.algebraMap_apply K L B c)
  intro b
  obtain ⟨s,v,hv⟩ := d.expand hπ hp b
  rw [← hv]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

end Datum
end
end PhaseTwo.CoverField
