import PhaseTwo.CoverPerfectCocycle

/-!
# Effective descent by scalar coefficients

The perfect-group cocycle puts every coefficient of the transfer
in the fixed algebra. Its scalar extension recovers the source.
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
variable [Algebra.FiniteType L B] [IsAlgClosed L] [CharP L 2]
variable (d : Datum π)

theorem perfect_part_fixed (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y)
    (b : B) (u : L →ₗ[K] K) : slice u (d.δ b) ∈ d.fixed := by
  have h := congrArg (slice u) (d.perfect_cocycle hπ hperf hm b)
  rw [slice_tensorMap,slice_tensorMap] at h
  exact h

theorem perfect_expand (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y) (b : B) :
    ∃ (s : Finset (Scalar.Idx K L)) (v : Scalar.Idx K L → d.fixed),
      ∑ k ∈ s, Scalar.basis K L k • d.fixed.val (v k) = b := by
  let v := fun k => (⟨_,d.perfect_part_fixed hπ hperf hm b ((Scalar.basis K L).coord k)⟩ : d.fixed)
  obtain ⟨s,hs⟩ := Scalar.tensor_sum K L (d.δ b)
  have he := congrArg (specialize (AlgEquiv.refl : L ≃ₐ[K] L) B) hs
  rw [map_sum,d.law hπ] at he
  refine ⟨s,v,Eq.trans (Finset.sum_congr rfl fun k _ => ?_) he⟩
  rw [specialize_tmul,Algebra.smul_def]
  rfl

theorem perfect_extension (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y) :
    Scalar.Extends K L d.fixed.val.toRingHom := by
  apply Scalar.Extends.recognize _ _ d.independent
  · intro c
    exact (d.fixed.val.commutes c).trans (IsScalarTower.algebraMap_apply K L B c)
  intro b
  obtain ⟨s,v,hv⟩ := d.perfect_expand hπ hperf hm b
  rw [← hv]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

variable {D : Type} [CommRing D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]
variable {R : Type} [CommRing R] [Algebra K R]

def perfect_subgroup (hπ : SchemeCover π)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y) (i : R →ₐ[K] D) :
    Subgroup (Y.Point D) :=
  (pointSubgroup Y (tensorMap L i).range).comap (d.perfect_transfer hπ hm)

theorem perfect_subgroup_iff (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y)
    (i : R →ₐ[K] D) (x : Y.Point D) :
    x ∈ d.perfect_subgroup hπ hm i ↔ ∀ r : d.fixed, x.eval (d.fixed.val r) ∈ i.range := by
  change (∀ b, (d.transfer x).eval b ∈ (tensorMap L i).range) ↔ _
  constructor
  · intro h r
    have hr := h (d.fixed.val r)
    rwa [transfer_fixed,tensor_range] at hr
  intro h b
  obtain ⟨s,v,hv⟩ := d.perfect_expand hπ hperf hm b
  rw [← hv,map_sum]
  apply Subalgebra.sum_mem
  intro j _
  rw [map_smul,d.transfer_fixed]
  exact Subalgebra.smul_mem _ ((tensor_range _ _).mpr (h _)) _

end Datum
end
end PhaseTwo.CoverField
