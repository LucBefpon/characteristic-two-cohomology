import PhaseTwo.CoverPerfectFixed
import PhaseTwo.CoverHopfDescent

/-!
# Descent of the group operations for a perfect covering group

The subgroup criterion for a test algebra and its subalgebra is applied
at the identity, generic point and generic pair. Neither separability of
the field extension nor étaleness of the covering is needed.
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

theorem perfect_counit (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y)
    (b : d.fixed) : Y.ε (d.fixed.val b) ∈ Set.range (algebraMap K L) := by
  let i := Algebra.ofId K L
  have h := (d.perfect_subgroup_iff hπ hperf hm i 1).mp (Subgroup.one_mem _) b
  rw [Point.one_eval,Algebra.algebraMap_self_apply] at h
  exact h

theorem perfect_inv (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y)
    (b : d.fixed) : Y.σ (d.fixed.val b) ∈ d.fixed.val.range := by
  have he := d.perfect_subgroup_iff hπ hperf hm d.fixed.val
  have hg : Y.generic ∈ d.perfect_subgroup hπ hm d.fixed.val := (he _).mpr (fun r => ⟨r,rfl⟩)
  exact (he Y.generic⁻¹).mp (Subgroup.inv_mem _ hg) b

theorem perfect_mul (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y)
    (b : d.fixed) : Y.Δ (d.fixed.val b) ∈ (CoverHopf.tensor (L := L) d.fixed.val).range := by
  let j := CoverHopf.tensor (L := L) d.fixed.val
  let x : Y.Point (B ⊗[L] B) := ⟨includeLeft⟩
  let y : Y.Point (B ⊗[L] B) := ⟨includeRight⟩
  have he := d.perfect_subgroup_iff hπ hperf hm j
  have hx : x ∈ d.perfect_subgroup hπ hm j :=
    (he _).mpr fun r => ⟨r ⊗ₜ[K] 1,by
      change j _ = d.fixed.val r ⊗ₜ[L] (1 : B)
      dsimp only [j]
      rw [CoverHopf.tensor_tmul,map_one]⟩
  have hy : y ∈ d.perfect_subgroup hπ hm j :=
    (he _).mpr fun r => ⟨1 ⊗ₜ[K] r,by
      change j _ = (1 : B) ⊗ₜ[L] d.fixed.val r
      dsimp only [j]
      rw [CoverHopf.tensor_tmul,map_one]⟩
  have hg := (he _).mp (Subgroup.mul_mem _ hx hy) b
  have hid : productMap x.eval y.eval = AlgHom.id L (B ⊗[L] B) := by
    apply Algebra.TensorProduct.ext'
    intro r s
    rw [productMap_apply_tmul]
    change (r ⊗ₜ[L] (1 : B)) * ((1 : B) ⊗ₜ[L] s) = r ⊗ₜ[L] s
    rw [tmul_mul_tmul,mul_one,one_mul]
  rw [Point.mul_eval,hid,AlgHom.id_apply] at hg
  exact hg

/-- A multiplicative transfer on geometric points of a perfect covering
group gives effective group-scheme descent over the ground field. -/
theorem perfect_hopf (hπ : SchemeCover π) (hperf : _root_.commutator (Y.Point L) = ⊤)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y) :
    CoverHopf.Data π d.fixed.val where
  extends_ := d.perfect_extension hπ hperf hm
  base a := ⟨⟨_,d.base a⟩,rfl⟩
  counit := d.perfect_counit hπ hperf hm
  inv := d.perfect_inv hπ hperf hm
  mul := d.perfect_mul hπ hperf hm

end Datum
end
end PhaseTwo.CoverField
