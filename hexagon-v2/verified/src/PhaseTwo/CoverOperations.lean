import PhaseTwo.CoverRange
import PhaseTwo.CoverHopfDescent

/-!
# The fixed algebra is a Hopf algebra over the ground field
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

namespace Datum
variable (d : Datum π)
    [Normal K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]

theorem counit (hπ : SchemeCover π) (hp : Etale.Certificate π.pull)
    (b : d.fixed) : Y.ε (d.fixed.val b) ∈ Set.range (algebraMap K L) := by
  have hs : Separated L L := fun _ _ h => h (AlgHom.id L L)
  let i := Algebra.ofId K L
  have h := (d.subgroup_iff hπ hp hs i 1).mp (Subgroup.one_mem _) b
  rw [Point.one_eval,Algebra.algebraMap_self_apply] at h
  exact h

theorem inv (hπ : SchemeCover π) (hp : Etale.Certificate π.pull)
    (b : d.fixed) : Y.σ (d.fixed.val b) ∈ d.fixed.val.range := by
  have h := separated (Y.separating_of_smooth hπ.reductive.smooth)
  have he := d.subgroup_iff hπ hp h d.fixed.val
  have hg : Y.generic ∈ d.subgroup hp h d.fixed.val := (he _).mpr (fun r => ⟨r,rfl⟩)
  exact (he Y.generic⁻¹).mp (Subgroup.inv_mem _ hg) b

theorem mul (hπ : SchemeCover π) (hp : Etale.Certificate π.pull)
    (b : d.fixed) : Y.Δ (d.fixed.val b) ∈ (CoverHopf.tensor (L := L) d.fixed.val).range := by
  let j := CoverHopf.tensor (L := L) d.fixed.val
  let x : Y.Point (B ⊗[L] B) := ⟨includeLeft⟩
  let y : Y.Point (B ⊗[L] B) := ⟨includeRight⟩
  have h := separated_square (Y.separating_of_smooth hπ.reductive.smooth)
  have he := d.subgroup_iff hπ hp h j
  have hx : x ∈ d.subgroup hp h j :=
    (he _).mpr fun r => ⟨r ⊗ₜ[K] 1,by
      change j _ = d.fixed.val r ⊗ₜ[L] (1 : B)
      dsimp only [j]
      rw [CoverHopf.tensor_tmul,map_one]⟩
  have hy : y ∈ d.subgroup hp h j :=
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

theorem hopf (hπ : SchemeCover π) (hp : Etale.Certificate π.pull) :
    CoverHopf.Data π d.fixed.val where
  extends_ := d.extension hπ hp
  base a := ⟨⟨_,d.base a⟩,rfl⟩
  counit := d.counit hπ hp
  inv := d.inv hπ hp
  mul := d.mul hπ hp

end Datum
end
end PhaseTwo.CoverField
