import PhaseTwo.CoverTransfer

/-!
# Ground-valued points form a subgroup

The criterion tests just the fixed algebra generators. It will be
applied to the identity, generic point, and generic pair of points.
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

variable {D R : Type} [CommRing D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]
    [CommRing R] [Algebra K R]

omit [Algebra K B] [IsScalarTower K L B] in
theorem separated (h : Y.separating) : Separated L B :=
  fun _ _ he => h fun x => he x.eval

omit [Algebra K B] [IsScalarTower K L B] in
theorem separated_square (h : Y.separating) : Separated L (B ⊗[L] B) := by
  intro a b he
  apply h.specialize_ext
  intro y
  apply h
  intro x
  exact he (x.eval.comp (AffineGroup.specialize B y))

omit [Algebra L D] [IsScalarTower K L D] in
theorem tensor_range (i : R →ₐ[K] D) (a : D) :
    (1 ⊗ₜ[K] a : L ⊗[K] D) ∈ (tensorMap L i).range ↔ a ∈ i.range := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
    refine ⟨slice u z,?_⟩
    change i (slice u z) = a
    change tensorMap L i z = 1 ⊗ₜ[K] a at hz
    rw [← slice_tensorMap,hz,slice_tmul,hu,one_smul]
  rintro ⟨r,rfl⟩
  exact ⟨1 ⊗ₜ[K] r,tensorMap_tmul L i 1 r⟩

omit [Algebra K D] [IsScalarTower K L D] [Algebra K B] [IsScalarTower K L B] in
def pointSubgroup (Y : AffineGroup L B) (S : Subalgebra L D) : Subgroup (Y.Point D) where
  carrier := {x | ∀ b, x.eval b ∈ S}
  one_mem' b := by rw [Point.one_eval]; exact S.algebraMap_mem _
  mul_mem' {x y} hx hy b := by
    rw [Point.mul_eval]
    generalize Y.Δ b = t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add]; exact S.add_mem hs ht
    | tmul r s => rw [productMap_apply_tmul]; exact S.mul_mem (hx _) (hy _)
  inv_mem' {x} hx b := by rw [Point.inv_eval]; exact hx _

namespace Datum
variable (d : Datum π)
    [Normal K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]

def subgroup (hp : Etale.Certificate π.pull) (hD : Separated L D) (i : R →ₐ[K] D) :
    Subgroup (Y.Point D) :=
  (pointSubgroup Y (tensorMap L i).range).comap (d.transferHom hp hD)

theorem subgroup_iff (hπ : SchemeCover π) (hp : Etale.Certificate π.pull)
    (hD : Separated L D) (i : R →ₐ[K] D) (x : Y.Point D) :
    x ∈ d.subgroup hp hD i ↔ ∀ r : d.fixed, x.eval (d.fixed.val r) ∈ i.range := by
  change (∀ b, (d.transfer x).eval b ∈ (tensorMap L i).range) ↔ _
  constructor
  · intro h r
    have hr := h (d.fixed.val r)
    rwa [transfer_fixed,tensor_range] at hr
  intro h b
  obtain ⟨s,v,hv⟩ := d.expand hπ hp b
  rw [← hv,map_sum]
  apply Subalgebra.sum_mem
  intro j _
  rw [map_smul,d.transfer_fixed]
  exact Subalgebra.smul_mem _ ((tensor_range _ _).mpr (h _)) _

end Datum
end
end PhaseTwo.CoverField
