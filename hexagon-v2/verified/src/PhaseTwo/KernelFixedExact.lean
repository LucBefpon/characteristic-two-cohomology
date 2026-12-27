import PhaseTwo.KernelFixedBase
import PhaseTwo.KernelFixedWeight
import PhaseTwo.ClausesCentral

/-! # Invariant representatives for an arbitrary central isogeny in characteristic two -/
namespace PhaseTwo.KernelExact
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {H : AffineGroup K A} {G : AffineGroup K B} {π : H.Hom G}
  {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {X : H.AlgebraAction R} {Y : H.AlgebraAction S}
open HeightField

theorem base_id (L : Type) [Field L] [Algebra K L] (H : AffineGroup K A) :
    (Hom.id H).scalarExtension L = Hom.id (H.extendField L) := by
  apply Hom.ext
  apply AlgHom.ext
  intro a
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c a =>
    rw [Hom.scalarExtension_pull]
    rfl

theorem base_equivariant (L : Type) [Field L] [Algebra K L] {f : R →ₐ[K] S}
    (he : X.Equivariant Y f) :
    (action L X).Equivariant (action L Y)
      (Algebra.TensorProduct.map (AlgHom.id L L) f) := by
  have h : (action L Y).Over (action L X) ((Hom.id H).scalarExtension L)
      (Algebra.TensorProduct.map (AlgHom.id L L) f) :=
    HeightLevi.over_scalar (ι := Hom.id H) (π := f) (X := X) (Y := Y) L he
  rw [base_id] at h
  intro D _ _ p g
  exact h p g

variable [CharP K 2] [Algebra.FiniteType K A]
  (red : H.Reductive) (hπ : CentralIsogeny π)
include red hπ

theorem lift_field {f : R →ₐ[K] S} (he : X.Equivariant Y f)
    {y : S} (hf : y ∈ π.kernelFixed Y) (hr : y ∈ f.range) :
    ∃ x ∈ π.kernelFixed X, f x = y := by
  let L := AlgebraicClosure K
  let h := Scalar.Extends.original K L R
  let b := Scalar.Extends.original K L S
  let g := Algebra.TensorProduct.map (AlgHom.id L L) f
  have ht (x : R) : g ((1 : L) ⊗ₜ[K] x) = (1 : L) ⊗ₜ[K] f x :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  have hy := fixed_up b (action_scalar L Y) hf
  have hg : (1 : L) ⊗ₜ[K] y ∈ g.range := by
    obtain ⟨x,rfl⟩ := (AlgHom.mem_range f).mp hr
    exact ⟨_,ht x⟩
  obtain ⟨z,hz,hgz⟩ := lift (red.extendField L)
    (Clauses.centralIsogeny_scalarExtension L hπ) (base_equivariant L he) hy hg
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  refine ⟨_,fixed_part h (action_scalar L X) hz p,?_⟩
  have hb := h.part_natural b f g ht p z
  rw [← hb,show g z = includeRight.toRingHom y from hgz,b.part_apply,hp,one_smul]

end
end PhaseTwo.KernelExact
