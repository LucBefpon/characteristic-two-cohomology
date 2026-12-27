import PhaseTwo.KernelFieldOrbit

/-! # The orbit morphism at a field-valued point in tensor coordinates -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000

open Algebra.TensorProduct
variable {K A B L E : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Field L] [Algebra K L] [Field E] [Algebra K E]

def fieldOrbit (X : G.AlgebraAction B) (p : B →ₐ[K] L) : L ⊗[K] B →ₐ[L] L ⊗[K] A :=
  Scalar.extend L (X.point (includeLeft.comp p) (⟨includeRight⟩ : G.Point (L ⊗[K] A))⁻¹)

def DenseAt (X : G.AlgebraAction B) (p : B →ₐ[K] L) : Prop :=
  Function.Injective (fieldOrbit X p)

section Comparison
variable {C : Type} [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hc : FieldTest.Compatible h X Y) (q : C →ₐ[L] L)

include hc
theorem fieldOrbit_eq :
    fieldOrbit X (h.point q) = (Y.orbitAt q).comp h.equiv.toAlgHom := by
  apply Scalar.ext
  intro b
  rw [fieldOrbit,Scalar.extend_one,AlgHom.comp_apply]
  change _ = Y.orbitAt q (h.equiv (1 ⊗ₜ[K] b))
  rw [h.equiv_one]
  have he := hc (L ⊗[K] A) ((Algebra.ofId L _).comp q) (G.extendField L).generic⁻¹
  rw [map_inv] at he
  exact (DFunLike.congr_fun he b).symm

theorem fieldOrbit_injective :
    Function.Injective (Y.orbitAt q) ↔ DenseAt X (h.point q) := by
  rw [DenseAt,fieldOrbit_eq h hc q]
  exact ⟨fun hi => hi.comp h.equiv.injective,fun hi a b e => by
    obtain ⟨a,rfl⟩ := h.equiv.surjective a
    obtain ⟨b,rfl⟩ := h.equiv.surjective b
    exact congrArg h.equiv (hi e)⟩
end Comparison

def coeff (i : L →ₐ[K] E) (B : Type) [CommRing B] [Algebra K B] :
    L ⊗[K] B →ₐ[K] E ⊗[K] B :=
  Algebra.TensorProduct.map i (AlgHom.id K B)

theorem coeff_apply (i : L →ₐ[K] E) (c : L) (b : B) :
    coeff i B (c ⊗ₜ[K] b) = i c ⊗ₜ[K] b :=
  Algebra.TensorProduct.map_tmul _ _ _ _

theorem coeff_extends (i : L →ₐ[K] E) (B : Type) [CommRing B] [Algebra K B] :
    letI := i.toAlgebra
    Scalar.Extends L E (coeff i B).toRingHom := by
  let := i.toAlgebra
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  refine ⟨cancelBaseChange K L E E B,fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.tmul_add,map_add,hx,hy,map_add]
  | tmul c b =>
    rw [cancelBaseChange_tmul,Algebra.smul_def,mul_one]
    exact (coeff_apply i c b).symm

end
end PhaseTwo.KernelField
