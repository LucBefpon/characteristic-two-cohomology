import PhaseTwo.ManuscriptOrbitCover
import PhaseTwo.ManuscriptLateConeDescent

/-!
# Corollary 8.8 with purity tested on all modules

The natural map to extension of scalars along Frobenius sends x to
1 ⊗ x, using the Frobenius module on the left. For the converse to
splitting we use the finite system of relations for this module.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit
open CharTwo CharTwo.AffineGroup CharTwo.Extension.ReleaseReconciliation
open CharTwo.AstraSprint.Lines PhaseTwo.Orbit
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u

structure FPure (R : Type) [CommRing R] : Prop where
  char : CharP R 2
  injective :
    letI := char
    ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Function.Injective (TensorProduct.mk R (Push R 1) N (Push.put 1 1))

variable {R : Type} [CommRing R]

theorem pure_of_split [CharP R 2] (h : FrobeniusSplit R) : FPure.{u} R := by
  obtain ⟨f,hf,h1⟩ := h
  refine ⟨inferInstance,?_⟩
  intro N _ _ x y h
  have ht := congrArg ((Push.split hf).rTensor N) h
  have he : Push.split hf (Push.put 1 1) = 1 := h1
  rw [TensorProduct.mk_apply,TensorProduct.mk_apply,LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul,he] at ht
  have eq := congrArg (TensorProduct.lid R N) ht
  rwa [TensorProduct.lid_tmul,TensorProduct.lid_tmul,one_smul,one_smul] at eq

theorem pure_small (h : FPure.{u} R) : FPure.{0} R := by
  let := h.char
  refine ⟨h.char,?_⟩
  intro N _ _ x y hxy
  let e : N ≃ₗ[R] ULift.{u} N := ULift.moduleEquiv.symm
  apply e.injective
  apply h.injective (ULift.{u} N)
  have ht := congrArg (e.toLinearMap.lTensor (Push R 1)) hxy
  rwa [TensorProduct.mk_apply,TensorProduct.mk_apply,LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul] at ht

section
variable (K : Type) [Field K] [IsAlgClosed K] [CharP K 2]
    [Algebra K R] [Algebra.FiniteType K R]

include K in
theorem pure_iff_split [Nontrivial R] : FPure.{u} R ↔ FrobeniusSplit R := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  refine ⟨fun h => ?_,pure_of_split⟩
  let := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨f,hf⟩ : ∃ u : Push R 1 →ₗ[R] R, u (Push.put 1 1) = 1 := @ManuscriptLate.ConeDescent.pure_retraction R R _ _
    (iterateFrobenius R 2 1).toAlgebra _ (Normalization.finite_power (R := R) K 1)
    (pure_small h).injective
  exact ⟨f.toAddMonoidHom.comp (Push.put 1).toAddMonoidHom,fun a b => f.map_smul a (Push.put 1 b),hf⟩

end

open CharTwo.Extension.TangentAndRees CharTwo.AstraSprint.Orbit

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A}

theorem corollary8_8_purity (red : G.Reductive) (x : Null G) :
    (StronglyFRegular (Coord x.property) ↔ FPure.{u} (Coord x.property)) ∧
    (StronglyFRegular (GroupCoord red x) ↔ FPure.{u} (GroupCoord red x)) := by
  let := Multiplicity.lie_finite red x
  let := Multiplicity.group_finite red x
  obtain ⟨⟨F⟩,hd⟩ := root_data_existence K G red
  obtain ⟨d⟩ := hd F
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hl,hg⟩ := covers red d x
  let := hl.row.domain
  let := hg.row.domain
  exact ⟨hl.purity.trans (pure_iff_split K).symm,hg.purity.trans (pure_iff_split K).symm⟩

end PhaseTwo.ManuscriptOrbit
end
