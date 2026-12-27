import PhaseTwo.ParityDimension
import PhaseTwo.ParityBranch
import CharTwo.IntegralAmbient

/-!
# The function field of the incidence curve is finite over F(t)

A closed point of the generic fiber has a finite residue field over F(t).
Its kernel on the affine curve cannot be maximal, since a maximal ideal
has residue algebraic over F. The dimension bound thus makes the kernel
zero, giving the required finite field extension.
-/
namespace PhaseTwo.Parity.Curve
noncomputable section
open CharTwo Polynomial
open scoped TensorProduct
set_option autoImplicit false

variable {F A : Type} [Field F] [CommRing A] [Algebra F A] {a b : F}
    (c : Curve a b A)

theorem ker_origin : RingHom.ker c.origin = Ideal.span {c.t} := by
  apply le_antisymm
  · intro x hx
    have hd := c.divisible x
    rw [show c.origin x = 0 from hx,map_zero,sub_zero] at hd
    exact Ideal.mem_span_singleton.mpr hd
  · exact (Ideal.span_singleton_le_iff_mem _).mpr c.zero

theorem origin_maximal : (Ideal.span {c.t}).IsMaximal := by
  rw [← c.ker_origin]
  exact RingHom.ker_isMaximal_of_surjective _ (fun x =>
    ⟨algebraMap F A x,c.origin.commutes x⟩)

variable [IsDomain A]

theorem parameter_injective : Function.Injective (aeval (R := F) c.t) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  obtain ⟨q,hq,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hne 0
  rw [hq,map_mul,map_pow,map_sub,aeval_X,map_zero,map_zero,sub_zero] at hp
  have hz := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ c.nonzero)
  have he := congrArg c.origin hz
  rw [← aeval_algHom_apply,c.zero,map_zero,coe_aeval_eq_eval] at he
  exact hn (dvd_iff_isRoot.mpr he)

variable [Algebra.FiniteType F A] [Algebra F[X] A]

theorem generic_injection (hparam : ∀ p, algebraMap F[X] A p = aeval c.t p)
    {E : Type} [Field E] [Algebra F[X] E] (f : A →ₐ[F[X]] E)
    (hi : Function.Injective (algebraMap F[X] E)) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  let P := RingHom.ker f
  change P = ⊥
  by_contra hp
  let : P.IsPrime := RingHom.ker_isPrime f
  let : P.IsMaximal := affine_maximal F c.t c.origin_maximal P hp
  let := Ideal.Quotient.field P
  let := finite_of_finite_type_of_isJacobsonRing F (A ⧸ P)
  obtain ⟨p,hm,he⟩ := IsIntegral.of_finite F ((Ideal.Quotient.mkₐ F P) c.t)
  change aeval ((Ideal.Quotient.mkₐ F P) c.t) p = 0 at he
  rw [aeval_algHom_apply,Ideal.Quotient.mkₐ_eq_mk] at he
  have h : f (aeval c.t p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mp he
  rw [← hparam,f.commutes] at h
  exact hm.ne_zero ((map_eq_zero_iff _ hi).mp h)

theorem finite_field (hparam : ∀ p, algebraMap F[X] A p = aeval c.t p)
    (K L : Type) [Field K] [Field L] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra A L] [IsFractionRing A L] [Algebra F[X] L] [IsScalarTower F[X] A L]
    [Algebra K L] [IsScalarTower F[X] K L] [IsScalarTower F F[X] A] :
    Module.Finite K L := by
  have hi : Function.Injective (algebraMap F[X] A) := by
    rw [show (algebraMap F[X] A) = (aeval c.t).toRingHom from RingHom.ext hparam]
    exact c.parameter_injective
  let : Algebra.FiniteType F[X] A := Algebra.FiniteType.of_restrictScalars_finiteType F F[X] A
  let := Normalization.generic_nontrivial K hi
  let : Algebra.FiniteType K (K ⊗[F[X]] A) := Algebra.FiniteType.baseChange K
  obtain ⟨M,hM⟩ := Ideal.exists_maximal (K ⊗[F[X]] A)
  let E := (K ⊗[F[X]] A) ⧸ M
  let : Field E := Ideal.Quotient.field M
  let := finite_of_finite_type_of_isJacobsonRing K E
  let f : A →ₐ[F[X]] E :=
    (Ideal.Quotient.mkₐ F[X] M).comp Algebra.TensorProduct.includeRight
  have hi' : Function.Injective (algebraMap F[X] E) := by
    rw [IsScalarTower.algebraMap_eq F[X] K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective F[X] K)
  have hf := c.generic_injection hparam f hi'
  let g : L →ₐ[F[X]] E := IsFractionRing.liftAlgHom hf
  have hg : g.toRingHom.comp (algebraMap K L) = algebraMap K E := by
    apply IsFractionRing.ringHom_ext (A := F[X])
    intro p
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    exact g.commutes p
  let j : L →ₐ[K] E := {g.toRingHom with commutes' := fun k => DFunLike.congr_fun hg k}
  exact Module.Finite.of_injective j.toLinearMap j.injective

end
end PhaseTwo.Parity.Curve
