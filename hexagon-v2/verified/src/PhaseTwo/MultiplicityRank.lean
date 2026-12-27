import PhaseTwo.MultiplicityGeneric
import Extension.TangentAndRees

/-!
# Cancellation at the generic point by the relative Rees rank formula
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K S B : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing B] [Algebra K B] [IsDomain B]

theorem proper_of_tangent (n : Ideal S) (f : Gr (adic n) →ₐ[K] B) : n ≠ ⊤ := by
  intro he
  have h : (1 : S) ∈ adic n 0 := by simp [adic]
  have hz : term (adic n) 0 1 h = 0 := (term_eq_zero_iff _ _).mpr (by simp [adic,he])
  rw [term_one] at hz
  have hh := congrArg f hz
  rw [map_one,map_zero] at hh
  exact one_ne_zero hh

theorem subalgebra_rank [IsDomain S] (A : Subalgebra K S) :
    letI := fracSAlgebraOverFracA A
    Module.finrank (FractionRing A) (FractionRing S) =
      Degree.degree A.val.toRingHom Subtype.val_injective := by
  let := fracSAlgebraOverFracA A
  have he : Degree.fieldMap A.val.toRingHom Subtype.val_injective =
      algebraMap (FractionRing A) (FractionRing S) := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro a
    rw [Degree.fieldMap_apply A.val.toRingHom Subtype.val_injective a,fracS_algebraMap_eq A a]
    rfl
  exact congrArg Degree.rank he.symm

theorem generic_kill [CharP K 2] [IsDomain S] [Algebra.FiniteType K S]
    (n : Ideal S) (A : Subalgebra K S) (C : Subalgebra K B)
    (hA : ∀ s : S, s ^ 2 ∈ A) (hC : ∀ b : B, b ^ 2 ∈ C)
    (f : Gr (adic n) →ₐ[K] B) (hf : Function.Surjective f)
    (e : Gr (subFilt n A) ≃ₐ[K] C) (he : ∀ r, (e r).val = f (grIncl n A r))
    (hdeg : Degree.degree A.val.toRingHom Subtype.val_injective =
      Degree.degree C.val.toRingHom Subtype.val_injective) :
    ∀ x, f x = 0 → ∃ u, f u ≠ 0 ∧ u * x = 0 := by
  let := Function.Injective.isDomain e e.injective
  let := span_t_isPrime n A
  let := reesSAtTAlgebraOverAAtT (K := K) n A
  let := fracSAlgebraOverFracA A
  let := tangentConeGenericAlgebra (K := K) n A
  let i := C.val.toRingHom.comp e.toRingHom
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  have hSq (b : B) : ∃ r, i r = b ^ 2 := by
    refine ⟨e.symm ⟨b ^ 2,hC b⟩,?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply _)
  obtain ⟨_,hfin,hr,_⟩ := cor_normalcone_generically_reduced n (proper_of_tangent n f) A hA
  have hD : Module.finrank (FractionRing (Gr (subFilt n A))) (tangentConeGeneric K n A) =
      Degree.degree i hi := by
    have hc := Degree.degree_comp e.toRingHom e.injective C.val.toRingHom Subtype.val_injective
    rw [Degree.degree_bijective e.toRingHom e.injective e.surjective,one_mul] at hc
    exact hr.trans ((subalgebra_rank A).trans (hdeg.trans hc))
  obtain ⟨φ,hφ⟩ := generic_is_field i hi hSq (grIncl n A).toRingHom f.toRingHom hf
    (fun r => (he r).symm) (tangentConeGeneric K n A) (tangentConeGeneric_algebraMap_eq n A) hD
  intro x hx
  let D := tangentConeGeneric K n A
  let M := (nonZeroDivisors (Gr (subFilt n A))).map (grIncl n A).toMonoidHom
  have hz : algebraMap (Gr (adic n)) D x = algebraMap (Gr (adic n)) D 0 := by
    apply φ.injective
    rw [hφ,hφ]
    change algebraMap B (FractionRing B) (f x) = algebraMap B (FractionRing B) (f 0)
    rw [hx,map_zero f]
  obtain ⟨⟨_,r,hr,rfl⟩,hx'⟩ := (IsLocalization.eq_iff_exists M D).mp hz
  refine ⟨grIncl n A r,?_,hx'.trans (mul_zero _)⟩
  rw [← he]
  exact (map_ne_zero_iff i hi).mpr (nonZeroDivisors.ne_zero hr)

end
end PhaseTwo.Multiplicity
