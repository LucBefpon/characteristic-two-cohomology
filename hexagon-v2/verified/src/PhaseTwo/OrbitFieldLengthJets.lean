import PhaseTwo.OrbitFieldLengthLift
import PhaseTwo.MultiplicityLocalEqual

/-! # Scalar extension preserves the complete Hilbert–Samuel function at rational points -/

namespace PhaseTwo.OrbitFieldLength
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K B L C : Type} [Field K] [CommRing B] [Algebra K B]
    [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j) (p : B →ₐ[K] K)
open Multiplicity OrbitRank


def jetBase (n : ℕ) :
    (B ⧸ (RingHom.ker p)^n) →+* (C ⧸ (RingHom.ker (lift h p))^n) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j) (fun b hb => by
    have hb' := Ideal.mem_map_of_mem j hb
    rw [power_base h p] at hb'
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb')

theorem jetBase_apply (n : ℕ) (b : B) :
    jetBase h p n (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (j b) := rfl

theorem jet_scalar (n : ℕ) : Scalar.Extends K L (jetBase h p n) := by
  apply h.quotient (Ideal.Quotient.mkₐ K ((RingHom.ker p)^n))
    (Ideal.Quotient.mkₐ L ((RingHom.ker (lift h p))^n))
    (Ideal.Quotient.mkₐ_surjective _ _) (Ideal.Quotient.mkₐ_surjective _ _) (fun _ => rfl)
  intro u c hc
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply h.part_mem
  rw [power_base h p]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hc

theorem jet_finrank (n : ℕ) : Module.finrank K (B ⧸ (RingHom.ker p)^n) =
    Module.finrank L (C ⧸ (RingHom.ker (lift h p))^n) :=
  Module.finrank_baseChange.symm.trans (jet_scalar h p n).equiv.toLinearEquiv.finrank_eq

theorem hilbert_base :
    hilbertSamuel K (RingHom.ker p) = hilbertSamuel L (RingHom.ker (lift h p)) :=
  funext fun n => congrArg Nat.cast (jet_finrank h p n)

theorem multiplicity_base [Algebra.FiniteType K B] :
    multiplicity K (RingHom.ker p) = multiplicity L (RingHom.ker (lift h p)) := by
  obtain ⟨d,e,he⟩ := (point_rational p).hasMultiplicity (point_proper _)
  have he' : HasMultiplicity L (RingHom.ker (lift h p)) d e :=
    ⟨he.1,by rw [← hilbert_base]; exact he.2⟩
  exact he.value.trans he'.value.symm

theorem tangent_base [Algebra.FiniteType K B] [Algebra.FiniteType L C] :
    Module.finrank K (tangentSpace p) = Module.finrank L (tangentSpace (lift h p)) := by
  have he := congrFun (hilbert_base h p) 2
  rw [point_hilbert_two,point_hilbert_two] at he
  omega

end
end PhaseTwo.OrbitFieldLength
