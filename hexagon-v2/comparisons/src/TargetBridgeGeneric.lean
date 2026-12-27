import TargetBridgeChart

/-! A generic point is obtained from any nonempty affine open. Its actual
stalk is simultaneously the fraction ring of every nonempty affine algebra. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K Y R : Type} [Field K] [TopologicalSpace Y] [CommRing R] [Algebra K R]
    {P : LRS K Y} {U : Opens Y} {η : Y}

theorem generic_mem (g : IsGenericPoint η Set.univ) (h : (U : Set Y).Nonempty) : η ∈ U :=
  (g.specializes (Set.mem_univ h.choose)).mem_open U.isOpen h.choose_spec

namespace Chart
variable (c : Chart P R U) [IsDomain R]

theorem generic [PreirreducibleSpace Y] : IsGenericPoint (c.spec.symm ⊥).val Set.univ := by
  apply isGenericPoint_iff_specializes.mpr
  intro y
  refine ⟨fun _ => trivial, fun _ => specializes_iff_forall_open.mpr ?_⟩
  intro V hv hy
  obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter U.isOpen hv
    ⟨_, (c.spec.symm ⊥).property⟩ ⟨y, hy⟩
  let x : U := ⟨z, hz⟩
  have h := ((le_iff_specializes ⊥ (c.spec x)).mp bot_le).map c.spec.symm.continuous
  rw [c.spec.symm_apply_apply] at h
  exact (subtype_specializes_iff _ _ |>.mp h).mem_open hv hz'

theorem generic_eq (g : IsGenericPoint η Set.univ) (h : η ∈ U) : c.spec ⟨η, h⟩ = ⊥ := by
  apply eq_bot_iff.mpr
  apply (le_iff_specializes _ _).mpr
  have hsp : (⟨η, h⟩ : U) ⤳ c.spec.symm ⊥ :=
    (subtype_specializes_iff _ _).mpr (g.specializes (Set.mem_univ _))
  simpa only [Homeomorph.apply_symm_apply] using hsp.map c.spec.continuous

theorem fraction (g : IsGenericPoint η Set.univ) (h : η ∈ U) :
    letI := (c.eval ⟨η,h⟩).toRingHom.toAlgebra
    IsFractionRing R (P.stalk η) := by
  let := (c.eval ⟨η,h⟩).toRingHom.toAlgebra
  have hl : IsLocalization.AtPrime (P.stalk η) (c.spec ⟨η,h⟩).asIdeal := c.loc _
  rw [c.generic_eq g h] at hl
  change IsLocalization (⊥ : Ideal R).primeCompl (P.stalk η) at hl
  rwa [Ideal.primeCompl_bot] at hl

theorem eval_injective (x : U) : Function.Injective (c.eval x) := by
  let := (c.eval x).toRingHom.toAlgebra
  let : IsLocalization.AtPrime (P.stalk x.val) (c.spec x).asIdeal := c.loc x
  exact IsLocalization.injective _ (c.spec x).asIdeal.primeCompl_le_nonZeroDivisors

#print axioms generic
#print axioms fraction

end Chart

end
end TargetBridge
