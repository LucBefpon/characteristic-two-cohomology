import PhaseTwo.ManuscriptLinearGroupShift

/-! # Reductivity of the represented GLₙ -/
namespace PhaseTwo.ManuscriptLinearGroup
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Chart MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

variable (K : Type) [Field K] (n : ℕ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable [CharP K 2]

theorem radical : (group K n).TrivialRadical := by
  intro L _ _ _ U hn _ _ hu
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let ρ := standard K n L
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro u hU
  apply standard_inj K n (L := L)
  change ρ u = ρ 1
  rw [map_one]
  apply LinearMap.ext
  intro y
  cases subsingleton_or_nontrivial (Fin n → L) with
  | inl hs => exact Subsingleton.elim _ _
  | inr ht =>
    obtain ⟨e,he⟩ := uniform K n (L := L)
    have hh (v : U) : (ρ.comp U.subtype) v ^ (2^e : ℕ) = 1 := by
      change ρ v.val ^ (2^e : ℕ) = 1
      rw [← map_pow,he v.val (hu v.val v.property),map_one]
    obtain ⟨x,hx,hf⟩ := Symbol.unipotent_fixed hh
    have hfix (g : (group K n).Point L) : ρ u (ρ g x) = ρ g x := by
      have z := hf ⟨_,hn.conj_mem _ hU g⁻¹⟩
      change ρ (g⁻¹ * u * (g⁻¹)⁻¹) x = x at z
      have zz := congrArg (ρ g) z
      rw [← mul_apply_eq_comp,← map_mul,inv_inv,← mul_assoc,← mul_assoc,
        mul_inv_cancel,one_mul,map_mul,mul_apply_eq_comp] at zz
      exact zz
    obtain ⟨f,hf'⟩ := Module.Projective.exists_dual_eq_one L hx
    obtain ⟨t,g,hg⟩ := shifted K n (f.smulRight y)
    have h := hfix g
    change ρ g = _ at hg
    have hux : ρ u x = x := hf ⟨u,hU⟩
    rw [hg,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
      LinearMap.smulRight_apply,hf',one_smul,map_sub,map_smul,hux] at h
    exact sub_right_inj.mp h

theorem reductive [IsAlgClosed K] : (group K n).Reductive :=
  ⟨smooth K n,((group K n).separating_of_smooth (smooth K n)).geometric,radical K n⟩

end
end PhaseTwo.ManuscriptLinearGroup
