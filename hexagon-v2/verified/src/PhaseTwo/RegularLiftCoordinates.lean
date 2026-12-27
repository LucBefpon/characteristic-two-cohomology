import PhaseTwo.RegularLiftMaps

/-!
# Finite coefficient spaces of regular functions

The range of a regular function has finite-dimensional linear span
over the parameter field. Taking the span of the actual values
ensures the basis vectors lie in every ideal containing these values.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

section
variable [Algebra E R] {f : Ω → R}

theorem finite_values (hf : f ∈ values v (algebraMap E R)) :
    Module.Finite E (Submodule.span E (Set.range f)) := by
  have h : ∀ r : R, ∃ U : Submodule E R, U.FG ∧ ∀ x, r * f x ∈ U := by
    change f ∈ forms v (algebraMap E R) at hf
    induction hf using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,rfl⟩ := ha
      intro r
      refine ⟨_,Submodule.fg_span_singleton r,fun x => ?_⟩
      rw [evaluations,mul_comm,← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    | zero =>
      intro r
      exact ⟨⊥,Submodule.fg_bot,fun x => by simp⟩
    | add a b _ _ ha hb =>
      intro r
      obtain ⟨U,hU,hu⟩ := ha r
      obtain ⟨V,hV,hv⟩ := hb r
      refine ⟨U ⊔ V,hU.sup hV,fun x => ?_⟩
      rw [Pi.add_apply,mul_add]
      exact Submodule.mem_sup.mpr ⟨_,hu x,_,hv x,rfl⟩
    | smul c a _ ha =>
      intro r
      simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using ha (r*c)
  obtain ⟨U,hU,hu⟩ := h 1
  let := Module.Finite.iff_fg.mpr hU
  have hl : Submodule.span E (Set.range f) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change f x ∈ U
    simpa only [one_mul] using hu x
  exact Module.Finite.of_injective (Submodule.inclusion hl) (Submodule.inclusion_injective hl)

theorem scalar_coordinates (hf : f ∈ values v (algebraMap E R)) (u : R →ₗ[E] E) :
    ∃ a : A, ∀ x, v x a = u (f x) := by
  refine of_scalar (across (j := RingHom.id E) hf u (map_add u) (map_zero u) ?_)
  intro r c
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm,RingHom.id_apply]

theorem decompose (hf : f ∈ values v (algebraMap E R)) {I : Ideal R}
    (hi : ∀ x, f x ∈ I) :
    ∃ (n : ℕ) (r : Fin n → R) (u : Fin n → R →ₗ[E] E), (∀ j, r j ∈ I) ∧
      ∀ x, (∑ j, u j (f x) • r j) = f x := by
  let U := Submodule.span E (Set.range f)
  let := finite_values hf
  let b := Module.finBasis E U
  obtain ⟨w,hw⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  have hU : U ≤ I.restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact hi x
  refine ⟨_,fun j => (b j).val,fun j => (b.coord j).comp w,fun j => hU (b j).property,fun x => ?_⟩
  let y : U := ⟨f x,Submodule.subset_span ⟨x,rfl⟩⟩
  have hwy : w (f x) = y := LinearMap.congr_fun hw y
  simp only [LinearMap.comp_apply,hwy]
  have he := congrArg Subtype.val (b.sum_repr y)
  simp only [Submodule.coe_sum,Submodule.coe_smul] at he
  exact he

end

theorem finite_ideal {f : Ω → R} {I : Ideal R} (hf : f ∈ values v i) (hi : ∀ x, f x ∈ I) :
    ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∀ x, f x ∈ J := by
  let := i.toAlgebra
  obtain ⟨n,r,u,hr,he⟩ := decompose (v := v) hf hi
  refine ⟨Ideal.span (Set.range r),Submodule.fg_def.mpr ⟨_,Set.finite_range _,rfl⟩,?_,fun x => ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hr j
  rw [← he x]
  exact Ideal.sum_mem _ fun j _ => by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩)

end
end PhaseTwo.RegularLift
