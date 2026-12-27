import CharTwo.FamilyLeading

/-!
# Submodules of free modules over a PID, without rank bounds

After well ordering the ambient basis, eliminate one leading coordinate
at a time. Finite support supplies a largest occupied position and
well-foundedness proves termination independently of the size of the
ambient basis.
-/
namespace CharTwo.Family
noncomputable section
open Module Submodule.IsPrincipal
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {B M ι : Type*} [CommRing B] [AddCommGroup M] [Module B M]

namespace Leading
variable [LinearOrder ι] (f : M →ₗ[B] ι →₀ B)

theorem last (hf : Function.Injective f) {x : M} (hx : x ≠ 0) :
    ∃ i, x ∈ stage f i ∧ f x i ≠ 0 := by
  have hn : f x ≠ 0 := fun h => hx (hf (h.trans (map_zero _).symm))
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (f x).support id
    (Finsupp.support_nonempty_iff.mpr hn)
  refine ⟨i,?_,Finsupp.mem_support_iff.mp hi⟩
  intro j hj
  by_contra h
  exact (not_le.mpr hj) (hmax j (Finsupp.mem_support_iff.mpr h))

variable [IsPrincipalIdealRing B]

theorem span (hf : Function.Injective f) (hw : WellFounded ((· < ·) : ι → ι → Prop)) :
    ⊤ ≤ Submodule.span B (Set.range (vector f)) := by
  let U := Submodule.span B (Set.range (vector f))
  have step (i : ι) : ∀ x ∈ stage f i, f x i ≠ 0 → x ∈ U := by
    induction i using hw.induction with
    | h i ih =>
      intro x hx hn
      have hm : f x i ∈ coefficients f i := ⟨x,hx,rfl⟩
      obtain ⟨r,hr⟩ := (mem_iff_eq_smul_generator _).mp hm
      have hgen : generator (coefficients f i) ≠ 0 := by
        intro hz
        rw [hz,smul_zero] at hr
        exact hn hr
      let p : Pivot f := ⟨i,hgen⟩
      have hv : r • vector f p ∈ U := U.smul_mem r (Submodule.subset_span ⟨p,rfl⟩)
      have hzero : f (x - r • vector f p) i = 0 := by
        rw [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,sub_eq_zero]
        exact hr.trans (congrArg (r • ·) (at_position f p).symm)
      suffices he : x - r • vector f p ∈ U by
        simpa only [sub_add_cancel] using U.add_mem he hv
      by_cases h : x - r • vector f p = 0
      · rw [h]; exact U.zero_mem
      obtain ⟨j,hj,hne⟩ := last f hf h
      refine ih j ?_ _ hj hne
      rcases lt_trichotomy j i with hj' | rfl | hj'
      · exact hj'
      · exact (hne hzero).elim
      · apply False.elim
        apply hne
        rw [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,hx j hj',
          above f p j hj',smul_zero,sub_zero]
  intro x _
  by_cases h : x = 0
  · rw [h]; exact U.zero_mem
  obtain ⟨i,hi,hn⟩ := last f hf h
  exact step i x hi hn

end Leading

theorem free_of_embedding [IsDomain B] [IsPrincipalIdealRing B] (f : M →ₗ[B] ι →₀ B)
    (hf : Function.Injective f) : Module.Free B M := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hw : WellFounded ((· < ·) : ι → ι → Prop) := IsWellOrder.wf (r := WellOrderingRel)
  exact Module.Free.of_basis (Basis.mk (Leading.independent f) (Leading.span f hf hw))

theorem submodule_free [IsDomain B] [IsPrincipalIdealRing B] [Module.Free B M]
    (N : Submodule B M) : Module.Free B N :=
  let b := Module.Free.chooseBasis B M
  free_of_embedding (b.repr.toLinearMap.comp N.subtype) (b.repr.injective.comp N.injective_subtype)

end
end CharTwo.Family
