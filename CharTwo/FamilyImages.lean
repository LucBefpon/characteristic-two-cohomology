import CharTwo.FamilyParameter

/-!
# Detecting images inside extended Rees rings

A Laurent polynomial lies in the image exactly when each coefficient
lifts at the indicated stage. This also proves that the map is an
algebra map over the whole polynomial ring.
-/
namespace CharTwo.Increasing.Preserves
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {U : Increasing K R} {V : Increasing K S} {f : R →ₐ[K] S} (h : U.Preserves V f)


theorem parameter : h.reesMap U.parameter = V.parameter := by
  unfold Increasing.parameter
  rw [reesMap_incl]
  apply congrArg
  exact Subtype.ext (map_one _)

def paramMap : U.rees →ₐ[Polynomial K] V.rees :=
  ⟨h.reesMap.toRingHom,fun p => by
    have eq : h.reesMap.comp (Polynomial.aeval U.parameter) =
        Polynomial.aeval V.parameter := by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply,Polynomial.aeval_X,Polynomial.aeval_X,h.parameter]
    exact DFunLike.congr_fun eq p⟩

theorem param_coeff (x : U.rees) (i : ℤ) : (h.paramMap x).val.coeff i = f (x.val.coeff i) :=
  h.coeff x i

theorem param_injective (hf : Function.Injective f) : Function.Injective h.paramMap := by
  intro x y e
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext i
  apply hf
  rw [← h.param_coeff x,← h.param_coeff y,e]

theorem param_image (y : V.rees) :
    (∃ x, h.paramMap x = y) ↔ ∀ i : ℤ, ∃ x ∈ U.space i, f x = y.val.coeff i := by
  constructor
  · rintro ⟨x,rfl⟩ i
    exact ⟨_,x.property i,(h.param_coeff x i).symm⟩
  · intro hy
    change y ∈ h.paramMap.range
    rw [← V.toIndexedAlgebra.total y]
    apply h.paramMap.range.sum_mem
    intro i _
    obtain ⟨x,hx,he⟩ := hy i
    refine ⟨U.toIndexedAlgebra.incl i ⟨x,hx⟩,?_⟩
    exact (h.reesMap_incl i ⟨x,hx⟩).trans
      (congrArg (V.toIndexedAlgebra.incl i) (Subtype.ext he))

theorem param_onto (hf : ∀ i, ∀ y ∈ V.space i, ∃ x ∈ U.space i, f x = y) :
    Function.Surjective h.paramMap :=
  fun y => (h.param_image y).mpr fun i => hf i _ (y.property i)

end
end CharTwo.Increasing.Preserves
