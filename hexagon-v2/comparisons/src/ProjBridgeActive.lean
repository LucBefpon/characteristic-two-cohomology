import ProjBridgeIdeal

/-! Delete coordinates that vanish identically on the chosen projective
subvariety. The polynomial homomorphisms preserve every homogeneous
component, and adjoining the deleted variables back as zero is inverse
modulo the input homogeneous prime. -/
noncomputable section
namespace ProjBridge
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K ι κ : Type} [Field K]

theorem homogeneous_comap (F : MvPolynomial ι K →ₐ[K] MvPolynomial κ K)
    (hF : ∀ (n : ℕ) (f : MvPolynomial ι K), f.IsHomogeneous n → (F f).IsHomogeneous n)
    {I : Ideal (MvPolynomial κ K)} (h : I.IsHomogeneous (homogeneousSubmodule κ K)) :
    (I.comap F.toRingHom).IsHomogeneous (homogeneousSubmodule ι K) := by
  intro n f hf
  have he : F (homogeneousComponent n f) = homogeneousComponent n (F f) := by
    rw [← sum_homogeneousComponent f, map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous i f),
      homogeneousComponent_of_mem (hF _ _ (homogeneousComponent_isHomogeneous i f))]
    split
    · rfl
    · exact map_zero F
  have hm : F (homogeneousComponent n f) ∈ I := by
    rw [he]
    exact (mem_iff_homogeneousComponent_mem h (F f)).mp hf n
  rw [← decomposition.decompose'_apply] at hm
  exact hm

namespace ProjectiveSpace

variable (J : ProjectiveSpace ι K)

/-- Variables not in the homogeneous prime. -/
abbrev Active := {i : ι // X i ∉ J.val.asIdeal}

theorem nonempty : Nonempty J.Active := by
  obtain ⟨i,hi⟩ := J.property.2
  exact ⟨i,hi⟩

def keep : MvPolynomial J.Active K →ₐ[K] MvPolynomial ι K := rename Subtype.val

def projectVar (i : ι) : MvPolynomial J.Active K := by
  classical
  exact if h : X i ∉ J.val.asIdeal then X ⟨i,h⟩ else 0

def project : MvPolynomial ι K →ₐ[K] MvPolynomial J.Active K := aeval J.projectVar

theorem keep_X (i : J.Active) : J.keep (X i) = X i.val := rename_X _ _

theorem project_X (i : J.Active) : J.project (X i.val) = X i := by
  rw [project,aeval_X,projectVar,dite_eq_left i.property]

theorem project_inactive {i : ι} (hi : X i ∈ J.val.asIdeal) : J.project (X i) = 0 := by
  rw [project,aeval_X,projectVar,dite_eq_right (not_not.mpr hi)]

theorem keep_homogeneous (n : ℕ) (f : MvPolynomial J.Active K) (hf : f.IsHomogeneous n) :
    (J.keep f).IsHomogeneous n := hf.rename_isHomogeneous

theorem project_homogeneous (n : ℕ) (f : MvPolynomial ι K) (hf : f.IsHomogeneous n) :
    (J.project f).IsHomogeneous n := by
  have h (i : ι) : (J.projectVar i).IsHomogeneous 1 := by
    unfold projectVar
    split
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  simpa only [one_mul,project] using hf.aeval J.projectVar h

def reduced : ProjectiveIdeal K J.Active where
  point := PrimeSpectrum.comap J.keep.toRingHom J.val
  homogeneous := homogeneous_comap J.keep J.keep_homogeneous J.property.1
  active i := by
    change J.keep (X i) ∉ J.val.asIdeal
    rw [J.keep_X]
    exact i.property

theorem project_keep (f : MvPolynomial J.Active K) : J.project (J.keep f) = f := by
  have he : J.project.comp J.keep = AlgHom.id K _ := by
    ext i
    rw [AlgHom.comp_apply,J.keep_X,J.project_X,AlgHom.id_apply]
  exact DFunLike.congr_fun he f

theorem keep_project_mod (f : MvPolynomial ι K) :
    J.keep (J.project f) - f ∈ J.val.asIdeal := by
  let v := Ideal.Quotient.mkₐ K J.val.asIdeal
  have he : v.comp (J.keep.comp J.project) = v := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply]
    by_cases hi : X i ∈ J.val.asIdeal
    · rw [J.project_inactive hi,map_zero,map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hi).symm
    · rw [J.project_X ⟨i,hi⟩,J.keep_X]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun he f

theorem project_test {I : Ideal (MvPolynomial ι K)} (h : J.val.asIdeal ≤ I)
    (f : MvPolynomial ι K) : J.keep (J.project f) ∈ I ↔ f ∈ I := by
  have ht := h (J.keep_project_mod f)
  exact ⟨fun hf => by simpa only [sub_sub_cancel] using I.sub_mem hf ht,
    fun hf => by simpa only [sub_add_cancel] using I.add_mem ht hf⟩

end ProjectiveSpace
end ProjBridge
end
