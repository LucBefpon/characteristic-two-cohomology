import CanonicalOrbitForm
import CharTwo.SymbolCanonicalGlobal
import CharTwo.VertexStageFixed

/-!
# Degree and equivariance tests for the comparison

The natural action on forms and the componentwise action on sections
are compared on points. Smooth separation upgrades this comparison to
intertwining in both directions over every commutative test algebra.
-/

namespace CanonicalOrbit
noncomputable section
open PhaseTwo.ManuscriptPicard (poly canonical)
open PhaseTwo.ManuscriptVolume (Jacobian)
open scoped Classical
set_option autoImplicit false
variable {R K ι : Type} [Field K] [CommRing R] [Algebra K R] {J : poly K ι R}

open CharTwo CharTwo.Canonical CharTwo.AffineGroup

theorem pure_section {U : IndexedAlgebra K R ℤ} (L : Internal U)
    {D : ℕ} {p : ℤ} {w : Omega U D p} (hw : Generates w) (a : R) (i : ℤ) :
    a ∈ U.space i ↔ ∀ k, k ≠ i+p → (hw.sectionsEquiv L a).val k = 0 := by
  have he (b : ℤ) : (hw.sectionsEquiv L a).val (b+p) = 0 ↔ L.proj b a = 0 := by
    change (hw.toSections L a).val (b+p) = 0 ↔ _
    rw [hw.component,LinearEquiv.map_eq_zero_iff]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  constructor
  · intro ha k hk
    obtain ⟨b,rfl⟩ : ∃ b : ℤ, k = b+p := ⟨k-p,(sub_add_cancel _ _).symm⟩
    exact (he b).mpr ((L.on_pure ha b).trans (ite_eq_right (by omega)))
  intro h
  obtain ⟨T,hT⟩ := L.decompose a
  rw [← hT]
  apply Submodule.sum_mem
  intro b _
  by_cases hb : b = i
  · subst b
    exact L.homogeneous i a
  rw [(he b).mp (h (b+p) (by omega))]
  exact Submodule.zero_mem _

theorem homogeneous_form (hJ : Function.Bijective (fun a : R => a • J))
    (α : Kˣ → R ≃ₐ[K] R) (j : ℤ)
    (hd : ∀ c s, J.val (α c ∘ s) = (↑(c^j) : K) • α c (J.val s))
    (a : R) (i : ℤ) :
    (∀ c, α c a = (↑(c^i) : K) • a) ↔
    ∀ c, pushForm (α c) (volumeEquiv hJ a) = (↑(c^(i+j)) : K) • volumeEquiv hJ a := by
  have he (c : Kˣ) :
      pushForm (α c) (volumeEquiv hJ a) = (↑(c^(i+j)) : K) • volumeEquiv hJ a ↔
        α c a = (↑(c^i) : K) • a := by
    rw [volume_natural hJ (α c) _ (hd c),add_comm i j,zpow_add,Units.val_mul,← smul_smul]
    rw [(smul_right_injective _ (c^j).ne_zero).eq_iff]
    constructor
    · intro h
      have hu := congrArg (fun v : canonical K ι R => v J) h
      simpa only [LinearMap.smul_apply,volumeEquiv_apply] using hu
    intro h
    apply form_ext hJ
    rw [volumeEquiv_apply,LinearMap.smul_apply,volumeEquiv_apply,h]
  exact ⟨fun h c => (he c).mpr (h c),fun h c => (he c).mp (h c)⟩

variable {A M N : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem along_equiv (sep : G.separating) (V : G.Representation M) (e : M ≃ₗ[K] N) :
    ∃ W : G.Representation N,
      (∀ g z, W.onPoints g (e z) = e (V.onPoints g z)) ∧
      V.TestMap W e.toLinearMap ∧ W.TestMap V e.symm.toLinearMap := by
  obtain ⟨W,hw⟩ := Representation.induce V e.symm.toLinearMap e.symm.injective
    (fun u z => ⟨e (V.action u (e.symm z)),e.symm_apply_apply _⟩)
  have he (g : G.Point K) (z : M) : W.onPoints g (e z) = e (V.onPoints g z) := by
    apply e.symm.injective
    have ht := (Representation.intertwines_points sep _ _ _).mp hw g (e z)
    simp only [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at ht ⊢
    exact ht.symm
  exact ⟨W,he,(Representation.intertwines_test _ _ _).mp
    ((Representation.intertwines_points sep _ _ _).mpr he),
    (Representation.intertwines_test _ _ _).mp hw⟩

#print axioms CanonicalOrbit.pure_section
#print axioms CanonicalOrbit.homogeneous_form
#print axioms CanonicalOrbit.along_equiv

end
end CanonicalOrbit
