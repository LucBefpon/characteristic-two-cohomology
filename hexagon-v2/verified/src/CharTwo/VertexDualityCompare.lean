import CharTwo.VertexDualityCharacter
import CharTwo.SymbolCanonicalGlobal

/-!
# The graded comparison with the top local cohomology dual

Compare on all finite sums, using the actual multiplication on the
ordinary Ext group and the dual of multiplication on local cohomology.
The target has the shift by the total degree s of the top form.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P R : Type} [Field K] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R] [IsScalarTower K P R]
    {U : IndexedAlgebra K P ℤ} {W : IndexedAlgebra K R ℤ}
    (L : Internal U) (N : Internal W) (H : Over U W)
    {n D s : ℕ} {w : Omega W D D} (hw : Generates w)
    (Z : Generator U W n ((D : ℤ) - s))

def concentrated (j : ℤ) (y : sections W D) : Prop := ∀ i, i ≠ j → y.val i = 0

omit [Algebra P R] [IsScalarTower K P R] in
theorem concentrated_iff (x : R) (j : ℤ) :
    concentrated j (hw.sectionsEquiv N x) ↔ x ∈ W.space (j-D) := by
  constructor
  · intro h
    obtain ⟨T,hT⟩ := N.decompose x
    rw [←hT]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i = j-D
    · rw [hi]; exact N.homogeneous _ _
    have he : N.projection i x = 0 := by
      apply (hw.equiv i).injective
      rw [map_zero,←hw.component N x i]
      exact h _ (by omega)
    rw [show N.proj i x = 0 from congrArg Subtype.val he]
    exact Submodule.zero_mem _
  intro hx i hi
  have he : N.projection (i-D) x = 0 :=
    Subtype.ext ((N.on_pure hx _).trans (ite_eq_right (by omega)))
  change (hw.toSections N x).val i = 0
  rw [hw.component_to N x (i-D) i (sub_add_cancel _ _),he,map_zero]

def comparison : sections W D ≃ₗ[K] Ext K P R n :=
  (hw.sectionsEquiv N).symm.trans Z.linear

theorem comparison_apply (x : R) :
    comparison N hw Z (hw.sectionsEquiv N x) = Z.linear x := by
  rw [comparison,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

include L H in
theorem comparison_degree (j : ℤ) (y : sections W D) :
    comparison N hw Z y ∈ degree U W n (j-s) ↔ concentrated j y := by
  obtain ⟨x,rfl⟩ := (hw.sectionsEquiv N).surjective y
  rw [comparison_apply,concentrated_iff]
  change Z.equiv x ∈ _ ↔ _
  rw [Z.graded L N H,show j-s-((D : ℤ)-s) = j-D by omega]

theorem comparison_mul (a : R) (y : sections W D) :
    comparison N hw Z (sectionScale (hw.sectionModule N) a y) =
      mult a (comparison N hw Z y) := by
  obtain ⟨x,rfl⟩ := (hw.sectionsEquiv N).surjective y
  have h : sectionScale (hw.sectionModule N) a (hw.sectionsEquiv N x) =
      hw.sectionsEquiv N (a*x) := by
    let := hw.sectionModule N
    exact (map_smul (hw.moduleEquiv N) a x).symm
  rw [h,comparison_apply,comparison_apply,Z.linear_mul]

namespace Generator
variable {p : ℤ} (E : Generator U W n p)

@[instance_reducible] def extModule : Module R (Ext K P R n) :=
  E.linear.symm.toAddEquiv.module R

def moduleEquiv :
    letI := E.extModule
    R ≃ₗ[R] Ext K P R n :=
  (E.linear.symm.toAddEquiv.linearEquiv R).symm

theorem tower :
    letI := E.extModule
    IsScalarTower K R (Ext K P R n) := by
  let := E.extModule
  refine ⟨fun c a z => ?_⟩
  obtain ⟨x,rfl⟩ := E.moduleEquiv.surjective z
  rw [←map_smul,←map_smul,smul_assoc]
  exact map_smul E.linear c (a • x)

theorem actual (a : R) (y : Ext K P R n) :
    letI := E.extModule
    a • y = mult a y := by
  let := E.extModule
  obtain ⟨x,rfl⟩ := E.moduleEquiv.surjective y
  rw [←map_smul]
  exact E.linear_mul _ _

end Generator

def moduleComparison :
    letI := hw.sectionModule N
    letI := Z.extModule
    sections W D ≃ₗ[R] Ext K P R n :=
  (hw.moduleEquiv N).symm.trans Z.moduleEquiv

end
end CharTwo.Canonical.Ambient
