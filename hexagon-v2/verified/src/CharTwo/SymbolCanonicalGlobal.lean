import CharTwo.SymbolCanonicalModule

/-!
# One equivariant module isomorphism on the full graded direct sum

The action on the direct sum is a rational coaction. Each component
recovers the graded dual of the local cohomology action. Both directions
of the isomorphism are equivariant over arbitrary test algebras.
-/
namespace CharTwo.Canonical
noncomputable section
set_option autoImplicit false
open AffineGroup
open scoped TensorProduct
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {X : G.AlgebraAction R} {U : IndexedAlgebra K R ℤ}
  {D : ℕ} {p : ℤ}

theorem Graded.projection (h : Graded U X) (L : Internal U) (g : G.Point K) (i : ℤ) (x : R) :
    L.projection i (X.act g x) = h.scalar g i (L.projection i x) := by
  apply Subtype.ext
  change L.proj i (X.act g x) = X.act g (L.proj i x)
  obtain ⟨T,hT⟩ := L.decompose x
  rw [←hT,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L.on_pure (h g j _ (L.homogeneous j x)),L.on_pure (L.homogeneous j x)]
  split
  · rfl
  exact (map_zero _).symm

namespace Generates
variable {w : Omega U D p} (hw : Generates w) (L : Internal U)

theorem section_generator :
    (hw.sectionsEquiv L 1).val p = w ∧ ∀ j, j ≠ p → (hw.sectionsEquiv L 1).val j = 0 := by
  constructor
  · have hone : L.projection 0 1 = ⟨1,U.one⟩ := Subtype.ext (L.fixed U.one)
    change (hw.toSections L 1).val p = w
    rw [hw.component_to L 1 0 p (zero_add p),hone,hw.equivTo_apply,omegaMul_unit]
  intro j hn
  have hz : L.projection (j-p) 1 = 0 :=
    Subtype.ext ((L.on_pure U.one _).trans (ite_eq_right (by omega)))
  change (hw.toSections L 1).val j = 0
  rw [hw.component_to L 1 (j-p) j (sub_add_cancel _ _),hz,map_zero]

theorem section_action (h : Graded U X) (hg : ∀ g, h.omegaAction D p g w = w)
    (g : G.Point K) (x : R) (j : ℤ) :
    (hw.sectionsEquiv L (X.act g x)).val j =
      h.omegaAction D j g ((hw.sectionsEquiv L x).val j) := by
  obtain ⟨i,rfl⟩ : ∃ i, j=i+p := ⟨j-p,(sub_add_cancel _ _).symm⟩
  rw [hw.sectionsEquiv_component,hw.sectionsEquiv_component,h.projection,
    h.omegaAction_scale,hg]

theorem section_representation (h : Graded U X) (hg : ∀ g, h.omegaAction D p g w = w) :
    ∃ Y : G.Representation (sections U D),
      (∀ g z j, (Representation.onPoints Y g z).val j = h.omegaAction D j g (z.val j)) ∧
      Y.coact (hw.sectionsEquiv L 1) = hw.sectionsEquiv L 1 ⊗ₜ[K] (1 : A) ∧
      Representation.TestMap X.rep Y (hw.sectionsEquiv L).toLinearMap ∧
      Representation.TestMap Y X.rep (hw.sectionsEquiv L).symm.toLinearMap := by
  let e := hw.sectionsEquiv L
  obtain ⟨Y,hY⟩ := Representation.induce X.rep e.symm.toLinearMap e.symm.injective
    (fun u z => ⟨e (X.rep.action u (e.symm z)),e.symm_apply_apply _⟩)
  have hb (u : G.Dual) (z : sections U D) :
      X.rep.action u (e.symm z) = e.symm (Y.action u z) :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mp hY u z
  have hf (u : G.Dual) (x : R) : Y.action u (e x) = e (X.rep.action u x) := by
    apply e.symm.injective
    rw [←hb,e.symm_apply_apply,e.symm_apply_apply]
  have he : X.rep.Intertwines Y e.toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr hf
  refine ⟨Y,?_,?_,(Representation.intertwines_test _ _ _).mp he,
    (Representation.intertwines_test _ _ _).mp hY⟩
  · intro g z j
    obtain ⟨x,rfl⟩ := e.surjective z
    have hv : Representation.onPoints Y g (e x) = e (Representation.onPoints X.rep g x) :=
      hf (G.pointDual g) x
    rw [hv,X.act_rep]
    exact hw.section_action L h hg g x j
  change Y.coact (e.toLinearMap 1) = _
  rw [he,show X.rep.coact 1 = 1 ⊗ₜ[K] (1 : A) from map_one X.ρ,
    TensorProduct.map_tmul]
  rfl

end Generates

def Graded.ModuleShift (h : Graded U X) (L : Internal U) (D : ℕ) (p : ℤ) : Prop :=
  ∃ (w : Omega U D p) (M : Module R (sections U D))
    (_ : IsScalarTower K R (sections U D)) (e : R ≃ₗ[R] sections U D)
    (Y : G.Representation (sections U D)),
    Generates w ∧ SectionMultiplication M ∧
    (∀ x i, (e x).val (i+p) = omegaMul (L.projection i x) w) ∧
    (e 1).val p = w ∧ (∀ j, j ≠ p → (e 1).val j = 0) ∧
    (∀ g z j, (Representation.onPoints Y g z).val j = h.omegaAction D j g (z.val j)) ∧
    Y.coact (e 1) = e 1 ⊗ₜ[K] (1 : A) ∧
    Representation.TestMap X.rep Y (e.restrictScalars K).toLinearMap ∧
    Representation.TestMap Y X.rep (e.restrictScalars K).symm.toLinearMap

theorem Graded.FixedGenerator.module_shift {h : Graded U X}
    (hw : h.FixedGenerator D p) (L : Internal U) : h.ModuleShift L D p := by
  obtain ⟨w,hw,hg⟩ := hw
  obtain ⟨Y,hY⟩ := hw.section_representation L h hg
  exact ⟨w,hw.sectionModule L,hw.section_tower L,hw.moduleEquiv L,Y,hw,hw.section_multiplication L,
    hw.moduleEquiv_component L,(hw.section_generator L).1,(hw.section_generator L).2,hY⟩

end
end CharTwo.Canonical
