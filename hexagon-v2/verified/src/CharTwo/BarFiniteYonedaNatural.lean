import CharTwo.BarFiniteYonedaRestriction

/-!
# Restriction of the finite sequence algebra

Restriction is first defined on representatives and descends by
restricting every arrow of a zigzag. The resulting degree maps are the
coefficients of an algebra homomorphism natural under forgetting.
-/

namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B) (hF : ∀ a, θ (F a) = ε a)
    {X Y U V : Obj B} {X' Y' U' V' : Obj A} {p q n : ℕ}

namespace FiniteExtension
variable [Module.Finite K B]

def restrict (x : FiniteExtension θ n) : FiniteExtension ε n :=
  ⟨x.val.restrict F hF,x.terms.restrict F hF⟩

theorem Step.restrict {x y : FiniteExtension θ n} (h : x.Step y) :
    (x.restrict F hF).Step (y.restrict F hF) := Extension.Diagram.restrict F hF h

theorem Same.restrict {x y : FiniteExtension θ n} (h : x.Same y) :
    (x.restrict F hF).Same (y.restrict F hF) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact Relation.EqvGen.trans _ _ _ ih ik
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (Step.restrict F hF h)

def restrictDegree : Classes θ n → Classes ε n :=
  Quotient.lift (fun x => (x.restrict F hF).project)
    (fun _ _ h => project_eq.mpr (Same.restrict F hF h))

theorem restrictDegree_project (x : FiniteExtension θ n) :
    restrictDegree F hF x.project = (x.restrict F hF).project := rfl

variable [CharP K 2] [Module.Finite K A]

theorem bar_restrictDegree (x : Classes θ n) :
    (bar ε n (restrictDegree F hF x)).val = augmentedMap F hF (bar θ n x).val := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  exact Extension.value_restrict F hF _

omit [Module.Finite K B] [Module.Finite K A] [CharP K 2] in
theorem component_augmentedMap (x : augmented θ) (q : ℕ) :
    component K (Resolution.V ε) q (augmentedMap F hF x) =
      augmentedMap F hF (component K (Resolution.V θ) q x) := by
  obtain ⟨N,hN⟩ := sum_components x
  rw [← hN,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hp := component_mem K (Resolution.V θ) x p
  have hq := map_mem_degree (augmentationMap F hF) hp
  by_cases e : q = p
  · subst q
    exact (component_same hq).trans (congrArg (augmentedMap F hF) (component_same hp).symm)
  · exact (component_other hq e).trans
      (((congrArg (augmentedMap F hF) (component_other hp e)).trans (map_zero _)).symm)

namespace Graded

def restrict : Graded θ →ₐ[K] Graded ε :=
  (comparison ε).symm.toAlgHom.comp ((Total.restrict F hF).comp (comparison θ).toAlgHom)

theorem comparison_restrict (x : Graded θ) :
    comparison ε (restrict F hF x) = Total.restrict F hF (comparison θ x) :=
  (comparison ε).apply_symm_apply _

theorem bar_restrict (x : Graded θ) :
    barAlgebra ε (restrict F hF x) = augmentedMap F hF (barAlgebra θ x) := by
  change Total.comparison ε (comparison ε (restrict F hF x)) = _
  rw [comparison_restrict,Total.comparison_restrict]
  rfl

theorem restrict_incl (x : Classes θ n) :
    restrict F hF (incl x) = incl (restrictDegree F hF x) := by
  apply (barAlgebra ε).injective
  rw [bar_restrict,bar_incl,bar_incl,bar_restrictDegree]

theorem restrict_project (x : FiniteExtension θ n) :
    restrict F hF (incl x.project) = incl (x.restrict F hF).project := restrict_incl F hF _

theorem restrict_coeff (x : Graded θ) (n : ℕ) :
    (restrict F hF x).coeff n = restrictDegree F hF (x.coeff n) := by
  apply (bar ε n).injective
  apply Subtype.ext
  rw [bar_restrictDegree,← component_bar,← component_bar,bar_restrict,component_augmentedMap]

theorem restrict_grade {x : Graded θ} (h : x ∈ grade θ n) :
    restrict F hF x ∈ grade ε n := by
  obtain ⟨y,rfl⟩ := mem_grade.mp h
  exact ⟨_,(restrict_incl F hF y).symm⟩

end Graded
end FiniteExtension

end
end CharTwo.Bar.Yoneda
