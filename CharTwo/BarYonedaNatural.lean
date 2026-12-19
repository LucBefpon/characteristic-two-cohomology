import CharTwo.BarYonedaRestriction
import CharTwo.BarYonedaTotal

/-!
# Naturality of the Yoneda comparison

Ordinary restriction of each exact sequence agrees with substitution
on every bar cochain. The pullback on the direct sum takes the class of
a sequence to the class of the restricted sequence.
-/
namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B) (hF : ∀ a, θ (F a) = ε a) {n : ℕ}

namespace Extension
local notation "j" => unitIdent F hF
local notation "P" => mapCycles (augmentationMap F hF)

def restrict : {n : ℕ} → Extension θ n → Extension ε n
  | _,.zero a => .zero ((j).symm.toLinearMap.comp ((restrictHom F a).comp (j).toLinearMap))
  | _,.positive e => .positive (e.restrict F j j)

theorem into_restrict (z : Cycle θ) :
    (toResolution F hF (into θ z)).comp (j).toLinearMap = into ε (P z) := by
  apply LinearMap.ext
  intro c
  change restrictI F hF (val ε c • embed θ z.val) =
    val ε c • embed ε (cochainMap (augmentationMap F hF) z.val)
  rw [map_smul,restrictI_embed]

theorem unit_restrict :
    (toResolution F hF (unitMap θ)).comp (j).toLinearMap = unitMap ε :=
  LinearMap.ext fun c => restrictI_start F hF (val ε c)

variable [Module.Finite K A] [Module.Finite K B]

theorem Checks.restrict {x : Extension θ n} {z : Cycle θ} (h : x.Checks z) :
    (x.restrict F hF).Checks (P z) := by
  cases x with
  | zero a =>
    change (unitMap θ).comp a = into θ z at h
    change (unitMap ε).comp ((j).symm.toLinearMap.comp ((restrictHom F a).comp (j).toLinearMap)) =
      into ε (P z)
    rw [← into_restrict,← h]
    apply LinearMap.ext
    intro c
    exact (restrictI_start F hF (val θ (a ((j) c)))).symm
  | positive e =>
    change e.Rep θ 0 (unitMap θ) (into θ z) at h
    have he := h.restrict F hF j j
    rw [unit_restrict,into_restrict] at he
    exact he

variable [CharP K 2]

theorem value_restrict (x : Extension θ n) :
    (x.restrict F hF).value = augmentedMap F hF x.value := by
  obtain ⟨z,hz⟩ := x.checks_some
  rw [(hz.restrict F hF).value_eq,hz.value_eq]
  rfl

theorem Same.restrict {x y : Extension θ n} (h : x.Same y) :
    (x.restrict F hF).Same (y.restrict F hF) := by
  rw [same_iff_value,value_restrict,value_restrict,same_iff_value.mp h]

end Extension

namespace Total
variable [Module.Finite K A] [Module.Finite K B] [CharP K 2]

def restrict : Total θ →ₐ[K] Total ε :=
  (comparison ε).symm.toAlgHom.comp ((augmentedMap F hF).comp (comparison θ).toAlgHom)

theorem comparison_restrict (x : Total θ) :
    comparison ε (restrict F hF x) = augmentedMap F hF (comparison θ x) :=
  (comparison ε).apply_symm_apply _

theorem restrict_project (x : Extension θ n) :
    restrict F hF (incl x.project) = incl (x.restrict F hF).project := by
  apply (comparison ε).injective
  rw [comparison_restrict,comparison_incl,comparison_incl]
  exact (x.value_restrict F hF).symm

end Total
end
end CharTwo.Bar.Yoneda
