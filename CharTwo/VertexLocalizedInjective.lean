import CharTwo.VertexLocalizedMaps

/-!
# Localization of injective modules over noetherian rings

For a map on an arbitrary ideal of the localization, clear denominators
on the contracted ideal. Injectivity gives a solution over the original
ring. Divide by the common denominator, then use the fact that the
contracted ideal generates the ideal upstairs.
-/

noncomputable section
namespace CharTwo.Vertex.Injective
set_option autoImplicit false
open Bar

variable {R T M E : Type} [CommRing R] [CommRing T] [Algebra R T] (S : Submonoid R)
    [IsLocalization S T] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] [Module T E] [IsScalarTower R T E]

theorem localized_injective (l : M →ₗ[R] E) [IsLocalizedModule S l] (h : IsInjectiveModule R M) :
    IsInjectiveModule T E := by
  apply baer_iff.mp
  intro I f
  let J := I.comap (algebraMap R T)
  let i : J →ₗ[R] I := {
    toFun x := ⟨algebraMap R T x.val,x.property⟩
    map_add' x y := Subtype.ext (map_add _ _ _)
    map_smul' c x := Subtype.ext (map_smul (Algebra.linearMap R T) c x.val) }
  let := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
  obtain ⟨s,g,hg⟩ := lift_finite S l ((f.restrictScalars R).comp i)
  obtain ⟨y,hy⟩ := baer_iff.mpr h J g
  let z := IsLocalization.mk' T 1 s • l y
  have hz : algebraMap R T s.val • z = l y := by
    rw [show z = _ from rfl,smul_smul,IsLocalization.mk'_spec',map_one,one_smul]
  have hi (a : J) : f (i a) = (i a).val • z := by
    apply (IsLocalization.map_units T s).smul_left_cancel.mp
    have he := hg a
    change l (g a) = s.val • f (i a) at he
    rw [hy,map_smul,←IsScalarTower.algebraMap_smul T a.val (l y),
      ←IsScalarTower.algebraMap_smul T s.val (f (i a))] at he
    rw [←he,smul_comm (algebraMap R T s.val) (i a).val,hz]
    rfl
  refine ⟨z,fun b => ?_⟩
  obtain ⟨⟨a,t⟩,ht⟩ := IsLocalization.surj S b.val
  change b.val * algebraMap R T t.val = algebraMap R T a at ht
  have ha : a ∈ J := by
    change algebraMap R T a ∈ I
    rw [←ht]
    exact Ideal.mul_mem_right _ _ b.property
  have e : algebraMap R T t.val • b = i ⟨a,ha⟩ := Subtype.ext ((mul_comm _ _).trans ht)
  apply (IsLocalization.map_units T t).smul_left_cancel.mp
  rw [←map_smul,e,hi,←e]
  exact mul_smul (algebraMap R T t.val) b.val z

end CharTwo.Vertex.Injective
