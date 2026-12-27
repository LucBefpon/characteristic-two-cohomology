import CharTwo.BarYonedaSequence
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Arbitrary injective resolutions of the augmentation module

A resolution is represented by the direct sum of its terms. This
allows composition and chain homotopies to be written on one module,
with the degree specified as a property. Its terms can be any
injective modules, including infinite-dimensional ones.
-/

namespace CharTwo.Bar.Alternate
noncomputable section
open Resolution
open scoped DirectSum
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

structure Model (ε : A →ₐ[K] K) where
  space : Type
  [group : AddCommGroup space]
  [action : Module A space]
  [scalar : Module K space]
  [tower : IsScalarTower K A space]
  term : ℕ → Submodule A space
  independent : iSupIndep term
  exhaustive : (⨆ n, term n) = ⊤
  d : Module.End A space
  up : ∀ n, ∀ x ∈ term n, d x ∈ term (n+1)
  start : Ground ε →ₗ[A] space
  first : ∀ c, start c ∈ term 0
  mono : Function.Injective start
  exact₀ : ∀ x ∈ term 0, d x = 0 ↔ ∃ c, start c = x
  exact : ∀ n, ∀ x ∈ term (n+1), d x = 0 ↔ ∃ y ∈ term n, d y = x
  injective : ∀ n, IsInjectiveModule A (term n)

attribute [instance] Model.group Model.action Model.scalar Model.tower

namespace Model
variable {ε : A →ₐ[K] K} (R S : Model ε)

abbrev Arrow := R.space →ₗ[A] S.space

def step (n : ℕ) : R.term n →ₗ[A] R.term (n+1) :=
  (R.d.comp (R.term n).subtype).codRestrict _ fun x => R.up n x.val x.property

theorem step_val (n : ℕ) (x : R.term n) : (R.step n x).val = R.d x.val := rfl

def beginMap : Ground ε →ₗ[A] R.term 0 := R.start.codRestrict _ R.first

theorem beginMap_injective : Function.Injective R.beginMap :=
  fun _ _ he => R.mono (congrArg Subtype.val he)

@[simp] theorem d_start (c : Ground ε) : R.d (R.start c) = 0 :=
  (R.exact₀ _ (R.first c)).mpr ⟨c,rfl⟩

theorem direct : DirectSum.IsInternal R.term :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top R.independent R.exhaustive

def collapse : (⨁ n, R.term n) ≃ₗ[A] R.space :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap R.term) R.direct

theorem decompose_term {n : ℕ} (x : R.term n) :
    R.collapse.symm x.val = DirectSum.lof A ℕ (fun m => ↥(R.term m)) n x := by
  apply R.collapse.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (DirectSum.coeLinearMap_lof R.term n x).symm

variable {X : Type} [AddCommGroup X] [Module A X]

def assemble (f : ∀ n, R.term n →ₗ[A] X) : R.space →ₗ[A] X :=
  (DirectSum.toModule A ℕ X f).comp R.collapse.symm.toLinearMap

theorem assemble_apply (f : ∀ n, R.term n →ₗ[A] X) (n : ℕ) {x : R.space}
    (hx : x ∈ R.term n) : R.assemble f x = f n ⟨x,hx⟩ := by
  change DirectSum.toModule A ℕ X f (R.collapse.symm (⟨x,hx⟩ : R.term n).val) = _
  rw [R.decompose_term,DirectSum.toModule_lof]

theorem linear_ext {f g : R.space →ₗ[A] X}
    (h : ∀ n, ∀ x ∈ R.term n, f x = g x) : f = g := by
  have he : (⨆ n, R.term n) ≤ LinearMap.ker (f-g) :=
    iSup_le fun n x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h n x hx))
  rw [R.exhaustive,top_le_iff,LinearMap.ker_eq_top] at he
  exact sub_eq_zero.mp he

@[simp] theorem d_sq (x : R.space) : R.d (R.d x) = 0 := by
  have he : R.d.comp R.d = 0 := by
    apply R.linear_ext
    intro n x hx
    exact (R.exact n _ (R.up n x hx)).mpr ⟨x,hx,rfl⟩
  exact LinearMap.congr_fun he x

end Model

/-- Extend a map to the next input term, given vanishing on the
kernel of its differential. No projectivity of the source is used. -/
theorem extend_map {U W J : Type} [AddCommGroup U] [AddCommGroup W] [AddCommGroup J]
    [Module A U] [Module A W] [Module A J] (inj : IsInjectiveModule A J)
    (d : U →ₗ[A] W) (f : U →ₗ[A] J) (h : ∀ x, d x = 0 → f x = 0) :
    ∃ g : W →ₗ[A] J, ∀ x, g (d x) = f x := by
  let p := (LinearMap.ker d).liftQ f (fun x hx => LinearMap.mem_ker.mpr (h x hx))
  obtain ⟨g,hg⟩ := inj (LinearMap.range d).subtype Subtype.val_injective
    (p.comp d.quotKerEquivRange.symm.toLinearMap)
  refine ⟨g,fun x => ?_⟩
  have he := LinearMap.congr_fun hg ⟨d x,x,rfl⟩
  change g (d x) = p (d.quotKerEquivRange.symm ⟨d x,_⟩) at he
  exact he.trans (congrArg p (d.quotKerEquivRange_symm_apply_image x ⟨x,rfl⟩))

end
end CharTwo.Bar.Alternate
