import CharTwo.VertexGradedPieces
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The extension criterion for graded injectivity

Extension along monomorphisms suffices, by passing through the graded
image. Factoring through the image requires only sectionwise linear
extension over the field.
-/

noncomputable section
namespace CharTwo.Canonical.Pieces
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {M X Y : Pieces U}

/-- Lift through the image, then extend the linear map by a complement. -/
theorem extend_vector {A B C : Type} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommGroup C] [Module K C] (u : A →ₗ[K] B) (f : A →ₗ[K] C)
    (h : LinearMap.ker u ≤ LinearMap.ker f) : ∃ g : B →ₗ[K] C, ∀ x, g (u x) = f x := by
  let a := (u.ker.liftQ f h).comp u.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := LinearMap.exists_extend a
  refine ⟨g,fun x => ?_⟩
  have hx := LinearMap.congr_fun hg (u.quotKerEquivRange (u.ker.mkQ x))
  change g (u x) = u.ker.liftQ f h
    (u.quotKerEquivRange.symm (u.quotKerEquivRange (u.ker.mkQ x))) at hx
  rwa [LinearEquiv.symm_apply_apply] at hx

namespace Hom

variable (u : X.Hom Y)

def image : Pieces U where
  env := Y.env
  part j := LinearMap.range ((Y.part j).subtype.comp (u.app j))
  mul := by
    rintro i j a x ha ⟨b,rfl⟩
    refine ⟨X.scale ⟨a,ha⟩ j b,?_⟩
    rw [LinearMap.comp_apply,u.commute]
    rfl

def imageTo : u.image.Hom Y where
  app j := Submodule.inclusion (show u.image.part j ≤ Y.part j by
    rintro _ ⟨x,rfl⟩
    exact (u.app j x).property)
  commute _ _ := rfl

theorem imageTo_injective (j : ℤ) : Function.Injective (u.imageTo.app j) :=
  fun _ _ h => Subtype.ext (congrArg (fun v : Y.part j => v.val) h)

theorem imageTo_mem (j : ℤ) (x : u.image.part j) : ∃ y, u.app j y = u.imageTo.app j x := by
  obtain ⟨y,hy⟩ := x.property
  exact ⟨y,Subtype.ext hy⟩

theorem factor (f : X.Hom M) (h : ∀ j, LinearMap.ker (u.app j) ≤ LinearMap.ker (f.app j)) :
    ∃ w : u.image.Hom M, ∀ j x, w.app j ⟨(u.app j x).val,x,rfl⟩ = f.app j x := by
  choose g hg using fun j => extend_vector (u.app j) (f.app j) (h j)
  refine ⟨⟨fun j => (g j).comp (u.imageTo.app j),?_⟩,fun j x => hg j x⟩
  intro i j a x
  obtain ⟨y,hy⟩ := u.imageTo_mem j x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,u.imageTo.commute,←hy,←u.commute,hg,hg,f.commute]

end Hom

theorem injective_iff_mono : M.Injective ↔ M.MonoInjective := by
  constructor
  · intro h X Y u f hu
    exact h X Y u f fun j => by rw [LinearMap.ker_eq_bot.mpr (hu j)]; exact bot_le
  intro h X Y u f hu
  obtain ⟨w,hw⟩ := u.factor f hu
  obtain ⟨g,hg⟩ := h u.image Y u.imageTo w u.imageTo_injective
  exact ⟨g,fun j x => (hg j _).trans (hw j x)⟩

end CharTwo.Canonical.Pieces
