import PhaseTwo.CoverHopfTensor

/-! # Descended coproduct, counit, antipode and covering map -/

namespace PhaseTwo.CoverHopf
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B R : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {i : R →ₐ[K] B}


section Factor
variable {U V W : Type} [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    [CommRing W] [Algebra K W]

def lower (j : V →ₐ[K] W) (hj : Function.Injective j)
    (f : U →ₐ[K] W) (hf : ∀ x, f x ∈ j.range) : U →ₐ[K] V :=
  (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (f.codRestrict j.range hf)

theorem lower_apply (j : V →ₐ[K] W) (hj : Function.Injective j)
    (f : U →ₐ[K] W) (hf : ∀ x, f x ∈ j.range) (x : U) :
    j (lower j hj f hf x) = f x :=
  congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply ⟨f x,hf x⟩)

end Factor

namespace Data
variable (d : Data π i)

include d in
theorem inj : Function.Injective i := d.extends_.injective

def delta : R →ₐ[K] R ⊗[K] R :=
  lower (tensor (L := L) i) (square d.extends_).injective
    ((Y.Δ.restrictScalars K).comp i) d.mul

theorem delta_apply (x : R) : tensor (L := L) i (d.delta x) = Y.Δ (i x) :=
  lower_apply _ _ _ _ x

def unit : R →ₐ[K] K :=
  lower (Algebra.ofId K L) (algebraMap K L).injective
    ((Y.ε.restrictScalars K).comp i) d.counit

theorem unit_apply (x : R) : algebraMap K L (d.unit x) = Y.ε (i x) :=
  lower_apply (Algebra.ofId K L) (algebraMap K L).injective
    ((Y.ε.restrictScalars K).comp i) d.counit x

def antipode : R →ₐ[K] R :=
  lower i d.inj ((Y.σ.restrictScalars K).comp i) d.inv

theorem antipode_apply (x : R) : i (d.antipode x) = Y.σ (i x) := lower_apply _ _ _ _ x

def pull : A →ₐ[K] R :=
  lower i d.inj ((π.pull.restrictScalars K).comp includeRight) d.base

theorem pull_apply (a : A) : i (d.pull a) = π.pull (1 ⊗ₜ[K] a) := lower_apply _ _ _ _ a

end Data


end
end PhaseTwo.CoverHopf
