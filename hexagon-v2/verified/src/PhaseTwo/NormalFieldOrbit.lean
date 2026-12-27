import PhaseTwo.NormalFieldRegular
import CharTwo.VertexOrbitTranslate

/-! # Testing generic regularity on one dense orbit -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
open Algebra.TensorProduct

variable {a b : B} {y : B →ₐ[K] K}

theorem Regular.orbit (h : Regular X a b) (sep : G.separating)
    (hi : Function.Injective (X.orbitAt y)) :
    ∃ c : A, c * X.orbitAt y b = X.orbitAt y a := by
  obtain ⟨d,u,hd,hu⟩ := h
  have hn : ∃ g : G.Point K, y (X.act g⁻¹ d) ≠ 0 := by
    by_contra! h
    apply hd
    apply hi
    rw [map_zero]
    exact sep (fun g => by rw [X.orbitAt_eval,h,map_zero])
  obtain ⟨g,hg⟩ := hn
  let z := y.comp (X.act g⁻¹)
  let p := productMap ((Algebra.ofId K A).comp z) G.generic⁻¹.eval
  have he := congrArg p hu
  rw [map_mul,map_mul] at he
  have hv : p (d ⊗ₜ[K] (1 : A)) = algebraMap K A (z d) := by
    rw [show p = productMap _ _ from rfl,productMap_apply_tmul,map_one,mul_one]
    rfl
  change p u * X.orbitAt z b = p (d ⊗ₜ[K] (1 : A)) * X.orbitAt z a at he
  have h₀ : (z d)⁻¹ • p u * X.orbitAt z b = X.orbitAt z a := by
    rw [smul_mul_assoc,he,hv,← Algebra.smul_def,inv_smul_smul₀ (show z d ≠ 0 from hg)]
  have hz : z = y.comp (X.act g⁻¹) := rfl
  rw [orbitAt_translate hz,orbitAt_translate hz] at h₀
  refine ⟨G.rightPull g⁻¹ ((z d)⁻¹ • p u),?_⟩
  have hh := congrArg (G.rightPull g⁻¹) h₀
  have hu' (t : A) : G.rightPull g⁻¹ (G.rightPull g t) = t := by
    rw [← AlgHom.comp_apply,← G.rightPull_mul,inv_mul_cancel,G.rightPull_one]; rfl
  rwa [map_mul,hu',hu'] at hh

open DefectGood

theorem cancel_stationary [IsDomain A] {J : Subgroup (G.Point K)} {P : Submodule K G.lie}
    (z : A) {x y : stationary J P} (hx : x ≠ 0) (h : z * x.val = y.val) :
    z ∈ stationary J P := by
  have hx' : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  constructor
  · intro g hg
    have he := y.property.1 g hg
    rw [← h,map_mul,x.property.1 g hg] at he
    exact mul_right_cancel₀ hx' he
  intro v hv
  have he := y.property.2 v hv
  rw [← h,Cartier.field_product,x.property.2 v hv,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left hx'

end PhaseTwo.NormalField
