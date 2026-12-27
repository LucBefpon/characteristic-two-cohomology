import PhaseTwo.NormalFieldLiteral

/-! # Regularity of rational functions along generic orbits -/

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

/-- The quotient of the two coactions is regular on the group over the generic point. -/
def Regular (X : G.AlgebraAction B) (a b : B) : Prop :=
  ∃ (d : B) (u : B ⊗[K] A), d ≠ 0 ∧ u * X.ρ b = (d ⊗ₜ[K] (1 : A)) * X.ρ a

theorem clear [IsDomain B]
    (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a) (z : C ⊗[K] A) :
    ∃ (d : B) (u : B ⊗[K] A), d ≠ 0 ∧
      Algebra.TensorProduct.map i (AlgHom.id K A) u = (i d ⊗ₜ[K] 1) * z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨a,b,hb,hx⟩ := hr x
    exact ⟨b,a ⊗ₜ[K] y,hb,by
      rw [map_tmul,tmul_mul_tmul,one_mul,mul_comm, hx]; rfl⟩
  | add x y hx hy =>
    obtain ⟨a,u,ha,hu⟩ := hx
    obtain ⟨b,v,hb,hv⟩ := hy
    refine ⟨a*b,(b ⊗ₜ[K] 1) * u + (a ⊗ₜ[K] 1) * v,mul_ne_zero ha hb,?_⟩
    rw [map_add,map_mul,map_mul,map_tmul,map_tmul,hu,hv,AlgHom.id_apply,
      ← mul_assoc,← mul_assoc,tmul_mul_tmul,tmul_mul_tmul,one_mul,mul_comm (i b),map_mul,mul_add]

theorem map_injective (hi : Function.Injective i) :
    Function.Injective (Algebra.TensorProduct.map i (AlgHom.id K A)) := by
  intro x y h
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  apply hi
  change i.toLinearMap _ = i.toLinearMap _
  rw [← Bar.FiniteGroup.slice_map,← Bar.FiniteGroup.slice_map]
  exact congrArg (Bar.FiniteGroup.slice u) h

theorem regular_of_fraction (h : Rep.Intermediate X Y i) {a b : B} {z : C}
    (hz : z * i b = i a) : Regular X a b := by
  let := h.target
  let := h.injective.isDomain i
  obtain ⟨d,u,hd,hu⟩ := clear h.birational (Y.ρ z)
  refine ⟨d,u,hd,map_injective h.injective ?_⟩
  rw [map_mul,map_mul,map_tmul,hu,← equivariant_iff.mp h.equivariant,
    ← equivariant_iff.mp h.equivariant,mul_assoc,← map_mul,hz]
  rfl

end PhaseTwo.NormalField
