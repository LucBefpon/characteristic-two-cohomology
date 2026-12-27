import PhaseTwo.NormalFieldCoaction

/-! # Descent of a birational extension of an equivariant algebra map -/
namespace PhaseTwo.NormalField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K L A C W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing C] [Algebra K C] [CommRing W] [Algebra L W]
    {g : C →+* W} (hc : Scalar.Extends K L g)
variable {Z : (G.extendField L).AlgebraAction W}

theorem descend_rho (hex : ∀ c, ∃ z, hc.coactionMap A z = Z.ρ (g c)) :
    ∃ ρ : C →ₐ[K] C ⊗[K] A, ∀ c, Z.ρ (g c) = hc.coactionMap A (ρ c) := by
  choose r h using hex
  have hi := (coaction_extends hc A).injective
  let ρ : C →ₐ[K] C ⊗[K] A := {
    toFun := r
    map_zero' := hi (by rw [h,map_zero,map_zero,map_zero])
    map_one' := hi (by rw [h,map_one,map_one,map_one])
    map_add' a b := hi (by simp only [h,map_add])
    map_mul' a b := hi (by simp only [h,map_mul])
    commutes' a := hi (by rw [h,hc.scalar,AlgHom.commutes,(coaction_extends hc A).scalar]) }
  exact ⟨ρ,fun c => (h c).symm⟩

variable {B U : Type} [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {i : B →ₐ[K] C} {j : U →ₐ[L] W} {f : B →+* U}
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
variable (hb : Scalar.Extends K L f)
    (hx : ∀ x, Y.ρ (f x) = hb.coactionMap A (X.ρ x))
    (hz : Y.Equivariant Z j) (hi : Function.Injective i)
    (hij : ∀ x, g (i x) = j (f x))
    (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a)

include hx hz hij in
theorem original_rho (b : B) :
    Z.ρ (g (i b)) = hc.coactionMap A (Algebra.TensorProduct.map i (AlgHom.id K A) (X.ρ b)) := by
  rw [hij,equivariant_iff.mp hz,hx]
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b a =>
    rw [hb.coactionMap_tmul,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,
      hc.coactionMap_tmul,hij]
    rfl

include hx hz hi hij hr in
theorem exists_rho [IsDomain W] (sep : (G.extendField L).separating) :
    ∃ ρ : C →ₐ[K] C ⊗[K] A, ∀ x, Z.ρ (g x) = hc.coactionMap A (ρ x) := by
  apply descend_rho
  intro c
  obtain ⟨a,b,hb',e⟩ := hr c
  have hgb : g (i b) ≠ 0 :=
    fun h => hb' (hi (hc.injective (by rw [h,map_zero,map_zero])))
  let t := (Algebra.TensorProduct.map i (AlgHom.id K A)).comp X.ρ
  have ht (x : B) : Z.ρ (g (i x)) = hc.coactionMap A (t x) := original_rho hc hb hx hz hij x
  refine clear_value (coaction_extends hc A) _ (t a) (t b) ?_ ?_
  · rw [← ht,← ht,← map_mul,← map_mul,e]
  intro y hy
  rw [← ht] at hy
  exact regular_action sep Z hgb hy

end
end PhaseTwo.NormalField
