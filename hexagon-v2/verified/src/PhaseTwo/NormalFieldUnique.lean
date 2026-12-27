import PhaseTwo.NormalFieldDescent

/-! # The unique rational action extending the original coaction -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {X' : (G.extendField L).AlgebraAction U} {Y' : (G.extendField L).AlgebraAction W}

theorem coaction_lift [IsDomain W] (sep : (G.extendField L).separating)
    (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x)) (hz : X'.Equivariant Y' j)
    (hi : Function.Injective i) (hij : ∀ x, g (i x) = j (f x))
    (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a) (hY : X.Equivariant Y i)
    (z : C) : Y'.ρ (g z) = hc.coactionMap A (Y.ρ z) := by
  obtain ⟨a,b,hn,he⟩ := hr z
  have hgb := (map_ne_zero_iff _ hc.injective).mpr ((map_ne_zero_iff _ hi).mpr hn)
  have e (x : B) : Y'.ρ (g (i x)) = hc.coactionMap A (Y.ρ (i x)) := by
    rw [equivariant_iff.mp hY]
    exact original_rho hc hb hx hz hij x
  apply regular_action sep Y' hgb
  rw [← map_mul,← map_mul,he,e,e,← map_mul,← map_mul,he]

include hc in
theorem unique_action [IsDomain W] (sep : (G.extendField L).separating)
    (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x)) (hz : X'.Equivariant Y' j)
    (hi : Function.Injective i) (hij : ∀ x, g (i x) = j (f x))
    (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a)
    {Z : G.AlgebraAction C} (hY : X.Equivariant Y i) (hZ : X.Equivariant Z i) : Y = Z := by
  have h := unique_rho hc (coaction_lift hb hc sep hx hz hi hij hr hY)
    (coaction_lift hb hc sep hx hz hi hij hr hZ)
  cases Y
  cases Z
  cases h
  rfl

structure Lift (X : G.AlgebraAction B) (Z : G.AlgebraAction (Norm B)) : Prop where
  model : Normalizes X Z (toNorm K B)
  unique : ∀ Y : G.AlgebraAction (Norm B), X.Equivariant Y (toNorm K B) → Y = Z

theorem lift_exists [IsDomain B] [IsDomain U] [Algebra.IsIntegral K L]
    (sep : (G.extendField L).separating)
    (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x)) (h : Criterion X')
    {Z : (G.extendField L).AlgebraAction (Norm U)} (hz : Normalizes X' Z (toNorm L U)) :
    ∃ Y, Lift X Y := by
  have ht := comparison hb hx h
  obtain ⟨Y,hY,_⟩ := descend_model hb ht sep hx hz toNorm_injective
    (fun b => (normMap_apply hb b).symm) norm_fractions
  exact ⟨Y,hY,fun _ hy => unique_action hb ht sep hx hz.equivariant toNorm_injective
    (normMap_apply hb) norm_fractions hy hY.equivariant⟩

end PhaseTwo.NormalField
