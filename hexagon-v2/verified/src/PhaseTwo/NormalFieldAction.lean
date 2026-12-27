import PhaseTwo.NormalFieldActionLaw

/-! # Descent and uniqueness for a rational action extending a birational inclusion -/
namespace PhaseTwo.NormalField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K L A C W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing C] [Algebra K C] [CommRing W] [Algebra L W]
    {g : C →+* W}
variable {Z : (G.extendField L).AlgebraAction W}
variable {B U : Type} [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {i : B →ₐ[K] C} {j : U →ₐ[L] W} {f : B →+* U}
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}

/-- No separability of L/K or perfectness of either field is required. -/
theorem descend_action [IsDomain W] (sep : (G.extendField L).separating)
    (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    (hx : ∀ x, Y.ρ (f x) = hb.coactionMap A (X.ρ x))
    (hz : Y.Equivariant Z j) (hi : Function.Injective i)
    (hij : ∀ x, g (i x) = j (f x))
    (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a) :
    ∃ V : G.AlgebraAction C, X.Equivariant V i ∧ ∀ x, Z.ρ (g x) = hc.coactionMap A (V.ρ x) := by
  obtain ⟨ρ,hρ⟩ := exists_rho hc hb hx hz hi hij hr sep
  refine ⟨action_of_rho hc hρ, equivariant_iff.mpr ?_, hρ⟩
  intro x
  exact (coaction_extends hc A).injective
    ((hρ _).symm.trans (original_rho hc hb hx hz hij x))

theorem unique_rho (hc : Scalar.Extends K L g)
    {V V' : G.AlgebraAction C}
    (h : ∀ x, Z.ρ (g x) = hc.coactionMap A (V.ρ x))
    (h' : ∀ x, Z.ρ (g x) = hc.coactionMap A (V'.ρ x)) : V.ρ = V'.ρ :=
  AlgHom.ext fun x => (coaction_extends hc A).injective ((h x).symm.trans (h' x))

end
end PhaseTwo.NormalField
