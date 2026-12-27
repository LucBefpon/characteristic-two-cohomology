import PhaseTwo.NormalFieldBaseChange

/-! # Both normalizations are geometrically normal domains -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.Geometric
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K A B C : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
    (L : Type) [Field L] [Algebra K L]

include red

theorem geometric_normal :
    (IsDomain (L ⊗[K] Norm G.Cone) ∧ IsIntegrallyClosed (L ⊗[K] Norm G.Cone)) ∧
    (IsDomain (L ⊗[K] Norm G.Involutions) ∧ IsIntegrallyClosed (L ⊗[K] Norm G.Involutions)) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  obtain ⟨⟨_,hc⟩,⟨_,hi⟩⟩ := lifts (red.extendField L)
  let := hc.model.target
  let := hi.model.target
  let := hc.model.normal
  let := hi.model.normal
  let e := (cone_comparison red L).equiv
  let t := (inv_comparison red L).equiv
  exact ⟨⟨e.injective.isDomain e,IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩,
    ⟨t.injective.isDomain t,IsIntegrallyClosed.of_equiv t.symm.toRingEquiv⟩⟩


omit red [CharP K 2] [Algebra.FiniteType K A] in
theorem regular_over_field (sep : (G.extendField L).separating) [CommRing B] [Algebra K B]
    [IsDomain (L ⊗[K] B)] (X : G.AlgebraAction B) {b : B} (hb : b ≠ 0)
    {x y : B ⊗[K] A} (e : y * X.ρ b = x * X.ρ b) : y = x := by
  have h := Scalar.Extends.original K L B
  have ht := coaction_extends h A
  apply ht.injective
  have h₁ := congrArg (h.coactionMap A) e
  rw [map_mul,map_mul,← HeightField.action_scalar] at h₁
  exact regular_action sep (HeightField.action L X) ((map_ne_zero_iff _ h.injective).mpr hb) h₁

end PhaseTwo.NormalField
