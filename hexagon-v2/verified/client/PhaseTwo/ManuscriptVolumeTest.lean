import PhaseTwo.ManuscriptVolumeTransform

/-!
# An invertible frame at one point covers the group by translation
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier PhaseTwo.DefectGood
open scoped Matrix

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {H : Subgroup (G.Point K)} {C : Submodule K G.lie}
    [Fintype ι] {v : ι → G.lie}

variable [Algebra.FiniteType K A]

omit [Algebra.FiniteType K A] in
theorem at_one (sep : G.separating) (x : ι → stationary H C) :
    G.ε (jac v x) = (Matrix.of fun i j => (v j).val.lin (x i).val).det := by
  change G.ε.toRingHom (jac v x) = _
  rw [jac,RingHom.map_det]
  congr 1
  ext i j
  exact Cartier.field_counit sep _ _

theorem left [CharP K 2] [IsAlgClosed K] (sep : G.separating) (s : G.Smooth) (g : G.Point K) (x : ι → stationary H C) :
    jac v (fun i => (stationaryAction s H C).act g (x i)) = G.regularL g (jac v x) := by
  change _ = (Arc.leftPull g).toRingHom (jac v x)
  rw [jac,jac,RingHom.map_det]
  congr 1
  ext i j
  change field G (v j) ((stationaryAction s H C).act g (x i)).val = _
  rw [stationary_act]
  exact Cartier.commute sep g (v j) _

omit [Algebra K E] in
theorem covers [CharP K 2] [IsAlgClosed K] [IsDomain A]
    [Algebra (stationary H C) E] [IsFractionRing (stationary H C) E]
    (s : G.Smooth) {J : (ι → stationary H C) → stationary H C}
    (h : ∀ x, (J x).val = jac v x) (x : ι → stationary H C)
    (hx : G.ε (jac v x) ≠ 0) : Covered E J := by
  apply covered (stationary H C).val
  · intro b a hb h'
    obtain ⟨z,hz⟩ := h'
    change a.val = b.val*z at hz
    have hn : b.val ≠ 0 := fun h0 => hb (Subtype.ext h0)
    refine ⟨⟨z,?_,?_⟩,Subtype.ext hz⟩
    · intro g hg
      have he := a.property.1 g hg
      rw [hz,map_mul,b.property.1 g hg] at he
      exact mul_left_cancel₀ hn he
    intro t ht
    have he := a.property.2 t ht
    rw [hz,field_product,b.property.2 t ht,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  intro l
  let g : G.Point K := ⟨l⟩
  refine ⟨fun i => (stationaryAction s H C).act g (x i),?_⟩
  change g.eval (J _).val ≠ 0
  rw [h,left (G.separating_of_smooth s),←G.regular_apply,G.regular_left,inv_mul_cancel,G.regular_one]
  exact hx

end
end PhaseTwo.ManuscriptVolume
