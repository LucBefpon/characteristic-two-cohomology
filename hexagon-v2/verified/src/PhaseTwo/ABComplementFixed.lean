import PhaseTwo.ABComplementLimit

/-! # The geometric projection of a parabolic -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}


def loop (T : G.Torus r) (η : Lattice r) : Kˣ →* G.Point K where
  toFun z := T.τ (cocharacter η z)
  map_one' := (congrArg T.τ (show cocharacter η (1 : Kˣ) = 1 from
    funext fun _ => one_zpow _)).trans (map_one _)
  map_mul' z w := (congrArg T.τ (show cocharacter η (z*w) = _ from
    show cocharacter η (z*w) = cocharacter η z * cocharacter η w from
    funext fun _ => mul_zpow _ _ _)).trans (map_mul _ _ _)

def Fixed (T : G.Torus r) (η : Lattice r) (y : G.Point K) : Prop :=
  ∀ z : Kˣ, loop T η z * y = y * loop T η z

theorem fixed_loop (T : G.Torus r) (η : Lattice r) (z : Kˣ) : Fixed T η (loop T η z) :=
  fun w => by rw [← map_mul, ← map_mul, mul_comm]

theorem flow_loop (T : G.Torus r) (η : Lattice r) (z : Kˣ) (x : G.Point K) :
    T.flow η z x = loop T η z * x * (loop T η z)⁻¹ := T.flow_eq η z x

theorem fixed_iff : Fixed T η y ↔ ∀ z : Kˣ, T.flow η z y = y := by
  simp only [Fixed,flow_loop,mul_inv_eq_iff_eq_mul]

theorem Fixed.limit (h : Fixed T η y) : Limit T η y y :=
  fun a => ⟨C (y.eval a),eval_C,fun z => by rw [fixed_iff.mp h z,eval_C]⟩

theorem flow_add (T : G.Torus r) (η : Lattice r) (z w : Kˣ) (x : G.Point K) :
    T.flow η z (T.flow η w x) = T.flow η (z*w) x := by
  rw [flow_loop,flow_loop,flow_loop,map_mul,mul_inv_rev]
  simp only [mul_assoc]

theorem Limit.translate (h : Limit T η x y) (w : Kˣ) : Limit T η x (T.flow η w y) := by
  intro a
  obtain ⟨p,hp,ep⟩ := h ((conjugate (T.τ (cocharacter η w))⁻¹).pull a)
  refine ⟨p.comp (C (↑w⁻¹ : K) * X),?_,fun z => ?_⟩
  · rw [eval_comp,eval_mul,eval_X,mul_zero,hp]
    rfl
  · rw [eval_comp,eval_mul,eval_X,eval_C,← Units.val_mul,ep]
    change (T.flow η w (T.flow η (w⁻¹*z) x)).eval a = _
    rw [flow_add,mul_inv_cancel_left]

theorem Limit.fixed [Infinite K] (h : Limit T η x y) : Fixed T η y :=
  fixed_iff.mpr fun z => (h.translate z).unique h

theorem Limit.ratio (h : Limit T η x y) (k : Limit T η u y) : x*u⁻¹ ∈ T.rising η := by
  apply limit_one_iff.mp
  simpa only [mul_inv_cancel] using h.mul k.inv

theorem limit_iff [Infinite K] : Limit T η x y ↔ Fixed T η y ∧ x*y⁻¹ ∈ T.rising η := by
  refine ⟨fun h => ⟨h.fixed,h.ratio h.fixed.limit⟩,?_⟩
  rintro ⟨hy, hxy⟩
  simpa only [inv_mul_cancel_right,one_mul] using (limit_one_iff.mpr hxy).mul hy.limit

end
end PhaseTwo.ABComplement
