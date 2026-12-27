import PhaseTwo.GaloisCommutant

/-! # The comparison of two surjections with identical fibers -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K C F L : Type} [Field K] [Ring C] [Algebra K C]
    [Field F] [Algebra K F] [Field L] [Algebra K L]
    (f : C →ₐ[K] F) (g : C →ₐ[K] L)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y)

def compareFields : F ≃ₐ[K] L where
  toFun x := g (hf x).choose
  invFun y := f (hg y).choose
  left_inv x := by
    have he := (hg (g (hf x).choose)).choose_spec
    exact ((h _ _).mpr he).trans (hf x).choose_spec
  right_inv y := by
    have he := (hf (f (hg y).choose)).choose_spec
    exact ((h _ _).mp he).trans (hg y).choose_spec
  map_add' x y := by
    rw [← map_add]
    apply (h _ _).mp
    rw [map_add,(hf _).choose_spec,(hf _).choose_spec,(hf _).choose_spec]
  map_mul' x y := by
    rw [← map_mul]
    apply (h _ _).mp
    rw [map_mul,(hf _).choose_spec,(hf _).choose_spec,(hf _).choose_spec]
  commutes' a := by
    rw [← g.commutes]
    apply (h _ _).mp
    rw [f.commutes,(hf _).choose_spec]

theorem compareFields_apply (x : C) : compareFields f g hf hg h (f x) = g x :=
  (h _ _).mp (hf (f x)).choose_spec

end
end PhaseTwo.GaloisBlock.System
