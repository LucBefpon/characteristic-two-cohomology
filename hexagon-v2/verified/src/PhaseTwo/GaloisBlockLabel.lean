import PhaseTwo.GaloisBlockSystem
import PhaseTwo.GaloisActionRational

/-! # Multiplicative and homogeneous systems of projections -/

noncomputable section
namespace PhaseTwo.GaloisBlock.System
open CharTwo CharTwo.AffineGroup PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

structure Grade {δ : Type} (D : δ → Submodule K R) (deg : I → δ) : Prop where
  layer : ∀ i x, s.pr i x ∈ (D (deg i)).baseChange E
  away : ∀ i k x, x ∈ (D k).baseChange E → deg i ≠ k → s.pr i x = 0

theorem label_unique {x : E ⊗[K] R} (hx : x ≠ 0) {i j : I}
    (hi : s.pr i x = x) (hj : s.pr j x = x) : i = j := by
  by_contra h
  have e : s.pr i (s.pr j x) = 0 := LinearMap.congr_fun (s.disjoint h) x
  rw [hj,hi] at e
  exact hx e

theorem label_exists (i : I) : ∃ x, s.pr i x ≠ 0 := by
  by_contra! h
  exact s.nonzero i (LinearMap.ext h)

theorem permute_ne_zero (σ : E ≃ₐ[K] E) {x : E ⊗[K] R} (h : x ≠ 0) :
    permute σ x ≠ 0 := by
  intro hx
  exact h (by rw [← symm_permute σ x,hx,map_zero])

variable [Add I]

structure Multiplicative : Prop where
  product : ∀ i j x y, s.pr (i+j) (s.pr i x * s.pr j y) = s.pr i x * s.pr j y
  nonzero : ∀ i j, ∃ x y, s.pr i x * s.pr j y ≠ 0

variable {s}

theorem Multiplicative.off_product (h : s.Multiplicative) {i j k : I}
    (hk : k ≠ i+j) (x y : E ⊗[K] R) :
    s.pr k (s.pr i x * s.pr j y) = 0 := by
  rw [← h.product i j x y]
  exact LinearMap.congr_fun (s.disjoint hk) _

end PhaseTwo.GaloisBlock.System
