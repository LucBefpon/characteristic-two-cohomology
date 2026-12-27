import SpringerCocycleMean
import SpringerPinRatios

/-!
# Vanishing on opposite halves by contraction

A normalized regular cocycle takes the same value on a pair and on
any simultaneous cocharacter limit of that pair.
-/
noncomputable section
namespace SpringerCocycle
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Lattice
open Algebra.TensorProduct Polynomial
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ} {T : G.Torus r} {F : G.Flag}
    {c : G.Point K → G.Point K → K} {x y l u m w : G.Point K}

namespace Normalized

theorem one_left (h : Normalized T c) (x : G.Point K) : c 1 x = 0 := by
  simpa only [map_one] using h.left 1 x

theorem one_right (h : Normalized T c) (x : G.Point K) : c x 1 = 0 := by
  simpa only [map_one] using h.right x 1

theorem outer_left (h : Normalized T c) (s : TorusPoints K r) (x y : G.Point K) :
    c (T.τ s * x) y = c x y := by
  simpa only [h.left,zero_add] using h.law (T.τ s) x y

theorem outer_right (h : Normalized T c) (x y : G.Point K) (s : TorusPoints K r) :
    c x (y * T.τ s) = c x y := by
  simpa only [h.right,add_zero] using (h.law x y (T.τ s)).symm

theorem middle (h : Normalized T c) (x : G.Point K) (s : TorusPoints K r) (y : G.Point K) :
    c (x * T.τ s) y = c x (T.τ s * y) := by
  simpa only [h.left,h.right,add_zero,zero_add] using h.law x (T.τ s) y

theorem conjugate (h : Normalized T c) (s : TorusPoints K r) (x y : G.Point K) :
    c (T.τ s * x * (T.τ s)⁻¹) (T.τ s * y * (T.τ s)⁻¹) = c x y := by
  rw [←map_inv,h.outer_right,h.middle,map_inv,inv_mul_cancel_left,h.outer_left]

variable {η : F.Y} [Infinite K]

theorem limit (h : Normalized F.T c) (hx : F.HasLimit η x l) (hy : F.HasLimit η y u) :
    c x y = c l u := by
  obtain ⟨z,hz⟩ := h.tensor
  let t := fun s : Kˣ => F.T.τ (cocharacter η s)
  have polynomial (z : A ⊗[K] A) : ∃ p : K[X],
      p.eval 0 = productMap l.eval u.eval z ∧ ∀ s : Kˣ, p.eval (s : K) =
        productMap (t s * x * (t s)⁻¹).eval (t s * y * (t s)⁻¹).eval z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨p,hp,ep⟩ := hx a
      obtain ⟨q,hq,eq⟩ := hy b
      refine ⟨p*q,by rw [eval_mul,hp,hq,productMap_apply_tmul],fun s => ?_⟩
      rw [eval_mul,ep,eq,productMap_apply_tmul]
    | add a b ha hb =>
      obtain ⟨p,hp,ep⟩ := ha
      obtain ⟨q,hq,eq⟩ := hb
      refine ⟨p+q,by rw [eval_add,hp,hq,map_add],fun s => ?_⟩
      rw [eval_add,ep,eq,map_add]
  obtain ⟨p,hp,ep⟩ := polynomial z
  have e : p = C (c x y) := by
    apply poly_units_ext
    intro s
    rw [ep,←hz,eval_C]
    exact h.conjugate _ _ _
  rw [e,eval_C,←hz] at hp
  exact hp

omit [Infinite K] in
theorem half_limit (hx : x ∈ F.T.half η) :
    ∃ t : TorusPoints K F.rank, F.HasLimit η x (F.T.τ t) := by
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := F.T.half_limit hx
  exact ⟨t,by simpa only [HasLimit,Torus.flow_eq] using ht⟩

theorem half (h : Normalized F.T c) (hx : x ∈ F.T.half η) (hy : y ∈ F.T.half η) :
    c x y = 0 := by
  obtain ⟨s,hs⟩ := half_limit hx
  obtain ⟨t,ht⟩ := half_limit hy
  rw [h.limit hs ht,h.left]

theorem fixed (h : Normalized F.T c) (hx : x ∈ F.T.rising η) (hy : F.LineFixed η y) :
    c x y = 0 ∧ c y x = 0 := by
  obtain ⟨s,hs⟩ := half_limit (F.T.rising_half η hx)
  rw [h.limit hs hy.limit,h.limit hy.limit hs,h.left,h.right]
  exact ⟨rfl,rfl⟩

/-- Cocycle bookkeeping for a change of factorization across a wall. -/
theorem change (h : Normalized F.T c) (hl : l ∈ F.T.half η) (hm : m ∈ F.T.half η)
    (f : u*y = m*w) : c l u + c (l*u) y - c (l*m) w = c u y - c m w := by
  have e := h.law l u y
  rw [f] at e
  have e' := h.law l m w
  rw [h.half hl hm] at e'
  linear_combination e - e'

end Normalized

#print axioms Normalized.half
#print axioms Normalized.fixed

end SpringerCocycle
