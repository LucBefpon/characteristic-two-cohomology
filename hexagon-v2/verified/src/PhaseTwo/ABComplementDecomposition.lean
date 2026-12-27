import PhaseTwo.ABComplementTests

/-! # Complements and bijectivity of the limiting projection -/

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


open scoped Pointwise

/-- The geometric points of a candidate Levi complement. The product
equality and trivial intersection are the only two conditions. -/
structure Complement (T : G.Torus r) (η : Lattice r) (H : Subgroup (G.Point K)) : Prop where
  product : (T.rising η : Set (G.Point K)) * (H : Set (G.Point K)) = parabolic T η
  trivial : T.rising η ⊓ H = ⊥

variable {H : Subgroup (G.Point K)}

theorem Complement.le (h : Complement T η H) : H ≤ parabolic T η := by
  intro g hg
  have ht : g ∈ (T.rising η : Set (G.Point K)) * (H : Set (G.Point K)) :=
    ⟨1,(T.rising η).one_mem,g,hg,one_mul _⟩
  rwa [h.product] at ht

theorem Complement.unique (h : Complement T η H) (hx : x ∈ H) (hu : u ∈ H)
    (hy : Limit T η x y) (hv : Limit T η u y) : x = u := by
  have hi : x*u⁻¹ ∈ T.rising η ⊓ H := ⟨hy.ratio hv,H.mul_mem hx (H.inv_mem hu)⟩
  rwa [h.trivial,Subgroup.mem_bot,mul_inv_eq_one] at hi

theorem Complement.lift (h : Complement T η H) (hy : Fixed T η y) :
    ∃ x ∈ H, Limit T η x y := by
  have ht : y ∈ (T.rising η : Set (G.Point K)) * (H : Set (G.Point K)) := by
    rw [h.product]
    exact ⟨y,hy.limit⟩
  obtain ⟨u,hu,x,hx,rfl⟩ := ht
  refine ⟨x,hx,?_⟩
  simpa only [inv_mul_cancel_left,inv_one,one_mul] using
    (limit_one_iff.mpr hu).inv.mul hy.limit

theorem Complement.central (h : Complement T η H) [Infinite K] {z : Kˣ} (hx : x ∈ H)
    (hl : Limit T η x (loop T η z)) (hu : u ∈ H) : x*u = u*x := by
  obtain ⟨v,hv⟩ := h.le hu
  apply h.unique (H.mul_mem hx hu) (H.mul_mem hu hx) (hl.mul hv)
  rw [hv.fixed z]
  exact hv.mul hl

theorem Complement.lift_pow (h : Complement T η H) (hx : x ∈ H)
    (hl : Limit T η x y) {n : ℕ} (hy : y^n = 1) : x^n = 1 := by
  apply h.unique (H.pow_mem hx n) H.one_mem (hl.pow n)
  rw [hy]
  exact Limit.one T η

/-- Factorization through the actual limiting map characterizes the
ordinary semidirect product condition. -/
theorem complement_iff [Infinite K] :
    Complement T η H ↔ H ≤ parabolic T η ∧
      ∀ y, Fixed T η y → ∃! x : G.Point K, x ∈ H ∧ Limit T η x y := by
  constructor
  · intro h
    refine ⟨h.le,fun y hy => ?_⟩
    obtain ⟨x,hx,hl⟩ := h.lift hy
    exact ⟨x,⟨hx,hl⟩,fun u hu => h.unique hu.1 hx hu.2 hl⟩
  rintro ⟨hle,h⟩
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨u,hu,x,hx,rfl⟩
      exact (parabolic T η).mul_mem (rising_le hu) (hle hx)
    rintro x ⟨y,hy⟩
    obtain ⟨u,⟨hu,hl⟩,_⟩ := h _ hy.fixed
    exact ⟨_,hy.ratio hl,u,hu,inv_mul_cancel_right x u⟩
  apply bot_unique
  rintro x ⟨hx,hu⟩
  exact (h 1 (Limit.one T η).fixed).unique ⟨hu,limit_one_iff.mpr hx⟩ ⟨H.one_mem,Limit.one T η⟩

end
end PhaseTwo.ABComplement
