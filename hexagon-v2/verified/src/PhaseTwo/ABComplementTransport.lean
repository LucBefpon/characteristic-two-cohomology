import PhaseTwo.ABComplementDecomposition

/-! # Conjugating the entire complement by a unique element of the radical -/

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


variable {H : Subgroup (G.Point K)}

def Transport (T : G.Torus r) (η : Lattice r) (H : Subgroup (G.Point K)) (u : G.Point K) : Prop :=
  u ∈ T.rising η ∧ ∀ g, g ∈ H ↔ Fixed T η (u⁻¹*g*u)

theorem Limit.move (h : Limit T η x y) (hu : u ∈ T.rising η) :
    Limit T η (u⁻¹*x*u) y := by
  have k := limit_one_iff.mpr hu
  simpa only [inv_one,one_mul,mul_one] using (k.inv.mul h).mul k

theorem Transport.limit [Infinite K] (h : Transport T η H u) (hx : x ∈ H) :
    Limit T η x (u⁻¹*x*u) := by
  have hl := ((h.2 _).mp hx).limit.move ((T.rising η).inv_mem h.1)
  simpa only [inv_inv,mul_assoc,mul_inv_cancel,inv_mul_cancel,mul_one, mul_inv_cancel_left] using hl

theorem Transport.unique [Infinite K] (h : Transport T η H u) (k : Transport T η H v) : u = v := by
  have hf : Fixed T η (v⁻¹*u) := by
    intro z
    let w := loop T η z
    have hx : u*w*u⁻¹ ∈ H := by
      rw [h.2]
      simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using
        (show Fixed T η w from fixed_loop T η z)
    have he := (h.limit hx).unique (k.limit hx)
    change w * (v⁻¹*u) = (v⁻¹*u)*w
    calc
      _ = u⁻¹*(u*w*u⁻¹)*u * (v⁻¹*u) := by group
      _ = v⁻¹*(u*w*u⁻¹)*v * (v⁻¹*u) := by rw [he]
      _ = _ := by group
  have ht := hf.limit.unique (limit_one_iff.mpr ((T.rising η).mul_mem
    ((T.rising η).inv_mem k.1) h.1))
  exact (inv_mul_eq_one.mp ht).symm

theorem Complement.transport_of [Infinite K] (h : Complement T η H)
    (hu : u ∈ T.rising η) (hc : ∀ g ∈ H, Fixed T η (u⁻¹*g*u)) : Transport T η H u := by
  refine ⟨hu,fun g => ⟨hc g,fun hg => ?_⟩⟩
  obtain ⟨x,hx,hl⟩ := h.lift hg
  have he := (hc x hx).limit.unique (hl.move hu)
  rwa [mul_left_cancel (mul_right_cancel he)] at hx

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Every geometric point complement is conjugate to the subgroup of
fixed points. The finite cyclic test avoids any lifting or splitting
assumption on the complement as an algebraic group. -/
theorem Complement.transport (h : Complement T η H) : ∃! u, Transport T η H u := by
  obtain ⟨n,z,hn,hpow,ht⟩ := cyclic_test T η
  obtain ⟨x,hx,hl⟩ := h.lift (fixed_loop T η z)
  have hp : Preserves (loop T η z) (T.rising η) := T.rising_normal η _ ⟨_,rfl⟩
  let := T.rising_solvable η
  obtain ⟨u,hu,he⟩ := conjugacy hp (limit_iff.mp hl).2 hn (h.lift_pow hx hl hpow)
    hpow (fun _ a => T.rising_unipotent a)
  have hf : Transport T η H u := by
    apply h.transport_of hu
    intro g hg
    apply (ht _).mp
    rw [← he]
    have e := congrArg (conjugate u).point (h.central hx hl hg)
    rw [map_mul,map_mul,conjugate_at,conjugate_at] at e
    exact e
  exact ⟨u,hf,fun _ hv => hv.unique hf⟩

end
end PhaseTwo.ABComplement
