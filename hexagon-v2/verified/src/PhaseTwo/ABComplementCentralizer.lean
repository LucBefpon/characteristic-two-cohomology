import PhaseTwo.ABComplementTransport

/-! # From a pointwise complement to a torus centralizer -/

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

theorem Transport.complement [Infinite K] (h : Transport T η H u) : Complement T η H := by
  rw [complement_iff]
  refine ⟨fun x hx => ⟨_,h.limit hx⟩,fun y hy => ?_⟩
  have hx : u*y*u⁻¹ ∈ H := by
    rw [h.2]
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hy
  have hl : Limit T η (u*y*u⁻¹) y := by
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using h.limit hx
  refine ⟨_,⟨hx,hl⟩,fun v hv => ?_⟩
  have he := hv.2.unique (h.limit hv.1)
  rw [he]
  group

theorem complement_of_fixed [Infinite K] (h : ∀ g, g ∈ H ↔ Fixed T η g) : Complement T η H :=
  Transport.complement (u := 1) ⟨(T.rising η).one_mem,fun g => by
    rw [inv_one,one_mul,mul_one,h]⟩

theorem moved_test {s : ℕ} (D : G.Torus s) (u x : G.Point K) :
    x ∈ Subgroup.centralizer ((D.moved u⁻¹).τ.range : Set (G.Point K)) ↔
      u⁻¹*x*u ∈ Subgroup.centralizer (D.τ.range : Set (G.Point K)) := by
  rw [Subgroup.mem_centralizer_iff,Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨t,rfl⟩
    have e := congrArg (conjugate u).point (h _ ⟨t,rfl⟩)
    simpa only [Torus.moved_apply,conjugate_at,inv_inv,mul_assoc,inv_mul_cancel_left,
      inv_mul_cancel,mul_one] using e
  rintro h _ ⟨t,rfl⟩
  have e := congrArg (conjugate u⁻¹).point (h _ ⟨t,rfl⟩)
  simpa only [Torus.moved_apply,conjugate_at,inv_inv,mul_assoc,mul_inv_cancel_left,
    mul_inv_cancel,mul_one] using e

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Complement.centralizer (h : Complement T η H) :
    ∃ (s : ℕ) (D : G.Torus s), H = Subgroup.centralizer (D.τ.range : Set (G.Point K)) := by
  obtain ⟨u,hu,_⟩ := h.transport
  obtain ⟨s,D,hD⟩ := torus_test T η
  refine ⟨s,D.moved u⁻¹,Subgroup.ext fun x => ?_⟩
  rw [moved_test,hD,hu.2]

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}

theorem Complement.levi (h : Complement T η (ι.point (R := K)).range)
    (redL : L.Reductive) (hι : ι.ClosedImmersion) : IsLevi ι := by
  obtain ⟨_,D,hD⟩ := h.centralizer
  exact isLevi_of_centralizer redL hι D hD

end
end PhaseTwo.ABComplement
