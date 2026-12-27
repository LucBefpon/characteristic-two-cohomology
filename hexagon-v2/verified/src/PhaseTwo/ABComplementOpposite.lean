import PhaseTwo.ABComplementTransport
import PhaseTwo.ParityLeviCell

/-! # Comparing opposite cocharacter limits -/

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


theorem Fixed.neg (h : Fixed T η x) : Fixed T (-η) x := by
  apply fixed_iff.mpr
  intro z
  have he := T.flow_reverse η z⁻¹
  rw [inv_inv] at he
  rw [he,fixed_iff.mp h]

theorem Limit.constant [Infinite K] (h : Limit T η x y) (k : Limit T (-η) x v) : x = y := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨p,hp,ep⟩ := h a
  obtain ⟨q,_,eq⟩ := k a
  have hn : p.natDegree = 0 := by
    by_cases hz : p = 0
    · rw [hz,natDegree_zero]
    have hd := poly_reciprocal_degree (m := 0) (q := q) hz (fun z => by
      rw [ep,eq,T.flow_reverse,zpow_zero,Units.val_one,one_mul])
    omega
  have he := ep 1
  rw [T.flow_one] at he
  rw [← he,← hp,eq_C_of_natDegree_eq_zero hn,eval_C,eval_C]

theorem Limit.opposite [Infinite K] (h : Limit T η x y) (k : Limit T (-η) x v) : y = v :=
  (h.constant k).symm.trans (k.constant (by rw [neg_neg];exact h))

theorem Fixed.compare [Infinite K] {g l m u₁ u₂ v₁ v₂ : G.Point K}
    (hg : Fixed T η g) (hl : Fixed T η l) (hm : Fixed T η m)
    (h₁ : u₁ ∈ T.rising η) (h₂ : u₂ ∈ T.rising η)
    (k₁ : v₁ ∈ T.rising (-η)) (k₂ : v₂ ∈ T.rising (-η))
    (he : u₁*l*v₁ = g*(u₂*m*v₂)) : g = l*m⁻¹ := by
  have h := ((limit_one_iff.mpr h₁).inv.mul hg.limit).mul (limit_one_iff.mpr h₂)
  have k := ((hl.neg.limit.mul (limit_one_iff.mpr k₁)).mul
    (limit_one_iff.mpr k₂).inv).mul hm.neg.limit.inv
  have hz := congrArg (fun x => u₁⁻¹*x*v₂⁻¹*m⁻¹) he
  simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel,mul_one] at hz h k
  rw [← hz] at h
  simpa only [inv_one,mul_one,one_mul] using h.opposite k

end
end PhaseTwo.ABComplement
