import PhaseTwo.ManuscriptTransferOrders
import AstraSprint.TheoremD

/-!
# Approximation to every order and Krull intersection

The characteristic-two square relation persists after subtracting each
successive lift. Passing to the quotient by the given denominator gives
one denominator invertible at the distinguished point.
-/
namespace PhaseTwo.ManuscriptTransfer
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}


variable {m : Ideal B} {b c z : B} {k n : ℕ}

theorem left_order (hc : c ∉ m ^ (n+1)) :
    ∃ k ≤ n, c ∈ m ^ k ∧ c ∉ m ^ (k+1) := by
  induction n with
  | zero => exact ⟨0,le_rfl,mem_zero (adic m) _,hc⟩
  | succ n ih =>
    by_cases h : c ∈ m ^ (n+1)
    · exact ⟨_,le_rfl,h,hc⟩
    obtain ⟨k,hk,hc,hc'⟩ := ih h
    exact ⟨k,le_trans hk n.le_succ,hc,hc'⟩

variable [IsDomain (Gr (adic m))] [IsIntegrallyClosed (Gr (adic m))]

theorem improve (hz : z ∈ m ^ n) (he : z^2 = c^2*b) :
    ∃ r : B, z - c*r ∈ m ^ (n+1) := by
  by_cases hc : c ∈ m ^ (n+1)
  · refine ⟨0,?_⟩
    rw [mul_zero,sub_zero]
    by_contra h
    apply order_square hz h
    rw [he,pow_two]
    exact Ideal.mul_mem_right b _ (Ideal.pow_le_pow_right
      (by omega : n+n+1 ≤ n+1+(n+1)) (mul_pow_mem hc hc))
  obtain ⟨k,hk,h,h'⟩ := left_order hc
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact leading_divides h h' hz he

variable (K) [CharP K 2]
include K

theorem approximate (he : z^2 = c^2*b) (n : ℕ) :
    ∃ r : B, z - c*r ∈ m ^ n := by
  induction n with
  | zero => exact ⟨0,mem_zero (adic m) _⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    have h : (z-c*r)^2 = c^2*(b-r^2) := by
      rw [AffineGroup.sub_sq K,he,mul_pow,mul_sub]
    obtain ⟨s,hs⟩ := improve hr h
    exact ⟨r+s,by rw [mul_add,← sub_sub];exact hs⟩

theorem clear [IsNoetherianRing B] (he : z^2 = c^2*b) :
    ∃ u : B, 1-u ∈ m ∧ c ∣ u*z := by
  let I := Ideal.span ({c} : Set B)
  let q := Ideal.Quotient.mk I
  have h : q z ∈ (⨅ n : ℕ, m ^ n • ⊤ : Submodule B (B ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨r,hr⟩ := approximate K (m := m) he n
    have hz : q c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have h' : (z - c*r) • (1 : B ⧸ I) = q z := by
      change q (z - c*r) * 1 = _
      rw [mul_one,map_sub,map_mul,hz,zero_mul,sub_zero]
    rw [← h']
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  obtain ⟨r,hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff (q z)).mp h
  refine ⟨1-r.val,by rw [sub_sub_cancel];exact r.property,Ideal.mem_span_singleton.mp ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q ((1-r.val)*z) = 0
  rw [map_mul,map_sub,map_one,sub_mul,one_mul]
  exact sub_eq_zero.mpr hr.symm

end
end PhaseTwo.ManuscriptTransfer
