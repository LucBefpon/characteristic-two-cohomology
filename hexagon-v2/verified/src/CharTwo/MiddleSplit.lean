import CharTwo.MiddleTrace

/-!
# Removing the shift by repeated Cartier trace

Clear a single denominator for all powers of the prescribed tensor.
For the trace-one section z, the restriction of its square already
occurs at weight 2ρ. Thus the odd power of z needed for the iterated
trace leaves enough room in the weight to clear both denominators.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


variable [CharP K 2] {z r : A} (h : q.parameters.RootSpaces)

omit [CharP K 2] in
include q in
theorem sum_opposite : -d.w₀ d.rootSum = d.rootSum := q.opposes.sum_fixed.symm

omit [CharP K 2] in
theorem double_lift (hz : z ∈ d.inducedSpace d.rootSum) :
    q.Lifts ((2:ℕ) • d.rootSum) z z := by
  have h₁ := q.single_left hz
  have h₂ := q.single_right (a := d.rootSum) (y := z) (by rw [q.sum_opposite]; exact hz)
  have ht := (h₁.mul h₂).lifts
  rw [mul_one,one_mul] at ht
  rw [two_smul]
  exact ht

include h in
theorem pad {k : ℕ} (hx : q.Lifts (k • d.rootSum) x y) {l : ℕ} (hle : k ≤ l) :
    q.Lifts (l • d.rootSum) x y := by
  have hh := hx.mul (q.shift_unit h (l-k))
    (q.expansion.proper_shift (d.Γ.nsmul_mem q.root_sum_mem _) _)
  rwa [← add_smul,Nat.add_sub_of_le hle,mul_one,mul_one] at hh

variable [Algebra.FiniteType K A] (hc : F.T.SelfCentralizing) (hr : d.NoDouble)
  (s : G.Smooth)

include h in
theorem repeated (hh : q.Haar) (hz : q.parameters.traceOp z = 1) (n : ℕ)
    (hl : q.Lifts ((2^n-1:ℕ) • d.rootSum + (2^n:ℕ) • a)
      (x^(2^n)*z^(2^n-1)) (y^(2^n)*z^(2^n-1))) : q.Lifts a x y := by
  induction n with
  | zero => simpa only [pow_zero,tsub_self,zero_smul,zero_add,one_smul,pow_one,mul_one] using hl
  | succ n ih =>
    apply ih
    apply Lifts.descend h hh hz
    have hn : 0 < 2^n := Nat.two_pow_pos _
    have he : (2^(n+1)-1:ℕ) = (2^n-1)*2 + 1 := by rw [pow_succ]; omega
    have ht : (2^(n+1)-1:ℕ) • d.rootSum + (2^(n+1):ℕ) • a = d.rootSum +
        (((2^n-1:ℕ) • d.rootSum + (2^n:ℕ) • a) + ((2^n-1:ℕ) • d.rootSum + (2^n:ℕ) • a)) := by
      rw [he,pow_succ,add_smul,one_smul,Nat.mul_comm _ 2,Nat.mul_comm (2^n) 2,
        mul_smul,mul_smul,two_smul,two_smul]
      abel
    rw [ht,he,pow_succ,pow_mul,pow_mul,pow_succ z,pow_mul z,← mul_assoc,← mul_assoc] at hl
    rwa [mul_pow,mul_pow]

section
variable [IsDomain A]
include h hc

theorem square_value (hz : z ∈ d.inducedSpace d.rootSum) (hr' : r ∈ d.inducedSpace d.rootSum)
    (he : q.parameters.upperChart r = q.parameters.upperChart z ^ 2)
    (hu : u ∈ F.U) : G.regular r u = (G.regular z u)^2 := by
  have hh : r * q.highestRho h = z*z := by
    apply h.chart_injective hc (inducedSpace_mul hr' (q.highestRho_mem h)) (inducedSpace_mul hz hz)
    rw [map_mul,map_mul,he,highestRho,q.topSection_chart,mul_one,sq]
  have ht := congrArg (fun a => G.regular a u) hh
  rwa [map_mul,Pi.mul_apply,highestRho,q.topSection_at_upper _ hu,mul_one,← sq,map_pow,
    Pi.pow_apply] at ht

include hr in
theorem odd_lifts (hz : z ∈ d.inducedSpace d.rootSum) (hr' : r ∈ d.inducedSpace d.rootSum)
    (he : q.parameters.upperChart r = q.parameters.upperChart z ^ 2)
    (hn : r ≠ 0) :
    ∃ l : ℕ, ∀ m : ℕ, q.Lifts ((l+m) • d.rootSum) (z^(m*2+1)) (z^(m*2+1)) := by
  obtain ⟨k,hk⟩ := q.fixed_shift h hc hr (q.rho_mem h).2 hr'
    (by rw [q.sum_opposite];exact hr') hn hn
  refine ⟨2+k,fun m => ?_⟩
  have hv (u : G.Point K) (hu : u ∈ F.U) :
      G.regular (z*r^m) u = G.regular (z^(m*2+1)) u := by
    rw [map_mul,Pi.mul_apply,map_pow,Pi.pow_apply,q.square_value h hc hz hr' he hu,
      map_pow,Pi.pow_apply,Nat.mul_comm m,pow_succ _ (2*m),pow_mul,mul_comm]
  have hp := (q.double_lift hz).mul (hk m)
    (q.expansion.proper_shift (d.Γ.nsmul_mem q.root_sum_mem _) _)
  rw [← add_smul,← add_smul,← add_assoc] at hp
  exact hp.congr hv hv

include hr s in
theorem lift_all (ha : d.Dominant a) (hx : x ∈ d.inducedSpace a)
    (hy : y ∈ d.inducedSpace (-d.w₀ a)) : q.Lifts a x y := by
  by_cases hx' : x = 0
  · rw [hx']; exact Lifts.zero _ _ _
  by_cases hy' : y = 0
  · rw [hy']; exact Lifts.zero_right _ _ _
  obtain ⟨k,hk⟩ := q.fixed_shift h hc hr ha hx hy hx' hy'
  obtain ⟨z,r,hz,hr',he,ht,_⟩ := q.trace_one h hr hc s
  have hn : r ≠ 0 := by
    intro h₀
    have hz₀ : z = 0 := h.chart_detect hc hz (eq_zero_of_pow_eq_zero (by
      rw [← he,h₀,map_zero] : q.parameters.upperChart z ^ 2 = 0))
    rw [hz₀,map_zero] at ht
    exact zero_ne_one ht
  obtain ⟨l,hl⟩ := q.odd_lifts h hc hr hz hr' he hn
  let n := l+k+1
  let m := 2^n - 1
  have hm : l+k ≤ m := by have := Nat.lt_two_pow_self (n := n); unfold m n at *; omega
  have he' : (2^(n+1)-1:ℕ) = m*2+1 := by
    have := Nat.two_pow_pos n
    rw [pow_succ]
    unfold m
    omega
  apply q.repeated h (q.haar h hc s) ht (n+1)
  have hp := q.pad h (hl m) (l := m*2+1-k) (by omega)
  have hh := (hk (2^(n+1))).mul hp
    (q.expansion.proper_shift_right _ (d.Γ.nsmul_mem q.root_sum_mem _))
  rw [add_right_comm,← add_smul,Nat.add_sub_of_le (by omega : k ≤ m*2+1)] at hh
  rw [he']
  exact hh

end
end
end CharTwo.AffineGroup.Flag.Data.SectionData
