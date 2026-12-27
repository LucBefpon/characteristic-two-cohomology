import PhaseTwo.MultiplicityOrbit

/-!
# Leading terms and divisibility in a normal tangent ring

A fraction with regular square has no negative order. Its leading term
is regular because divisibility of squares implies divisibility in
the associated graded domain.
-/
namespace PhaseTwo.ManuscriptTransfer
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}


variable {m : Ideal B} {b c z : B} {k n : ℕ}

theorem project_product (hc : c ∈ m ^ k) (n : ℕ) (x : Gr (adic m)) :
    proj (adic m) (k+n) (term (adic m) k c hc * x) =
      term (adic m) k c hc * proj (adic m) n x := by
  induction x using gr_induction (adic m) with
  | zero => rw [mul_zero,map_zero,map_zero,mul_zero]
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | hom q a ha =>
    rw [term_mul,proj_term,proj_term]
    by_cases h : n = q
    · rw [ite_eq_left (congrArg (k+·) h),ite_eq_left h,term_mul]
    rw [ite_eq_right (fun he => h (Nat.add_left_cancel he)),ite_eq_right h,mul_zero]

theorem degree_congr {p q : ℕ} {a b : B} {ha : a ∈ m ^ p} {hb : b ∈ m ^ q}
    (h : p = q) (e : a = b) :
    term (adic m) p a ha = term (adic m) q b hb := by
  subst q b
  rfl

variable [IsDomain (Gr (adic m))]

theorem order_product (hc : c ∈ m ^ k) (hn : c ∉ m ^ (k+1))
    (h : c*b ∈ m ^ (k+n)) : b ∈ m ^ n := by
  induction n with
  | zero => exact mem_zero (adic m) _
  | succ n ih =>
    have hb := ih (Ideal.pow_le_pow_right (by omega : k+n ≤ k+n.succ) h)
    have hz : term (adic m) k c hc * term (adic m) n b hb = 0 := by
      rw [term_mul,term_eq_zero_iff]
      exact h
    exact (term_eq_zero_iff (adic m) hb).mp
      ((mul_eq_zero.mp hz).resolve_left (fun e => hn ((term_eq_zero_iff (adic m) hc).mp e)))

theorem order_square (hc : c ∈ m ^ k) (hn : c ∉ m ^ (k+1)) :
    c^2 ∉ m ^ (k+k+1) := by
  intro h
  have he : term (adic m) k c hc ^ 2 = 0 := by
    rw [pow_two,term_mul,term_eq_zero_iff]
    rwa [pow_two] at h
  exact hn ((term_eq_zero_iff (adic m) hc).mp (sq_eq_zero_iff.mp he))

theorem leading_divides [IsIntegrallyClosed (Gr (adic m))]
    (hc : c ∈ m ^ k) (hn : c ∉ m ^ (k+1)) (hz : z ∈ m ^ (k+n))
    (he : z^2 = c^2*b) : ∃ r : B, z - c*r ∈ m ^ (k+n+1) := by
  have hc₂ : c^2 ∈ m ^ (k+k) := by rw [pow_two]; exact mul_pow_mem hc hc
  have hb : b ∈ m ^ (n+n) := by
    apply order_product hc₂ (order_square hc hn)
    rw [←he,pow_two,show k+k+(n+n) = (k+n)+(k+n) by omega]
    exact mul_pow_mem hz hz
  have hd : term (adic m) k c hc ^ 2 ∣ term (adic m) (k+n) z hz ^ 2 := by
    refine ⟨term (adic m) (n+n) b hb,?_⟩
    rw [pow_two,pow_two,term_mul,term_mul,term_mul]
    exact degree_congr (by omega) (by simpa only [pow_two] using he)
  obtain ⟨x,hx⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  obtain ⟨r,hr,hr'⟩ := (mem_homogeneous (adic m) (q := n)).mp
    (show proj (adic m) n x ∈ homogeneous (adic m) n from ⟨x,rfl⟩)
  have h := congrArg (proj (adic m) (k+n)) hx
  rw [proj_term,ite_eq_left rfl,project_product,←hr',term_mul,term_eq_iff] at h
  exact ⟨r,h⟩

end
end PhaseTwo.ManuscriptTransfer
