import PhaseTwo.ManuscriptLateSpinNormal

/-! # Corollary 12.4, a divisibility test with independent parameters

Two polynomials in independent variables, each having a coefficient 1,
form a regular sequence. This avoids a codimension assumption on the
locus where the quadratic form vanishes on the active columns.
-/
namespace PhaseTwo.ManuscriptLate.Spin
noncomputable section
open CharTwo
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {R S : Type} [CommRing R] [CommRing S]
open Polynomial

theorem primitive {a : R} {x y : R[X]} (hy : y.coeff 1 = 1)
    (h : C a ∣ x*y) : C a ∣ x := by
  let I := Ideal.span {a}
  let f := Ideal.Quotient.mk I
  have hd (z : R[X]) : C a ∣ z ↔ z.map f = 0 := by
    have hm : z.map f = 0 ↔ ∀ n, (z.map f).coeff n = (0 : (R ⧸ I)[X]).coeff n :=
      ⟨fun h n => by rw [h],fun h => by ext i; exact h i⟩
    rw [C_dvd_iff_dvd_coeff,hm]
    simp only [coeff_map,coeff_zero]
    exact forall_congr' fun i => Ideal.mem_span_singleton.symm.trans
      Ideal.Quotient.eq_zero_iff_mem.symm
  have hu : (y.map f).coeff 1 = 1 := by rw [coeff_map,hy,map_one]
  have hy' := Polynomial.mem_nonZeroDivisors_of_coeff_mem 1 (p := y.map f)
    (by rw [hu]; exact one_mem _)
  rw [hd,Polynomial.map_mul] at h
  exact (hd _).mpr (hy'.2 _ h)

variable [IsDomain R]

theorem independent {p : R} {x y q : R[X]} (hp : p ≠ 0) (hq : q.coeff 1 = 1)
    (h : y ∣ x * C p) (h' : y ∣ x*q) : y ∣ x := by
  have hc := (map_ne_zero_iff C C_injective).mpr hp
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := h'
  by_cases hy : y = 0
  · rw [hy,zero_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_right hc ▸ dvd_zero _
  have hh : C p ∣ s*q := by
    refine ⟨t,mul_left_cancel₀ hy ?_⟩
    rw [← mul_assoc,← hs,mul_right_comm,ht,mul_assoc,mul_comm t]
  obtain ⟨a,ha⟩ := primitive hq hh
  exact ⟨a,mul_right_cancel₀ hc (by rw [hs,ha,mul_assoc,mul_comm a])⟩

theorem two_parameters {a b : R} {p : R[X]} {q x y : R[X][X]}
    (hp : p.coeff 1 = 1) (hq : q.coeff 1 = 1)
    (hx : (x.eval 0).eval 0 = a) (hy : (y.eval 0).eval 0 = b)
    (h : y ∣ x * C p) (h' : y ∣ x*q) : b ∣ a := by
  obtain ⟨z,hz⟩ := independent (show p ≠ 0 from fun he =>
    one_ne_zero (hp.symm.trans (by rw [he,coeff_zero]))) hq h h'
  exact ⟨(z.eval 0).eval 0, by rw [← hx,hz,eval_mul,eval_mul,hy]⟩

end
end PhaseTwo.ManuscriptLate.Spin
