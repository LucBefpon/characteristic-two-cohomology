import PhaseTwo.ManuscriptEarlyLocalAdic

/-! # Comparing the two orders at a zero of a square-zero vector field -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

variable (D : Differential K A) (x : A →ₐ[K] K) (hx : ∀ a, x (D.d a) = 0)

include hx in
theorem d_pow (n : ℕ) {a : A} (ha : a ∈ (RingHom.ker x)^n) :
    D.d a ∈ (RingHom.ker x)^n := by
  induction n generalizing a with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    rw [pow_succ] at ha ⊢
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro u hu v hv
      rw [D.product]
      exact Submodule.add_mem _ (Ideal.mul_mem_mul hu (show D.d v ∈ RingHom.ker x from hx v))
        (by rw [mul_comm v (D.d u)]; exact Ideal.mul_mem_mul (ih hu) hv)
    · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv

theorem L_one : L D (RingHom.ker x) 1 = RingHom.ker (D.descend x hx) := by
  ext z
  rw [mem_L,pow_one]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  · obtain ⟨a,rfl⟩ := D.cls_surjective z
    exact fun ha => ⟨a,ha,rfl⟩

private theorem power_le (W : ℕ → Ideal A) [Symbol.Filtration W] (n : ℕ) :
    (W 1)^n ≤ W n := by
  induction n with
  | zero => rw [Symbol.Filtration.zero (W := W)]; exact le_top
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih le_rfl).trans (Symbol.Filtration.mul _ _)

theorem lift_cycle (n : ℕ) {z : D.H} (h : z ∈ (RingHom.ker (D.descend x hx))^n) :
    ∃ a : D.cycles, a.val ∈ (RingHom.ker x)^n ∧ D.cls a = z := by
  rw [← L_one] at h
  apply (mem_L D _).mp
  exact power_le (L D (RingHom.ker x)) n h

variable [CharP K 2] [Algebra.FiniteType K A]

theorem cycle_order (n : ℕ) :
    ∃ r : ℕ, ∀ z : D.cycles, z.val ∈ (RingHom.ker x)^r →
      D.cls z ∈ (RingHom.ker (D.descend x hx))^n := by
  let := class_rees_noetherian D (RingHom.ker x)
  obtain ⟨c,hc⟩ := order_to_power (L D (RingHom.ker x))
  refine ⟨n*c,fun z hz => ?_⟩
  rw [← L_one]
  exact hc n (class_mem_L D _ _ _ hz)

end
end PhaseTwo.Manuscript.Local
