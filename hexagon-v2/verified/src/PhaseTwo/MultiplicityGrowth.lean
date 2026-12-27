import PhaseTwo.MultiplicitySection

/-!
# Dimension estimates from simple cuts

An ideal which is maximal among those with sufficiently fast Hilbert
growth is prime. A cut at the point decreases the growth degree by
at most one, even when the cutting element is a zero divisor.
-/
namespace PhaseTwo.Multiplicity
open CharTwo Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {m I J : Ideal R} {d n : ℕ} {a b : R}

theorem section_disjoint [hm : m.IsMaximal] (h : ¬ I ≤ m) (K : Type) [Field K]
    [Algebra K R] : Reaches (sectionLengths K m I) d 0 := by
  have hc : I ⊔ m = ⊤ := hm.out.2 _
    (lt_of_le_not_ge le_sup_right (fun e => h (le_sup_left.trans e)))
  apply Reaches.increase (d := 0) _ (Nat.zero_le d)
  refine ⟨0,fun q _ => ?_⟩
  have ht : I ⊔ m^q = ⊤ := Ideal.sup_pow_eq_top hc
  change colength K (I ⊔ m^q) = 0
  rw [ht,colength,finrank_zero_of_subsingleton,Nat.cast_zero]

theorem section_at_point (K : Type) [Field K] [Algebra K R] (m : Ideal R) :
    Reaches (sectionLengths K m m) (d+1) 0 := by
  apply Reaches.increase (d := 1) _ (Nat.succ_le_succ (Nat.zero_le d))
  refine ⟨1,fun q hq => ?_⟩
  change colength K (m ⊔ m^(q+1)) - colength K (m ⊔ m^q) = 0
  rw [sup_eq_left.mpr (Ideal.pow_le_self (Nat.succ_ne_zero _)),
    sup_eq_left.mpr (Ideal.pow_le_self (by omega)),sub_self]

variable [Algebra.FiniteType K R]

theorem Rational.section_product (h : Rational K m) (hab : a*b ∈ I)
    (ha : Reaches (sectionLengths K m (I ⊔ Ideal.span {a})) d 0)
    (hb : Reaches (sectionLengths K m (I ⊔ Ideal.span {b})) d 0) :
    Reaches (sectionLengths K m I) d 0 := by
  have he := ha.add hb
  rw [zero_add] at he
  refine (h.section_numerical I).bounded he (sectionLengths_nonneg _ _ _) ?_
  intro q
  let := h.section_finite (I ⊔ Ideal.span {b}) q
  rw [h.section_cut I a q]
  apply add_le_add_right
  apply colength_anti K
  refine sup_le (sup_le (fun x hx => colon_mem_iff.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (colon_mem_iff.mpr ?_))) (fun x hx => colon_mem_iff.mpr ?_)
  · exact Submodule.mem_sup_left (I.mul_mem_left a hx)
  · exact Submodule.mem_sup_left hab
  · exact Submodule.mem_sup_right ((m^q).mul_mem_left a hx)

theorem Rational.section_step (h : Rational K m) (I : Ideal R) (ha : a ∈ m)
    (he : Reaches (sectionLengths K m (I ⊔ Ideal.span {a})) d 0) :
    Reaches (sectionLengths K m I) (d+1) 0 := by
  let f := sectionLengths K m I
  have hn : Numerical (fun q => f (q+1) - f q) := by
    obtain ⟨k,hk⟩ := h.section_numerical I
    exact ⟨k,by simpa using ((Reaches.shift_iff 1).mpr hk).sub hk⟩
  have ht : Reaches (fun q => f (q+1) - f q) d 0 := by
    apply hn.bounded ((Reaches.shift_iff 1).mpr he)
    · intro q
      let := h.section_finite I (q+1)
      exact sub_nonneg.mpr (colength_anti K
        (show I ⊔ m^(q+1) ≤ I ⊔ m^q from sup_le_sup le_rfl (Ideal.pow_le_pow_right q.le_succ)))
    intro q
    let := h.section_finite I q
    unfold f
    rw [h.section_cut I a (q+1)]
    apply sub_le_iff_le_add.mpr
    apply add_le_add_right
    apply colength_anti K
    exact sup_le (fun x hx => colon_mem_iff.mpr (Submodule.mem_sup_left (I.mul_mem_left a hx)))
      (fun x hx => colon_mem_iff.mpr (Submodule.mem_sup_right (by
        rw [pow_succ']
        exact Ideal.mul_mem_mul ha hx)))
  obtain ⟨N,hN⟩ := ht
  exact ⟨N,fun q hq => (diff_derivative d f q).symm.trans (hN q hq)⟩

end
end PhaseTwo.Multiplicity
