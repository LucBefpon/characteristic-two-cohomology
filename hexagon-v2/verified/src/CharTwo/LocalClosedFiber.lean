import CharTwo.LocalGenericFiber
import CharTwo.LocalSpecialization

/-!
# Comparing dimensions by specialization

The closed fiber is the associated graded ring. We show that its
dimension is at least the dimension at any point containing the
positive part of the filtration. Only Noetherianity of the Rees ring
is needed.
-/

namespace CharTwo.Local
noncomputable section
open Symbol Polynomial

variable {R : Type} [CommRing R] (W : ℕ → Ideal R) [Filtration W]

/-- The inverse variable is set to zero. -/
def special : Family W →+* Gr W := (grMk W).comp constantCoeff

theorem special_surjective : Function.Surjective (special W) := by
  intro x
  obtain ⟨r, hr⟩ := grMk_surjective W x
  exact ⟨C r, by rw [special, RingHom.comp_apply, constantCoeff_apply, coeff_C_zero, hr]⟩

theorem shift_relation (p : PrimeSpectrum R) (n : ℕ) (a : R) (ha : a ∈ W n)
    (ha' : a ∈ W (n+1)) :
    C (mono W n a ha) ∈ (generic W p).asIdeal ⊔ Ideal.span {X} := by
  let b := C (mono W (n+1) a ha')
  have he : C (mono W n a ha) - X * b ∈ (generic W p).asIdeal := by
    change reduceLaurent W p.asIdeal _ = 0
    rw [map_sub, sub_eq_zero, map_mul, reduce_mono, reduce_X, show b = _ from rfl,
      reduce_mono, mul_left_comm, ← LaurentPolynomial.T_add]
    simp
  exact Submodule.mem_sup.mpr ⟨_, he, X * b, Ideal.mem_span_singleton.mpr ⟨b, rfl⟩,
    sub_add_cancel ..⟩

theorem sub_const (u : Family W) : u - C (constantCoeff u) ∈ Ideal.span {X} := by
  induction u using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hf hg
  | monomial n r =>
    rw [constantCoeff_apply]
    cases n with
    | zero => rw [coeff_monomial_same, monomial_zero_left, sub_self]; exact Ideal.zero_mem _
    | succ n =>
      rw [coeff_monomial_of_ne _ (Nat.zero_ne_add_one n), map_zero, sub_zero,
        ← C_mul_X_pow_eq_monomial, pow_succ', mul_left_comm]
      exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩

theorem special_ker (p : PrimeSpectrum R) :
    RingHom.ker (special W) ≤ (generic W p).asIdeal ⊔ Ideal.span {X} := by
  intro u hu
  change grMk W (constantCoeff u) = 0 at hu
  have h : C (constantCoeff u) ∈ (generic W p).asIdeal ⊔ Ideal.span {X} := by
    rw [← sum_mono W (constantCoeff u), map_sum]
    exact sum_mem fun n _ => shift_relation W p n _ _ ((grMk_eq_zero_iff W _).mp hu n)
  rw [← sub_add_cancel u (C (constantCoeff u))]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (sub_const W u)) h

variable (m : PrimeSpectrum R)

def residue : rees W →+* (R ⧸ m.asIdeal) :=
  (Ideal.Quotient.mk m.asIdeal).comp (constantCoeff.comp (rees W).subtype)

theorem residue_mono (n : ℕ) (a : R) (ha : a ∈ W n) :
    residue W m (mono W n a ha) = if n = 0 then Ideal.Quotient.mk m.asIdeal a else 0 := by
  change Ideal.Quotient.mk m.asIdeal ((monomial n a).coeff 0) = _
  by_cases h : n = 0
  · subst n
    rw [coeff_monomial_same, ite_eq_left rfl]
  · rw [coeff_monomial_of_ne _ (Ne.symm h), map_zero, ite_eq_right h]

theorem reduce_closed_C (hm : W 1 ≤ m.asIdeal) (r : rees W) :
    reduceLaurent W m.asIdeal (C r) = LaurentPolynomial.C (residue W m r) := by
  rw [← sum_mono W r, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [reduce_mono, residue_mono]
  cases n with
  | zero => rw [Nat.cast_zero, LaurentPolynomial.T_zero, mul_one, ite_eq_left rfl]
  | succ n =>
    have hz := hm (Filtration.down (W := W) (Nat.succ_pos n) (coeff_mem W r (n+1)))
    rw [ite_eq_right (Nat.succ_ne_zero _), Ideal.Quotient.eq_zero_iff_mem.mpr hz,
      map_zero, zero_mul]

theorem invert_reduce (hm : W 1 ≤ m.asIdeal) (u : Family W) :
    LaurentPolynomial.invert (reduceLaurent W m.asIdeal u) =
      toLaurent (u.map (residue W m)) := by
  have e : LaurentPolynomial.invert.toRingEquiv.toRingHom.comp (reduceLaurent W m.asIdeal) =
      toLaurent.comp (mapRingHom (residue W m)) := by
    apply Polynomial.ringHom_ext
    · intro r
      change LaurentPolynomial.invert (reduceLaurent W m.asIdeal (C r)) =
        toLaurent ((C r).map (residue W m))
      rw [reduce_closed_C W m hm, LaurentPolynomial.invert_C, map_C, toLaurent_C]
    · change LaurentPolynomial.invert (reduceLaurent W m.asIdeal X) =
        toLaurent (X.map (residue W m))
      rw [reduce_X, LaurentPolynomial.invert_T, neg_neg, map_X, toLaurent_X]
  exact DFunLike.congr_fun e u

def vertex : PrimeSpectrum (Family W) :=
  ⟨RingHom.ker ((residue W m).comp constantCoeff), RingHom.ker_isPrime _⟩

theorem X_vertex : X ∈ (vertex W m).asIdeal := by
  change residue W m (constantCoeff X) = 0
  rw [constantCoeff_apply, coeff_X_zero, map_zero]

theorem generic_vertex (hm : W 1 ≤ m.asIdeal) : generic W m ≤ vertex W m := by
  intro u hu
  change reduceLaurent W m.asIdeal u = 0 at hu
  have he : u.map (residue W m) = 0 := by
    apply LaurentPolynomial.leftInverse_trunc_toLaurent.injective
    rw [← invert_reduce W m hm, hu, map_zero, map_zero]
  change residue W m (constantCoeff u) = 0
  rw [constantCoeff_apply, ← coeff_map, he, coeff_zero]

/-- Every finite chain through the given point admits a chain of the
same length on the closed fiber. -/
theorem local_dim_le [IsNoetherianRing (rees W)] (hm : W 1 ≤ m.asIdeal) :
    ringKrullDim (Localization.AtPrime m.asIdeal) ≤ ringKrullDim (Gr W) := by
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso (Localization.AtPrime m.asIdeal) m.asIdeal
  let P := fun x => generic W (e x).val
  refine dim_le_of_specialization X (vertex W m) (X_vertex W m) P ?_
    (fun _ => X_not_generic W _) ?_ (special W) (special_surjective W) (fun _ => special_ker W _)
  · intro x y h
    exact generic_strict W (e.strictMono h)
  · intro x
    exact (generic_le W (show (e x).val ≤ m from (e x).property)).trans (generic_vertex W m hm)

end
end CharTwo.Local
