import CharTwo.LocalFiberDimension
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The dimension formula for a finite polynomial extension

We use finite chains throughout. This includes the existence of a
natural number representing the dimension of any nonzero affine algebra
over a field, without a hypothesis on the field.
-/

namespace CharTwo.Local
noncomputable section
open Polynomial
variable {R K I : Type} [CommRing R] [Field K]

theorem dim_le_of_lt {n : ℕ} (h : ringKrullDim R < ↑(n+1)) : ringKrullDim R ≤ ↑n := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro p
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Order.krullDim_lt_coe_iff.mp h p))

theorem nat_dim_of_lt [Nontrivial R] {n : ℕ} (h : ringKrullDim R < ↑n) :
    ∃ d : ℕ, ringKrullDim R = ↑d := by
  induction n with
  | zero =>
    rw [Nat.cast_zero] at h
    exact (h.not_ge ringKrullDim_nonneg_of_nontrivial).elim
  | succ n ih =>
    rcases lt_or_ge (ringKrullDim R) (↑n) with h'|h'
    · exact ih h'
    · exact ⟨n, (dim_le_of_lt h).antisymm h'⟩

/-- Extending a prime to a polynomial algebra. -/
def polyPrime (p : PrimeSpectrum R) : PrimeSpectrum R[X] :=
  ⟨RingHom.ker (mapRingHom (Ideal.Quotient.mk p.asIdeal)), RingHom.ker_isPrime _⟩

theorem polyPrime_mem (p : PrimeSpectrum R) (f : R[X]) :
    f ∈ (polyPrime p).asIdeal ↔ ∀ i, f.coeff i ∈ p.asIdeal := by
  change f.map (Ideal.Quotient.mk p.asIdeal) = 0 ↔ _
  constructor
  · intro h i
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, h, coeff_zero]
  · intro h
    apply AddMonoidAlgebra.ext
    apply DFunLike.ext
    intro i
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact h i

theorem polyPrime_strict : StrictMono (polyPrime (R := R)) := by
  intro p q hpq
  refine lt_of_le_not_ge (fun f h => (polyPrime_mem q f).mpr
    (fun i => hpq.le ((polyPrime_mem p f).mp h i))) ?_
  intro h
  apply hpq.not_ge
  intro a ha
  have hc : C a ∈ (polyPrime q).asIdeal := by
    change (C a).map (Ideal.Quotient.mk q.asIdeal) = 0
    rw [map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  simpa only [coeff_C_zero] using (polyPrime_mem p (C a)).mp (h hc) 0

theorem poly_dim_ge {d : ℕ} (hd : ↑d ≤ ringKrullDim R) : ↑(d+1) ≤ ringKrullDim R[X] := by
  obtain ⟨p,hp⟩ := Order.le_krullDim_iff.mp hd
  let q : LTSeries (PrimeSpectrum R[X]) :=
    ⟨p.length, polyPrime ∘ p.toFun, fun i => polyPrime_strict (p.step i)⟩
  let M := PrimeSpectrum.comap constantCoeff p.last
  have hlt : q.last < M := by
    change polyPrime p.last < M
    refine lt_of_le_not_ge (fun f h => (polyPrime_mem p.last f).mp h 0) ?_
    intro h
    have hX : X ∈ M.asIdeal := by
      change (X : R[X]).coeff 0 ∈ p.last.asIdeal
      rw [coeff_X_zero]
      exact Ideal.zero_mem _
    have hz : (X : R[X]).map (Ideal.Quotient.mk p.last.asIdeal) = 0 := h hX
    rw [map_X] at hz
    exact X_ne_zero hz
  apply Order.le_krullDim_iff.mpr
  refine ⟨q.snoc M hlt, ?_⟩
  change p.length + 0 + 1 = d + 1
  rw [hp, add_zero]

theorem poly_dim [IsJacobsonRing R] [IsNoetherianRing R] {d : ℕ}
    (hd : ringKrullDim R = ↑d) : ringKrullDim R[X] = ↑(d+1) := by
  refine le_antisymm (dim_le_of_lt (poly_dim_lt ?_)) (poly_dim_ge hd.ge)
  rw [hd]
  exact Nat.cast_lt.mpr (Nat.lt_succ_self _)

theorem mvpoly_dim_fin [IsJacobsonRing R] [IsNoetherianRing R] {d : ℕ}
    (hd : ringKrullDim R = ↑d) (n : ℕ) : ringKrullDim (MvPolynomial (Fin n) R) = ↑(d+n) := by
  induction n with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv,
      hd, add_zero]
  | succ n ih =>
    let := isJacobsonRing_of_finiteType (A := R) (B := MvPolynomial (Fin n) R)
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.finSuccEquiv R n).toRingEquiv,
      poly_dim ih, add_assoc]

theorem mvpoly_dim (I : Type) [Finite I] [IsJacobsonRing R] [IsNoetherianRing R] {d : ℕ}
    (hd : ringKrullDim R = ↑d) : ringKrullDim (MvPolynomial I R) = ↑(Nat.card I+d) := by
  rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.renameEquiv R (Finite.equivFin I)).toRingEquiv,
    mvpoly_dim_fin hd, add_comm d]

theorem affine_dim (K R : Type) [Field K] [CommRing R] [Nontrivial R] [Algebra K R]
    [h : Algebra.FiniteType K R] : ∃ d : ℕ, ringKrullDim R = ↑d := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  have h₀ : ringKrullDim K = ↑(0 : ℕ) := by
    rw [Nat.cast_zero, ← ringKrullDimZero_iff_ringKrullDim_eq_zero]
    infer_instance
  have hle := ringKrullDim_le_of_surjective f.toRingHom hf
  rw [mvpoly_dim n h₀] at hle
  exact nat_dim_of_lt (hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _)))

end
end CharTwo.Local
