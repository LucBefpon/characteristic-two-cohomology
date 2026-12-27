import CharTwo.StrongPolynomialBasis

/-!
# Changing the grading on a polynomial extension

The old normalization uses the cohomological degree. After adjoining
one parameter, change to any connected grading for which old positive
pieces have zero constant component. No bound for the new pairing
degree is needed.
-/
namespace CharTwo.Vertex.Adjoin
noncomputable section
open Polynomial Regular Free
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {H : ℤ → R → Prop} (G : Grading (algebraMap K R) H)


variable {H' : ℤ → R → Prop} (L : Grading (algebraMap K R) H')
    {σ : Type} {r : σ → R} {d : ℕ}

include L in
theorem no_constant (ha : ∀ (q : ℤ) (x : R), 0 < q → H q x → L.proj 0 x = 0)
    (hd : 0 < d) (hr : ∀ i : σ, H d (r i)) (i : Option σ) :
    (grading L).proj 0 (parameter d r i) = 0 := by
  cases i with
  | none =>
    have hx := (grading L).on_pure (x_power L d) 0
    exact hx.trans (ite_eq_right (by omega))
  | some j =>
    apply FRegular.polynomial_ext
    intro n
    change (project L 0 (C (r j))).coeff n = _
    rw [project_coeff,coeff_C,coeff_zero]
    by_cases he : n = 0
    · rw [he,ite_eq_left rfl,Nat.cast_zero,sub_zero]
      exact ha _ _ (by omega) (hr j)
    rw [ite_eq_right he,map_zero]

variable [IsDomain R] [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K R]

include G L in
theorem pairing (hc : Connected K H) (hl : Connected K H')
    (ha : ∀ (q : ℤ) (x : R), 0 < q → H q x → L.proj 0 x = 0)
    (hp : RegularPairing K H) : ResiduePairing K (piece H') := by
  obtain ⟨d,σ,B,hσ,hB,w,r,g,P,hw⟩ := symmetric_presentation G hc hp
  exact (presentation G P).change_grading (grading G) (grading L) (shifts_symm P.pos hw)
    (connected L hl) (no_constant L ha P.pos P.parameter)

end
end CharTwo.Vertex.Adjoin
