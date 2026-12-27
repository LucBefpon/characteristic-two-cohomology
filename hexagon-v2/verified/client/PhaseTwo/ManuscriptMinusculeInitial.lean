import PhaseTwo.ManuscriptMinusculeSeries

/-!
# Specialization of the initial form to a sum of lower root vectors
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

open Polynomial CharTwo.Symbol.RationalPath

omit [CharP K 2] in
theorem leading_coeff {P : K[X]} {z : K} {n : ℕ} (h : Leading n (fun t => P.eval t) z) :
    X^n ∣ P ∧ P.coeff n = z := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  have he : q*P = X^n*p := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_mul,eval_pow,eval_X,h]
  have hd (m : ℕ) (hm : m ≤ n) : X^m ∣ P := by
    induction m with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ m ih =>
      have hm' := ih (by omega)
      apply (divisible_succ_iff hm').mpr
      apply mul_left_cancel₀ hq
      rw [mul_zero,← coeff_zero_eq_eval_zero,
        ← coeff_divisible_mul (i := 0) (by rw [pow_zero]; exact one_dvd _) hm',
        zero_add,he,coeff_X_pow_mul',ite_eq_right (by omega)]
  refine ⟨hd n le_rfl,mul_left_cancel₀ hq ?_⟩
  rw [← hp,← coeff_zero_eq_eval_zero,
    ← coeff_divisible_mul (i := 0) (by rw [pow_zero]; exact one_dvd _) (hd n le_rfl),
    zero_add,he,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]

theorem initial (hp : Pinned p) (hm : IsMinuscule d lam)
    (u : ↥d.roots → K) (l : List ↥d.roots) :
    X^(d.degree lam).toNat ∣ series u (d.w₀ lam) l lam ∧
    (series u (d.w₀ lam) l lam).coeff (d.degree lam).toNat =
      G.model.atVector (velocity p u l) (initialForm hp.red F d (cascade p) (dominant hm)) := by
  let r := cascade p
  let f := principalMinor hp.red F d lam (dominant hm)
  have h : Chain p lam f lam f := .start
  have he : (fun t => (trail p u l t).eval
      (extremalCoeff hp.red F d r lam (dominant hm))) =
      (fun t => (series u (d.w₀ lam) l lam).eval t) := by
    funext t
    rw [extremalCoeff_eval]
    exact expand u hp hm (principalMinor_spec hp.red F d lam (dominant hm)) h l t
  obtain ⟨w,hw,hl⟩ := HasVelocity.symbol (extremalCoeff_order hp.red F d r (dominant hm)).1
  have hw' : w = initialForm hp.red F d (cascade p) (dominant hm) := by
    apply (G.fromPolynomial_bijective hp.red.smooth).1
    unfold initialForm AffineGroup.initial
    rw [G.fromPolynomial_adicIso,hw]
  have hc := hl _ _ (trail_velocity u p l)
  rw [he,hw'] at hc
  exact leading_coeff hc

end
end PhaseTwo.ManuscriptMinuscule
