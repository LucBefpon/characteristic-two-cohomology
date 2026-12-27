import AstraSprint.Folding
import CharTwo.SymbolPGLConjugate
import CharTwo.VertexGaussTrace
import CharTwo.VertexOrbitCascade

/-!
# The corrected SL₂ curve in Example 7.4

The two off-diagonal coefficients of any additive curve commute in the
sense that their values at two parameters have determinant zero.
Dilation by η acts linearly on this pair because the trace vanishes.
The cascade velocity has a nonzero off-diagonal entry by density.
Comparing first coefficients in the dilation law thus forces linearity.
The determinant determines the diagonal entries as well.
-/

namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint CharTwo.PGL2 Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type} [Field K]

private theorem linear_pair_curve [Infinite K] (p : Fin 2 → K[X])
    (hn : ∃ j, (p j).coeff 1 ≠ 0)
    (hc : ∀ i j t, (p i).eval t * (p j).eval 1 = (p i).eval 1 * (p j).eval t)
    (hd : ∀ (i : Fin 2) (r : Kˣ), ∃ a b : K, ∀ t : K,
      (p i).eval ((r : K) * t) = a * (p 0).eval t + b * (p 1).eval t)
    (i : Fin 2) : p i = C ((p i).coeff 1) * X := by
  obtain ⟨j, hj⟩ := hn
  have h₁ : C ((p j).eval 1) * p i = C ((p i).eval 1) * p j := by
    apply Polynomial.funext
    intro t
    rw [eval_mul, eval_mul, eval_C, eval_C, mul_comm, hc]
  have h₁' := congrArg (fun q : K[X] => q.coeff 1) h₁
  simp only [coeff_C_mul] at h₁'
  have h : p i = C ((p i).eval 1) * X := by
    apply poly_units_ext
    intro r
    obtain ⟨a, b, hr⟩ := hd i r
    have h₂ : C ((p j).eval 1) * (p i).comp (C (r : K) * X) =
        C ((p i).eval (r : K)) * p j := by
      apply Polynomial.funext
      intro t
      have hu := hr 1
      rw [mul_one] at hu
      rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, hr,
        eval_mul, eval_C, hu]
      linear_combination a * hc 0 j t + b * hc 1 j t
    have h₂' := congrArg (fun q : K[X] => q.coeff 1) h₂
    simp only [coeff_C_mul, comp_C_mul_X_coeff, pow_one] at h₂'
    rw [eval_mul, eval_C, eval_X]
    apply mul_right_cancel₀ hj
    rw [← h₂', ← mul_assoc, h₁']
    ring
  rw [h]
  simp

variable [CharP K 2] [IsAlgClosed K] {F : (S K).Flag} {d : F.Data}

private theorem cascade_off_ne (r : d.CascadeParameters) :
    ∃ i : Fin 2, r.X.val.lin (SL2.off K i) ≠ 0 := by
  by_contra! h
  obtain ⟨_, hx, ho, _⟩ := r.manuscript (SL2.reductive K)
  let z := (S K).polyD.restrict (SL2.z K 0).val
  have hz : z = 0 := by
    apply ho.lie.locus_embedding
    apply (S K).separating_of_smooth (SL2.reductive K).smooth
    intro g
    rw [map_zero, map_zero, AlgebraAction.orbitAt_eval, cone_act, actN]
    dsimp only [z]
    rw [Hom.pullN_restrict, pull_off, map_add, map_smul, map_smul, map_add,
      map_smul, map_smul]
    have he (i : Fin 2) :
        coneEval r.X hx ((S K).polyD.restrict (SL2.z K i).val) = 0 := by
      change coneEval r.X hx ((S K).polyD.restrict ((S K).linearJet (SL2.off K i))) = 0
      rw [coneEval_poly, linearJet_apply, Restricted.atVector_linear, jetCovector_apply, h]
    rw [he, he, smul_zero, smul_zero, zero_add]
  apply SL2.generator_value_not_square K 0
  exact ⟨0, by rw [SL2.generator_value, zero_pow (by decide)]; exact hz.symm⟩

variable (φ : (additiveLine K).Hom (S K))

omit [CharP K 2] [IsAlgClosed K] in
private theorem line_eval (t : K) (a : SL2.Coord K) :
    (φ.pull a).eval t = (φ.point (linePoint K t)).eval a := by
  rw [Hom.point_eval]
  exact (congrFun (Polynomial.coe_aeval_eq_eval t) (φ.pull a)).symm

private theorem line_trace : φ.pull (SL2.e K) = φ.pull (SL2.a K) := by
  apply Polynomial.funext
  intro t
  have h : (φ.point (linePoint K t))⁻¹ = φ.point (linePoint K t) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← linePoint_add, CharTwo.add_self_eq_zero, linePoint_zero, map_one]
  have e := congrArg (fun g : (S K).Point K => g.eval (SL2.a K)) h
  simp only [Point.inv_eval, SL2.σ_a] at e
  rw [line_eval, line_eval]
  exact e

omit [CharP K 2] [IsAlgClosed K] in
private theorem line_commute (i j : Fin 2) (t : K) :
    (φ.pull (SL2.off K i)).eval t * (φ.pull (SL2.off K j)).eval 1 =
      (φ.pull (SL2.off K i)).eval 1 * (φ.pull (SL2.off K j)).eval t := by
  have hc :
      φ.point (linePoint K t) * φ.point (linePoint K (1 : K)) =
      φ.point (linePoint K (1 : K)) * φ.point (linePoint K t) := by
    rw [← map_mul, ← map_mul, ← linePoint_add, ← linePoint_add, add_comm]
  have he := congrArg (fun g : (S K).Point K => SL2.points K K g 0 0) hc
  simp only [map_mul, SL2.mul_apply, SL2.points_entry] at he
  rw [mul_comm _ ((φ.point (linePoint K (1 : K))).eval (SL2.entry K 0 0))] at he
  have h := add_left_cancel he
  simp only [line_eval]
  fin_cases i <;> fin_cases j
  · exact mul_comm _ _
  · exact h
  · exact (mul_comm _ _).trans (h.symm.trans (mul_comm _ _))
  · exact mul_comm _ _

variable {φ} {p : d.RootGroups} {hex : d.Expansion} {ht : d.PositiveHeights}
    (hφ : CorrectedAt (SL2.reductive K) p hex ht φ)

include hφ

private theorem corrected_off (i : Fin 2) :
    φ.pull (SL2.off K i) = C ((φ.pull (SL2.off K i)).coeff 1) * X := by
  apply linear_pair_curve (fun j => φ.pull (SL2.off K j)) _ (line_commute φ) _ i
  · obtain ⟨j, hj⟩ := cascade_off_ne (cascadeOf p)
    rw [← hφ.velocity, Hom.tangent_apply, lineArc_unit] at hj
    exact ⟨j, hj⟩
  intro j r
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (r : K) (by decide : 0 < 2)
  have hn : s ≠ 0 := fun h => r.ne_zero (by rw [← hs, h, zero_pow (by decide)])
  let u := Units.mk0 s hn
  let g := d.etaAt u
  refine ⟨(g.eval (coefficient K j 0))^2, (g.eval (coefficient K j 1))^2, ?_⟩
  intro t
  have hd : g⁻¹ * φ.point (linePoint K t) * g = φ.point (linePoint K ((r : K) * t)) := by
    rw [← hs]
    exact hφ.dilates K u t
  have hz : (φ.point (linePoint K t)).eval (SL2.t K) = 0 := by
    rw [← line_eval, SL2.t, map_add, line_trace, CharTwo.add_self_eq_zero, eval_zero]
  simp only [line_eval]
  rw [← hd, ← conjugate_at, Hom.point_eval, conjugate_off, map_add, map_add,
    map_smul, map_smul, map_smul, hz, smul_zero, add_zero]
  rfl

private theorem corrected_diag :
    φ.pull (SL2.a K) = 1 + C ((φ.pull (SL2.a K)).coeff 1) * X := by
  let a := φ.pull (SL2.a K)
  let b := (φ.pull (SL2.b K)).coeff 1
  let c := (φ.pull (SL2.c K)).coeff 1
  have hb : φ.pull (SL2.b K) = C b * X := corrected_off hφ 0
  have hc : φ.pull (SL2.c K) = C c * X := corrected_off hφ 1
  have he : (a + 1)^2 = C (b * c) * X^2 := by
    have hd := congrArg φ.pull (SL2.det_relation K)
    rw [map_sub, map_mul, map_mul, line_trace, hb, hc, map_one] at hd
    have h : a * a = 1 + C b * X * (C c * X) := sub_eq_iff_eq_add.mp hd
    rw [CharTwo.add_sq, pow_two a, h, one_pow, add_right_comm, CharTwo.add_self_eq_zero,
      zero_add, map_mul]
    ring
  have he' := congrArg (fun q : K[X] => q.coeff 2) he
  simp only [squared_linear_term, coeff_add, coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
    add_zero, coeff_C_mul, coeff_X_one, one_pow, mul_one] at he'
  have h : a + 1 = C (a.coeff 1) * X := by
    apply frobenius_inj K[X] 2
    rw [frobenius_def, frobenius_def, he, mul_pow, ← map_pow, he']
  change a = 1 + C (a.coeff 1) * X
  rw [← h, add_comm 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Formula for the corrected curve as an identity of polynomial
coordinates. The coefficient of the indeterminate is the prescribed
cascade velocity evaluated on the corresponding matrix entry. -/
theorem example7_4_curve (i j : Fin 2) :
    φ.pull (SL2.entry K i j) =
      C ((1 : Matrix (Fin 2) (Fin 2) K) i j) +
      C ((cascadeOf p).X.val.lin (SL2.entry K i j)) * X := by
  rw [← hφ.velocity, Hom.tangent_apply, lineArc_unit]
  fin_cases i <;> fin_cases j
  · rw [Matrix.one_apply_eq, map_one]
    exact corrected_diag hφ
  · rw [Matrix.one_apply_ne (by decide), map_zero, zero_add]
    exact corrected_off hφ 0
  · rw [Matrix.one_apply_ne (by decide), map_zero, zero_add]
    exact corrected_off hφ 1
  · rw [Matrix.one_apply_eq, map_one]
    change φ.pull (SL2.e K) = 1 + C ((φ.pull (SL2.e K)).coeff 1) * X
    rw [line_trace]
    exact corrected_diag hφ

omit hφ in
/-- For any original cascade parameters, the unique corrected morphism of
Proposition 6.1 has matrix 1 + tX over every test algebra. -/
theorem example7_4_curve_at {r : d.CascadeParameters}
    (h : Corrects (SL2.reductive K) r φ) {R : Type} [CommRing R] [Algebra K R]
    (t : R) (i j : Fin 2) :
    SL2.points K R (φ.point (linePoint K t)) i j =
      (1 : Matrix (Fin 2) (Fin 2) R) i j +
      t * algebraMap K R (r.X.val.lin (SL2.entry K i j)) := by
  obtain ⟨q, _, _, he, _, hq⟩ := h
  have hr : cascadeOf q = r := by
    cases r
    exact congrArg Flag.Data.CascadeParameters.mk (funext he)
  rw [SL2.points_entry, Hom.point_eval, example7_4_curve hq, hr]
  change aeval t _ = _
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, mul_comm]
  simp [Matrix.one_apply]

end
end PhaseTwo.Manuscript
