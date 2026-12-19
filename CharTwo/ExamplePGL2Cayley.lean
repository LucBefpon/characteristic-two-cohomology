import CharTwo.SymbolPGLGeneralLinear
import CharTwo.VertexMatrixConeJets

/-!
# Cayley–Hamilton criterion for involutions in `PGL₂` in characteristic two

Over any commutative ring `R` of characteristic two, every `2 × 2` matrix `M`
satisfies `M² = (trace M) • M + (det M) • 1`. Consequently:
* for any `g ∈ GL₂(R)`, `g² = (det g) • 1 ↔ trace g = 0`;
* for any reduced commutative `K`-algebra `R` (`CharP K 2`),
  `(∃ c : R, g² = c • 1) ↔ trace g = 0` and `(PGL2.fromGL K R g)² = 1 ↔ trace g = 0`;
* reducedness is essential: over the dual numbers `K[ε]/(ε²)`, the matrix
  `diag(1 + ε, 1)` maps to a `PGL₂`-involution with nonzero trace `ε`.

This is the first step in Cotner's `PGL₂` involution locus calculation
(`inputs/source/orbits.tex`, lines 228–236).
-/
namespace CharTwo.PGL2.Cotner
noncomputable section
set_option autoImplicit false
open AffineGroup Matrix.GeneralLinearGroup

/-- Cayley–Hamilton for `2 × 2` matrices in characteristic two:
`M² = (trace M) • M + (det M) • 1`. -/
theorem cayley_hamilton {R : Type} [CommRing R] [CharP R 2] (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Fin.sum_univ_two,
    Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diag_apply,
      smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, CharTwo.sub_eq_add]
  · simp only [ite_true, mul_one]
    have hadd : M 0 0 * M 1 1 + M 1 1 * M 0 0 = 0 := by
      rw [mul_comm (M 1 1), CharTwo.add_self_eq_zero]
    calc
      M 0 0 * M 0 0 + M 0 1 * M 1 0
          = M 0 0 * M 0 0 + (M 0 0 * M 1 1 + M 1 1 * M 0 0) + M 0 1 * M 1 0 := by
            rw [hadd, add_zero]
      _ = (M 0 0 + M 1 1) * M 0 0 + (M 0 0 * M 1 1 + M 0 1 * M 1 0) := by ring
  · rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    ring
  · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring
  · simp only [ite_true, mul_one]
    have hadd : M 0 0 * M 1 1 + M 0 0 * M 1 1 = 0 := CharTwo.add_self_eq_zero _
    calc
      M 1 0 * M 0 1 + M 1 1 * M 1 1
          = (M 0 0 * M 1 1 + M 0 0 * M 1 1) + M 1 0 * M 0 1 + M 1 1 * M 1 1 := by
            rw [hadd, zero_add]
      _ = (M 0 0 + M 1 1) * M 1 1 + (M 0 0 * M 1 1 + M 0 1 * M 1 0) := by ring

/-- Over any commutative ring of characteristic two, `g ∈ GL₂(R)` satisfies
`g² = (det g) • 1` if and only if `trace g = 0`. -/
theorem sq_eq_det_iff_trace_zero {R : Type} [CommRing R] [CharP R 2] (g : GL (Fin 2) R) :
    g.val ^ 2 = g.val.det • (1 : Matrix (Fin 2) (Fin 2) R) ↔ g.val.trace = 0 := by
  constructor
  · intro h
    have hch := cayley_hamilton g.val
    rw [h] at hch
    have htr : g.val.trace • g.val = 0 := by
      have := congrArg (fun M => M - g.val.det • (1 : Matrix (Fin 2) (Fin 2) R)) hch
      simpa using this.symm
    have hmul : (g.val.trace • g.val) * g⁻¹.val = 0 := by rw [htr, Matrix.zero_mul]
    rw [Matrix.smul_mul] at hmul
    have hinv : g.val * g⁻¹.val = 1 := congrArg Units.val (mul_inv_cancel g)
    rw [hinv] at hmul
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) hmul
    simpa using h00
  · intro htr
    rw [cayley_hamilton, htr, zero_smul, zero_add]

/-- Over a reduced commutative ring of characteristic two, `g²` is a scalar matrix
if and only if `trace g = 0`. -/
theorem sq_scalar_iff_trace_zero {R : Type} [CommRing R] [CharP R 2] [IsReduced R]
    (g : GL (Fin 2) R) :
    (∃ c : R, g.val ^ 2 = c • (1 : Matrix (Fin 2) (Fin 2) R)) ↔ g.val.trace = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hdet : (g.val.det) ^ 2 = c ^ 2 := by
      have hd := congrArg Matrix.det hc
      rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
      exact hd
    have hsq : (c + g.val.det) ^ 2 = 0 := by
      rw [CharTwo.add_sq, hdet, CharTwo.add_self_eq_zero]
    have h0 : c + g.val.det = 0 := IsReduced.eq_zero (c + g.val.det) ⟨2, hsq⟩
    have hceq : c = g.val.det := CharTwo.add_eq_zero.mp h0
    rw [hceq] at hc
    exact (sq_eq_det_iff_trace_zero g).mp hc
  · intro htr
    exact ⟨g.val.det, (sq_eq_det_iff_trace_zero g).mpr htr⟩

/-- Over any reduced `K`-algebra `R` (`CharP K 2`), the image of `g ∈ GL₂(R)`
in `PGL₂(R)` is an involution if and only if `trace g = 0`. -/
theorem fromGL_involution_iff (K : Type) [Field K] [CharP K 2]
    {R : Type} [CommRing R] [Algebra K R] [IsReduced R] (g : GL (Fin 2) R) :
    (PGL2.fromGL K R g) ^ 2 = 1 ↔ g.val.trace = 0 := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact ⟨fun _ => Subsingleton.elim _ _, fun _ => by
      apply Point.ext; apply AlgHom.ext; intro _; exact Subsingleton.elim _ _⟩
  · have : CharP R 2 := charP_of_injective_algebraMap (algebraMap K R).injective 2
    rw [← map_pow, PGL2.fromGL_kernel]
    constructor
    · rintro ⟨t, ht⟩
      refine (sq_scalar_iff_trace_zero g).mp ⟨t.val, ?_⟩
      have hval : (g ^ 2).val = (scalar (Fin 2) t).val := congrArg Units.val ht
      rw [Units.val_pow_eq_pow_val] at hval
      rw [hval]
      ext i j
      change Matrix.scalar (Fin 2) t.val i j = (t.val • (1 : Matrix (Fin 2) (Fin 2) R)) i j
      rw [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> simp
    · intro htr
      refine ⟨Matrix.GeneralLinearGroup.det g, Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val, (sq_eq_det_iff_trace_zero g).mpr htr]
      ext i j
      change (g.val.det • (1 : Matrix (Fin 2) (Fin 2) R)) i j =
        Matrix.scalar (Fin 2) (Matrix.GeneralLinearGroup.det g).val i j
      rw [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> simp [Matrix.GeneralLinearGroup.det]

/-- For an arbitrary (possibly nonreduced) `K`-algebra `R` (`CharP K 2`),
`trace g = 0` always implies `(fromGL K R g)² = 1`. -/
theorem fromGL_involution_of_trace_zero (K : Type) [Field K] [CharP K 2]
    {R : Type} [CommRing R] [Algebra K R] (g : GL (Fin 2) R) (htr : g.val.trace = 0) :
    (PGL2.fromGL K R g) ^ 2 = 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · apply Point.ext; apply AlgHom.ext; intro _; exact Subsingleton.elim _ _
  · have : CharP R 2 := charP_of_injective_algebraMap (algebraMap K R).injective 2
    rw [← map_pow, PGL2.fromGL_kernel]
    refine ⟨Matrix.GeneralLinearGroup.det g, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, (sq_eq_det_iff_trace_zero g).mpr htr]
    ext i j
    change (g.val.det • (1 : Matrix (Fin 2) (Fin 2) R)) i j =
      Matrix.scalar (Fin 2) (Matrix.GeneralLinearGroup.det g).val i j
    rw [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp [Matrix.GeneralLinearGroup.det]

/-- Nonreduced counterexample: over the dual numbers `K[ε]/(ε²)`, the diagonal
matrix `diag(1 + ε, 1)` squares to the identity matrix (so its image in `PGL₂`
is an involution), yet its trace is `ε ≠ 0`. -/
theorem nonreduced_counterexample (K : Type) [Field K] [CharP K 2] :
    ∃ g : GL (Fin 2) (Symbol.Jets.Trunc K 2),
      (PGL2.fromGL K (Symbol.Jets.Trunc K 2) g) ^ 2 = 1 ∧ g.val.trace ≠ 0 := by
  let ε : Symbol.Jets.Trunc K 2 := DualTest.epsilon K
  have hε2 : ε ^ 2 = 0 := by rw [pow_two]; exact DualTest.epsilon_square K
  have hnt : Nontrivial (Symbol.Jets.Trunc K 2) :=
    RingHom.domain_nontrivial (DualTest.origin K K).toRingHom
  have : CharP (Symbol.Jets.Trunc K 2) 2 :=
    charP_of_injective_algebraMap (algebraMap K (Symbol.Jets.Trunc K 2)).injective 2
  let M : Matrix (Fin 2) (Fin 2) (Symbol.Jets.Trunc K 2) := !![1 + ε, 0; 0, 1]
  have hM2 : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [M]
    have h1 : (1 + ε) * (1 + ε) = 1 + ε ^ 2 := by
      rw [← pow_two, CharTwo.add_sq, one_pow]
    rw [h1, hε2, add_zero]
  let g : GL (Fin 2) (Symbol.Jets.Trunc K 2) := ⟨M, M, hM2, hM2⟩
  refine ⟨g, ?_, ?_⟩
  · rw [← map_pow]
    have hg2 : g ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, pow_two]; exact hM2)
    rw [hg2, map_one]
  · intro htr
    have heq : g.val.trace = ε := by
      rw [Matrix.trace, Fin.sum_univ_two]
      change (1 + ε) + 1 = ε
      rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    rw [heq] at htr
    have h1 := congrArg (DualTest.slope K K) htr
    have hsl : DualTest.slope K K ε = 1 := by
      change DualTest.slope K K (Symbol.Jets.cut K 2 Polynomial.X) = 1
      rw [DualTest.slope_cut, Polynomial.coeff_X_one]
    rw [hsl, map_zero] at h1
    exact one_ne_zero h1

end
end CharTwo.PGL2.Cotner
