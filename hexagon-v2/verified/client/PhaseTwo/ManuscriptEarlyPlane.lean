import CharTwo.ExamplePGL2Geom
import CharTwo.SymbolPGLInseparable
import CharTwo.VertexMatrixConeTangent
import PhaseTwo.MultiplicityLocalJets
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Global maps from the plane in Example 7.4

Use degree-zero functions on the specified projective open. Write
A = a²/q, B = b²/q, C = c²/q, D = bc/q, where q = a² + bc.
On any polynomial curve, AB is a square and A² + BC = 1. Differentiating
shows that A and B each divide their own derivative. The derivatives
therefore vanish. This argument is global on the source. A tangent vector
to the affine plane always extends to a polynomial curve, and the tangent
vector [0 : 1 : 1 + ε] detects the obstruction to étaleness.
-/
namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PGL2 CharTwo.PGL2.Cotner
open CharTwo.Symbol.Jets Polynomial
open PhaseTwo.Multiplicity (JetAt)
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [CharP K 2]

private theorem derivative_pair {a b c m : K[X]} (h : a ^ 2 + b * c = 1)
    (hs : a * b = m ^ 2) : derivative a = 0 ∧ derivative b = 0 := by
  have hd : derivative a * b = a * derivative b := by
    have h₀ := congrArg derivative hs
    rw [derivative_mul, derivative_sq, show (2 : K) = 0 from CharP.cast_eq_zero K 2,
      C_0, zero_mul, zero_mul] at h₀
    exact (eq_neg_of_add_eq_zero_left h₀).trans (CharTwo.neg_eq _)
  constructor
  · apply dvd_derivative_iff.mp
    refine ⟨a * derivative a + c * derivative b, ?_⟩
    calc
      derivative a = (a ^ 2 + b * c) * derivative a := by rw [h, one_mul]
      _ = a * (a * derivative a) + c * (derivative a * b) := by ring
      _ = _ := by rw [hd]; ring
  · apply dvd_derivative_iff.mp
    refine ⟨a * derivative a + c * derivative b, ?_⟩
    calc
      derivative b = (a ^ 2 + b * c) * derivative b := by rw [h, one_mul]
      _ = a * (a * derivative b) + b * (c * derivative b) := by ring
      _ = _ := by rw [← hd]; ring

private theorem plane_curve (f : ProjComplement K →ₐ[K] K[X]) :
    derivative (f (projGen K 1 1)) = 0 ∧ derivative (f (projGen K 1 2)) = 0 := by
  have h : f (projGen K 0 0) ^ 2 + f (projGen K 1 1) * f (projGen K 2 2) = 1 := by
    rw [← map_mul, projGen_exchange K 1 1 2 2, map_mul, ← pow_two,
      ← AffineGroup.add_sq K, ← map_add, projGen_fundamental, map_one, one_pow]
  have hs : f (projGen K 0 0) * f (projGen K 1 1) = f (projGen K 0 1) ^ 2 := by
    rw [← map_mul, projGen_exchange, map_mul, pow_two]
  obtain ⟨ha, hb⟩ := derivative_pair h hs
  refine ⟨hb, ?_⟩
  have eq := congrArg (fun x => derivative (f x)) (projGen_fundamental K)
  rwa [map_add, map_add, ha, zero_add, map_one, derivative_one] at eq

omit [CharP K 2] in
private theorem plane_slope {p : K[X]} (h : derivative p = 0) :
    DualTest.slope K K (cut K 2 p) = 0 := by
  rw [DualTest.slope_cut]
  have hc := congrArg (fun f : K[X] => f.coeff 0) h
  simpa only [coeff_derivative, Nat.cast_zero, zero_add, mul_one, coeff_zero] using hc

abbrev PlaneRing (K : Type) [Field K] := MvPolynomial (Fin 2) K

/-- Both the numerator and the denominator of c/b = (bc/q)/(b²/q)
have zero differential after pullback along any global plane map. -/
theorem plane_slope_zero (f : ProjComplement K →ₐ[K] PlaneRing K)
    (v : PlaneRing K →ₐ[K] Trunc K 2) :
    DualTest.slope K K (v (f (projGen K 1 1))) = 0 ∧
    DualTest.slope K K (v (f (projGen K 1 2))) = 0 := by
  let g : PlaneRing K →ₐ[K] K[X] :=
    MvPolynomial.aeval fun i => DualTest.representative K K (v (MvPolynomial.X i))
  have hg : (cut K 2).comp g = v := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    dsimp only [g]
    rw [MvPolynomial.aeval_X, DualTest.cut_representative]
  rw [← hg]
  obtain ⟨h₁, h₂⟩ := plane_curve (g.comp f)
  exact ⟨plane_slope h₁, plane_slope h₂⟩

theorem plane_ratio_slope (f : ProjComplement K →ₐ[K] PlaneRing K)
    (v : PlaneRing K →ₐ[K] Trunc K 2) (r : Trunc K 2)
    (hu : DualTest.origin K K (v (f (projGen K 1 1))) ≠ 0)
    (hr : v (f (projGen K 1 1)) * r = v (f (projGen K 1 2))) :
    DualTest.slope K K r = 0 := by
  obtain ⟨hb, hd⟩ := plane_slope_zero f v
  rw [← hr, DualTest.slope_mul, hb, mul_zero, add_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_left hu

/-- Values of the normalized projective coordinates at [0 : 1 : 1]. -/
def At011 (x : ProjComplement K →ₐ[K] K) : Prop :=
  ∀ i j, x (projGen K i j) = ![(0 : K), 1, 1] i * ![(0 : K), 1, 1] j

private theorem plane_direction (K : Type) [Field K] [CharP K 2] :
    ∃ a : ProjComplement K →ₐ[K] Trunc K 2,
      At011 ((DualTest.origin K K).comp a) ∧ DualTest.slope K K (a (projGen K 1 1)) = 1 := by
  let t := infinitesimal K
  let v : Fin 3 → Trunc K 2 := ![0, 1, t]
  let r := fun i j => v i * v j * t
  have hf : r 0 0 + r 1 2 = 1 := by
    change 0 * 0 * t + 1 * t * t = 1
    rw [zero_mul, zero_mul, zero_add, one_mul]
    exact infinitesimal_sq K
  obtain ⟨a, ha⟩ := proj_hom_of_rank_one K r
    (by intro i j; dsimp only [r]; ring) hf (by intro i j k l; dsimp only [r]; ring)
  have ht : DualTest.origin K K t = 1 := by
    change DualTest.origin K K (1 + cut K 2 X) = 1
    rw [map_add, map_one, DualTest.origin_cut, coeff_X_zero, add_zero]
  have hv (i : Fin 3) : DualTest.origin K K (v i) = ![(0 : K), 1, 1] i := by
    fin_cases i
    · exact map_zero _
    · exact map_one _
    · exact ht
  refine ⟨a, ?_, ?_⟩
  · intro i j
    rw [AlgHom.comp_apply, ha]
    dsimp only [r]
    rw [map_mul, map_mul, hv, hv, ht, mul_one]
  rw [ha]
  change DualTest.slope K K (1 * 1 * t) = 1
  rw [one_mul, one_mul]
  exact infinitesimal_slope K

private theorem plane_nil (K : Type) [Field K] :
    IsNilpotent (RingHom.ker (DualTest.origin K K)) := by
  refine ⟨2, ?_⟩
  rw [pow_two (RingHom.ker (DualTest.origin K K))]
  apply bot_unique
  apply Ideal.mul_le.mpr
  intro a ha b hb
  rw [RingHom.mem_ker] at ha hb
  apply Ideal.mem_bot.mpr
  apply dualTest_ext (K := K)
  · rw [map_mul, ha, zero_mul, map_zero]
  rw [DualTest.slope_mul, ha, hb, zero_mul, zero_add, zero_mul, map_zero]

theorem plane_no_jet (f : ProjComplement K →ₐ[K] PlaneRing K) (x : PlaneRing K →ₐ[K] K)
    (hx : At011 (x.comp f)) : ¬ JetAt f x := by
  obtain ⟨a, ha, hs⟩ := plane_direction K
  have he : (DualTest.origin K K).comp a = x.comp f := by
    apply AlgHom.adjoin_ext
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact (ha i j).trans (hx i j).symm
  intro h
  obtain ⟨v, ⟨_, hv⟩, _⟩ := h _ _ (plane_nil K) a he
  rw [← hv] at hs
  exact zero_ne_one ((plane_slope_zero f v).1.symm.trans hs)

/-- The claimed obstruction for the actual reduced PGL₂ involution ring. -/
theorem example7_4_no_etale (f : (group K).Involutions →ₐ[K] PlaneRing K)
    (x : PlaneRing K →ₐ[K] K)
    (hx : At011 (x.comp (f.comp (involutionProjEquiv K).symm.toAlgHom))) :
    ¬ JetAt f x := by
  intro h
  exact plane_no_jet _ _ hx (h.comp (JetAt.of_equiv _ _))

end
end PhaseTwo.Manuscript
