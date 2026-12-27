import PhaseTwo.ManuscriptEarlySpecialTangentTrace

/-! # Generation by rank-one square-zero matrices -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open Matrix

omit [NeZero n] [IsAlgClosed K] in
theorem span_trace (P : Submodule K (MatrixN n K))
    (hP : ∀ M : MatrixN n K, M*M = 0 → M.rank ≤ 1 → M ∈ P)
    (M : MatrixN n K) (hM : M.trace = 0) : M ∈ P := by
  have hv (a b : I n → K) (h : b ⬝ᵥ a = 0) : vecMulVec a b ∈ P := by
    apply hP _ _ (rank_vecMulVec_le a b)
    rw [vecMulVec_mul_vecMulVec,h,zero_smul,vecMulVec_zero]
  have ho (i j : I n) (h : i ≠ j) : single i j (1 : K) ∈ P := by
    rw [single_eq_single_vecMulVec_single]
    apply hv
    rw [single_one_dotProduct,Pi.single_eq_of_ne (Ne.symm h)]
  have hd (i j : I n) : single i i (1 : K) + single j j 1 ∈ P := by
    by_cases h : i = j
    · rw [h,← Matrix.single_add,CharTwo.add_self_eq_zero,Matrix.single_zero]
      exact P.zero_mem
    let a : I n → K := Pi.single i 1 + Pi.single j 1
    have e : a ⬝ᵥ a = 0 := by
      dsimp only [a]
      rw [add_dotProduct,single_one_dotProduct,single_one_dotProduct,Pi.add_apply,Pi.add_apply,
        Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (Ne.symm h),
        add_zero,zero_add,CharTwo.add_self_eq_zero]
    have t := hv a a e
    dsimp only [a] at t
    rw [add_vecMulVec,vecMulVec_add,vecMulVec_add,← single_eq_single_vecMulVec_single,
      ← single_eq_single_vecMulVec_single,← single_eq_single_vecMulVec_single,
      ← single_eq_single_vecMulVec_single] at t
    convert P.sub_mem t (P.add_mem (ho i j h) (ho j i (Ne.symm h))) using 1
    abel
  have e (X : MatrixN n K) : X + X.trace • single 0 0 (1 : K) ∈ P := by
    induction X using Matrix.induction_on with
    | h_add p q hp hq =>
      rw [trace_add,add_smul,add_add_add_comm]
      exact P.add_mem hp hq
    | h_std_basis i j c =>
      by_cases h : i = j
      · rw [h,trace_single_eq_same]
        simpa only [smul_add,smul_single,smul_eq_mul,mul_one] using P.smul_mem c (hd j 0)
      rw [trace_single_eq_of_ne i j c h,zero_smul,add_zero]
      simpa only [smul_single,smul_eq_mul,mul_one] using P.smul_mem c (ho i j h)
  simpa only [hM,zero_smul,add_zero] using e M

end
end PhaseTwo.Manuscript.Special
