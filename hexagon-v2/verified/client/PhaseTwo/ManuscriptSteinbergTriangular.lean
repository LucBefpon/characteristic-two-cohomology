import PhaseTwo.ManuscriptSteinbergTrace

/-! # Lower trace terms use strictly smaller fundamental heights -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

namespace System
variable (D : System d)

theorem height_formula (a : F.P) :
    d.height a = ∑ i, D.pairingAt a i * d.height (D.ω i) := by
  conv_lhs => rw [← D.basis a]
  simp only [height,Lattice.sum_pair,Lattice.smul_pair,pairingAt]

theorem nonnegative {a : F.P} (h : D.Positive a) : 0 ≤ d.height a := by
  rw [D.height_formula a]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (D.regular i).le

theorem occurs {a : F.P} (h : D.Positive a) (i : Fin F.rank)
    (hi : D.pairingAt a i ≠ 0) : d.height (D.ω i) ≤ d.height a := by
  rw [D.height_formula a]
  have hp : (1:ℤ) ≤ D.pairingAt a i := by have := h i; omega
  apply le_trans (le_mul_of_one_le_left (D.regular i).le hp)
  exact Finset.single_le_sum (fun j _ => mul_nonneg (h j) (D.regular j).le) (Finset.mem_univ i)

omit [Algebra K R] in
theorem scale_congr (a : F.P) (x y : Fin F.rank → R)
    (h : ∀ i, d.height (D.ω i) ≤ d.height a → x i = y i) :
    (∏ k, D.scale a x k) = ∏ k, D.scale a y k := by
  by_cases ha : D.Positive a
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : D.pairingAt a i = 0
    · simp [scale,exp,hi]
    unfold scale
    rw [h i (D.occurs ha _ hi)]
  rw [D.scale_zero ha,D.scale_zero ha]

end System

namespace Family
variable {D : System d} (V : Family D)

theorem triangular (i : Fin F.rank) (x y : Fin F.rank → R)
    (h : ∀ j, d.height (D.ω j) < d.height (D.ω i) → x j = y j) :
    V.rest i x = V.rest i y := by
  refine congrArg (· - (Fintype.card (V.rep i).I : R)) (Finset.sum_congr rfl fun j hj => ?_)
  have hl := V.lower i j (Finset.mem_erase.mp hj).1
  rw [D.scale_congr _ x y (fun k hk => h k (hk.trans_lt hl))]

end Family

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
