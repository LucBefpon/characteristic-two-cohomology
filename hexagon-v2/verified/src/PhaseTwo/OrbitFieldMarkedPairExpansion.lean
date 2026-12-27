import PhaseTwo.OrbitFieldMarked

/-! Opposite root vectors detect the product of the two parameters. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {L B : Type} [Field L] [CharP L 2] [IsAlgClosed L] [CommRing B] [Algebra L B] [Algebra.FiniteType L B] {H : AffineGroup L B} {P : H.Flag} {b : P.Data}

theorem rank_one {a : P.P} (r : b.Root a) (ha : a ∈ b.roots)
    (hs : b.RootSupport) (hd : b.NoDouble) (hr : b.RootRank) (u z : L) :
    localAd (r.plus.u u) (z • r.minus.vector) =
      z • r.minus.vector + H.model.ad (z • r.minus.vector) (u • r.plus.vector) +
      (u*z) • (u • r.plus.vector) := by
  have hhi (n : ℕ) (hn : 2 < n) : r.plus.term r.minus.vector n = 0 := by
    have hwt := r.plus.term_weight r.minus.vector_weight n
    have heq : -a + (n : ℤ) • a = ((n-1 : ℕ) : ℤ) • a := by
      have h1 : (n : ℤ) - 1 = ((n-1 : ℕ) : ℤ) := by omega
      rw [← h1,sub_smul,one_smul,sub_eq_add_neg,add_comm]
    rw [heq] at hwt
    exact hs.multiple hd ha (n-1) (by omega) _ hwt
  rw [map_smul,parameter_expansion_exact r.plus r.minus.vector 2 hhi]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    pow_zero,one_smul,Parameter.term_zero,pow_one,Parameter.term_one,
    (root_plus_term_two_minus hs hd hr r ha).1]
  rw [smul_add,smul_add,H.model.ad_symm (z • r.minus.vector),map_smul,
    H.model.ad_symm (u • r.plus.vector),map_smul,smul_smul,smul_smul,smul_smul,
    show z*u^2 = u*z*u by ring]

end
end PhaseTwo.OrbitFieldMarkedPair
