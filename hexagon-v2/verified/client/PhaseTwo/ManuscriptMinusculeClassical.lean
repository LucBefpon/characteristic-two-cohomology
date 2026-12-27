import PhaseTwo.ManuscriptMinusculeIdentify
import CharTwo.ExampleSpinDeterminant
import CharTwo.ExampleSpinPfaffian
import CharTwo.ExampleSpinBn

/-!
# The actual middle-minor and spin Pfaffian representatives of Example 11.7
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
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.DegreeTable

theorem spinB (n : ℕ) (hn : 0 < n) :
    IsSelfDualMinuscule (typeB n) (unitVec ⟨n-1,by omega⟩) where
  selfDual i := by rw [typeB_opp]
  nonneg i := by unfold unitVec; split_ifs <;> omega
  minuscule x hx := by
    let i : Fin n := ⟨n-1,by omega⟩
    have hu (y : Fin n → ℤ) : wtPair (unitVec i) y = y i := by
      unfold wtPair unitVec
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    change wtPair (unitVec i) (corootB n x) = 0 ∨ wtPair (unitVec i) (corootB n x) = 1
    rw [hu]
    rcases (mem_posRootsB n x).mp hx with ⟨a,b,hab,hb,rfl⟩|⟨a,b,hab,hb,rfl⟩|⟨a,ha,rfl⟩
    · rw [corootB_rootMinusB n hab hb]
      unfold rootMinusB
      split_ifs <;> omega
    · rw [corootB_rootPlusB n hab hb]
      unfold i
      simp only
      split_ifs <;> omega
    rw [corootB_rootOneB n ha]
    unfold i
    simp only
    split_ifs <;> omega

theorem determinant (hp : Pinned p) {m : ℕ} (hm : 1 ≤ m)
    {ht : HasType d (typeA (2*m-1))} (sc : SimplyConnected ht) :
    Represents hp ht (sc.omega ⟨m-1,by omega⟩) (Matrix.det (lowerLeftMatrixQB K m hm)) := by
  rw [← (typeA_partPoly_eq_det K m hm).2.1]
  exact represents sc hp (sc.weightEquiv_omega _) (typeA_mid_isSelfDualMinuscule m hm)

theorem pfaffianD (hp : Pinned p) {m : ℕ} (hm : 2 ≤ m)
    {ht : HasType d (typeD (2*m) (by omega))} (sc : SimplyConnected ht) :
    Represents hp ht (sc.omega ⟨2*m-1,by omega⟩) (pfaffian (pfaffianMatrixDQB K m hm)) := by
  rw [← (typeD_partPoly_eq_pfaffian K m hm).2.1]
  exact represents sc hp (sc.weightEquiv_omega _) (typeD_even_spin_isSelfDualMinuscule m hm)

theorem pfaffianB (hp : Pinned p) {n : ℕ} (hn : 3 ≤ n)
    {ht : HasType d (typeB n)} (sc : SimplyConnected ht) :
    Represents hp ht (sc.omega ⟨n-1,by omega⟩) (pfaffian (pfaffianMatrixBQB K n)) := by
  rw [← (typeB_partPoly_eq_pfaffian K n hn).2.1]
  exact represents sc hp (sc.weightEquiv_omega _) (spinB n (by omega))

end
end PhaseTwo.ManuscriptMinuscule
