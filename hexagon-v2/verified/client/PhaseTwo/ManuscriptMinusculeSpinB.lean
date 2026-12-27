import PhaseTwo.ManuscriptMinusculeSmall

/-!
# Pfaffian and opposite-Borel restriction for every positive rank of type B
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

open CharTwo.DegreeTable MvPolynomial

theorem pfaffianB_all (hp : Pinned p) {n : ℕ} (hn : 0 < n)
    {ht : HasType d (typeB n)} (sc : SimplyConnected ht) :
    Represents hp ht (sc.omega ⟨n-1,by omega⟩) (pfaffian (pfaffianMatrixBQB K n)) := by
  by_cases h : 3 ≤ n
  · exact pfaffianB hp h sc
  suffices he : partPolyQB (typeB n) K
      (minPartSet (typeB n) (unitVec ⟨n-1,by omega⟩)) = pfaffian (pfaffianMatrixBQB K n) by
    rw [← he]
    exact represents sc hp (sc.weightEquiv_omega _) (spinB n hn)
  rcases show n = 1 ∨ n = 2 by omega with rfl|rfl
  · change partPolyQB (typeB 1) K (minPartSet (typeB 1) (unitVec 0)) = _
    rw [b1,partPolyQB,Finset.sum_singleton,Finset.prod_singleton,one_edge]
    unfold pfaffianMatrixBQB
    rw [dite_eq_left (by decide : (0 : Fin (2*1)) ≠ 1)]
  change partPolyQB (typeB 2) K (minPartSet (typeB 2) (unitVec 1)) = _
  rw [b2,partPolyQB,Finset.sum_singleton,Finset.prod_singleton,one_edge]
  unfold pfaffianMatrixBQB
  rw [dite_eq_left (by decide : (0 : Fin (2*1)) ≠ 1)]

end
end PhaseTwo.ManuscriptMinuscule
