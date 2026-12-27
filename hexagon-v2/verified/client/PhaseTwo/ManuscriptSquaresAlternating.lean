import PhaseTwo.ManuscriptSquaresRank

/-!
# Alternating nodes realize the full opposition rank in even type A
-/
namespace PhaseTwo.ManuscriptSquares.Simple
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction CharTwo.PhaseTwo.AC
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.DegreeTable
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Trace
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 170000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : ℕ}

def evenNode (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
def oddNode (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩

def vector (ht : HasType d (typeA (2*n))) (i : Fin n) :
    LinearMap.range (d.orbitOpp (ZMod 2)) :=
  ⟨_,OrbitLattice.reduce (ht.simple (evenNode i)),rfl⟩

def test (ht : HasType d (typeA (2*n))) (i : Fin n) :
    LinearMap.range (d.orbitOpp (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
  (reducePair (F := F) (ht.simpleCoroot (oddNode i))).comp (LinearMap.range _).subtype

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem triangular (red : G.Reductive) (ht : HasType d (typeA (2*n))) (i j : Fin n)
    (hi : i ≤ j) : test ht j (vector ht i) = if i = j then 1 else 0 := by
  let a := ht.simple (evenNode i)
  let b := ht.simpleCoroot (oddNode j)
  change reducePair (F := F) b (d.orbitOpp (ZMod 2) (fun k => (a k : ZMod 2))) = _
  rw [d.orbitOpp_cast]
  change reducePair (F := F) b (OrbitLattice.reduce (a - d.w₀ a)) = _
  rw [reducePair_apply]
  rw [show Lattice.pair b (a - d.w₀ a) = Lattice.pair (a - d.w₀ a) b from by
    unfold Lattice.pair;exact Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  dsimp only [a,b]
  rw [ht.w₀_simple red,sub_neg_eq_add,add_pair]
  unfold HasType.simpleCoroot HasType.simple
  rw [ht.cartan,ht.cartan]
  change ((cartanA (2*n) (evenNode i) (oddNode j) +
    cartanA (2*n) ((typeA (2*n)).opp (evenNode i)) (oddNode j) : ℤ) : ZMod 2) = _
  simp only [cartanA,Fin.ext_iff,typeA_opp,evenNode,oddNode]
  change (((if 2*i.val = 2*j.val+1 then 2 else if 2*i.val+1 = 2*j.val+1 ∨
    2*j.val+1+1 = 2*i.val then -1 else 0) + (if 2*n-1-2*i.val = 2*j.val+1 then 2 else if
    2*n-1-2*i.val+1 = 2*j.val+1 ∨ 2*j.val+1+1 = 2*n-1-2*i.val then -1 else 0) : ℤ) :
    ZMod 2) = if i.val = j.val then 1 else 0
  have he : ¬ (2*i.val = 2*j.val+1) := by omega
  have hn : ¬ (2*n-1-2*i.val+1 = 2*j.val+1 ∨ 2*j.val+1+1 = 2*n-1-2*i.val) := by omega
  rw [ite_eq_right he,ite_eq_right hn]
  by_cases h : i.val = j.val
  · rw [ite_eq_left h,ite_eq_left (Or.inl (by omega))]
    split <;> decide
  rw [ite_eq_right h,ite_eq_right (show ¬ (2*i.val+1 = 2*j.val+1 ∨ 2*j.val+1+1 = 2*i.val)
    from by omega)]
  split <;> decide

theorem full_rank (red : G.Reductive) (ht : HasType d (typeA (2*n))) :
    LinearIndependent (ZMod 2) (vector ht) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra h
  let S := Finset.univ.filter (fun k => c k ≠ 0)
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let j := S.max' hs
  have hj : c j ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have he := congrArg (test ht j) hc
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),map_smul,
    triangular red ht j j le_rfl,ite_eq_left rfl,smul_eq_mul,mul_one] at he
  · exact hj he
  intro k hk hkj
  by_cases hz : c k = 0
  · rw [hz,zero_smul,map_zero]
  have hle : k ≤ j := Finset.le_max' S k (Finset.mem_filter.mpr ⟨hk,hz⟩)
  rw [map_smul,triangular red ht k j hle,ite_eq_right hkj,smul_zero]

theorem zero_of_even (red : G.Reductive) (ht : HasType d (typeA (2*n))) : d.f = 0 := by
  have hn : n ≤ d.t₀ := by
    simpa only [Fintype.card_fin,Data.t₀] using (full_rank red ht).fintype_card_le_finrank
  rw [Data.f,rank_A red ht]
  omega

end
end PhaseTwo.ManuscriptSquares.Simple
