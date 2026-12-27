import PhaseTwo.ManuscriptLateDiagramClassical

/-! # Theorem 12.6, the two unbounded families at a row of sum three

The long branch is numbered backwards. For the double edge the short
end is last. At a fork the two short branches are last.
-/
namespace PhaseTwo.ManuscriptLate.Diagram
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.DegreeTable
open CharTwo.Extension.FaceData PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {s : Slope d} {p x y : Node d} {m n : ℕ}

def codeB (n : ℕ) (i : Fin (n+2)) : Address 2 :=
  if i.val ≤ n then (0,n-i.val) else (1,1)

def codeD (n : ℕ) (i : Fin (n+3)) : Address 3 :=
  if i.val ≤ n then (2,n-i.val) else if i.val = n+1 then (0,1) else (1,1)

theorem entriesB (i j : Fin (n+2)) :
    entry ![1,2] (codeB n i) (codeB n j) = (typeB (n+2)).C i j := by
  rw [formulaB]
  by_cases hi : i.val ≤ n <;> by_cases hj : j.val ≤ n <;>
    simp [entry,codeB,hi,hj,rowB] <;> grind

theorem entriesD (i j : Fin (n+3)) :
    entry ![1,1,1] (codeD n i) (codeD n j) = (typeD (n+3) (by omega)).C i j := by
  rw [formulaD]
  have he (k : Fin (n+3)) : (![1,1,1] : Fin 3 → ℤ) (codeD n k).1 = 1 := by
    generalize (codeD n k).1 = a
    fin_cases a <;> rfl
  unfold entry
  rw [he]
  unfold codeD rowD
  grind

def tableB (n : ℕ) : Table (typeB (n+2)) ![1,2] ![n,1] where
  code := codeB n
  valid i := by by_cases hi : i.val ≤ n <;> simp [codeB,hi]
  separate i j := by
    by_cases hi : i.val ≤ n <;> by_cases hj : j.val ≤ n <;>
      simp [codeB,hi,hj,Fin.ext_iff] <;> omega
  origin := ⟨⟨n,by omega⟩,by simp [codeB]⟩
  all k := by
    fin_cases k
    · intro j
      change Fin n at j
      refine ⟨⟨n-1-j.val,by omega⟩,?_⟩
      rw [codeB,ite_eq_left (by dsimp; omega)]
      exact Prod.ext rfl (by dsimp; omega)
    intro j
    change Fin 1 at j
    refine ⟨⟨n+1,by omega⟩,?_⟩
    rw [codeB,ite_eq_right (by dsimp; omega)]
    exact Prod.ext rfl (by dsimp; omega)
  rows := entriesB

def tableD (n : ℕ) : Table (typeD (n+3) (by omega)) ![1,1,1] ![1,1,n] where
  code := codeD n
  valid i := by
    by_cases hi : i.val ≤ n <;> by_cases hj : i.val = n+1 <;> simp [codeD,hi,hj]
  separate i j := by
    unfold codeD
    split_ifs <;> simp only [Fin.ext_iff] <;> omega
  origin := ⟨⟨n,by omega⟩,by simp [codeD]⟩
  all k := by
    fin_cases k
    · intro j
      change Fin 1 at j
      refine ⟨⟨n+1,by omega⟩,?_⟩
      rw [codeD,ite_eq_right (by dsimp; omega),ite_eq_left rfl]
      exact Prod.ext rfl (by dsimp; omega)
    · intro j
      change Fin 1 at j
      refine ⟨⟨n+2,by omega⟩,?_⟩
      rw [codeD,ite_eq_right (by dsimp; omega),ite_eq_right (by dsimp; omega)]
      exact Prod.ext rfl (by dsimp; omega)
    intro j
    change Fin n at j
    refine ⟨⟨n-1-j.val,by omega⟩,?_⟩
    rw [codeD,ite_eq_left (by dsimp; omega)]
    exact Prod.ext rfl (by dsimp; omega)
  rows := entriesD

end
end PhaseTwo.ManuscriptLate.Diagram
