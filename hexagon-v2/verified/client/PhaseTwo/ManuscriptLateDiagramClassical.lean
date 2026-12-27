import PhaseTwo.ManuscriptLateDiagramTemplate
import PhaseTwo.ManuscriptLateOrthogonalTables

/-! # Theorem 12.6, entries of the B and D matrices in variable rank -/
namespace PhaseTwo.ManuscriptLate.Diagram
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.DegreeTable
open CharTwo.Extension.FaceData PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {s : Slope d} {p x y : Node d} {m n : ℕ}

def rowB (n i j : ℕ) : ℤ :=
  if i = j then 2 else if i+1 = j then (if j+1 = n then -2 else -1)
  else if j+1 = i then -1 else 0

def rowD (n i j : ℕ) : ℤ :=
  if i = j then 2 else
  if i+1 = j ∧ j+1 < n ∨ j+1 = i ∧ i+1 < n ∨ i+3 = n ∧ j+1 = n ∨ j+3 = n ∧ i+1 = n
  then -1 else 0

theorem formulaB (i j : Fin n) : (typeB n).C i j = rowB n i.val j.val := by
  change cartanB n i j = _
  by_cases hi : i.val+1 < n
  · have he : cartanB n i j = corootEmbedB n j i -
        corootEmbedB n j ⟨i.val+1,hi⟩ := by
      simp only [cartanB,embedB,ite_eq_left hi]
      exact Orthogonal.diff _ i ⟨i.val+1,hi⟩ rfl
    rw [he]
    simp only [corootEmbedB,rowB]
    grind
  have he : cartanB n i j = corootEmbedB n j ⟨n-1,by omega⟩ := by
    simp only [cartanB,embedB,ite_eq_right hi]
    exact Orthogonal.select _ ⟨n-1,by omega⟩
  rw [he]
  simp only [corootEmbedB,rowB]
  grind

theorem formulaD (hn : 3 ≤ n) (i j : Fin n) : (typeD n hn).C i j = rowD n i.val j.val := by
  change cartanD n i j = _
  by_cases hi : i.val+1 < n
  · have he : cartanD n i j = embedD n j i - embedD n j ⟨i.val+1,hi⟩ := by
      have hx (l) : embedD n i l =
          (if l.val = i.val then 1 else 0) - (if l.val = i.val+1 then 1 else 0) := by
        rw [embedD,ite_eq_left hi]
      simp only [cartanD,hx]
      exact Orthogonal.diff _ i ⟨i.val+1,hi⟩ rfl
    rw [he]
    simp only [embedD,rowD]
    grind
  have he : cartanD n i j = embedD n j ⟨n-2,by omega⟩ + embedD n j ⟨n-1,by omega⟩ := by
    have hx (l) : embedD n i l =
        (if l.val = n-2 then 1 else 0) + (if l.val = n-1 then 1 else 0) := by
      rw [embedD,ite_eq_right hi]
    simp only [cartanD,hx,add_mul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Orthogonal.select _ ⟨n-2,by omega⟩)
      (Orthogonal.select _ ⟨n-1,by omega⟩)
  rw [he]
  simp only [embedD,rowD]
  grind

end
end PhaseTwo.ManuscriptLate.Diagram
