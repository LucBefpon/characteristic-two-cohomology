import PhaseTwo.ManuscriptLateDiagramTables
import PhaseTwo.ManuscriptLateDiagramExceptional
import PhaseTwo.ManuscriptLateDiagramStar

/-! # Theorem 12.6, a multiple edge at a row of sum three -/
namespace PhaseTwo.ManuscriptLate.Diagram
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.DegreeTable
open CharTwo.Extension.FaceData PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {s : Slope d} {p x y : Node d} {m n : ℕ}

/-- An entire component on which the involution obstruction applies. -/
inductive Excluded (d : F.Data) : Prop where
  | B {n : ℕ} : 3 ≤ n → Component d (typeB n) → Excluded d
  | D {n : ℕ} (hn : 3 ≤ n) : Component d (typeD n hn) → Excluded d
  | E6 : Component d typeE6 → Excluded d
  | E7 : Component d typeE7 → Excluded d
  | E8 : Component d typeE8 → Excluded d
  | F4 : Component d typeF4 → Excluded d
  | G2 : Component d typeG2 → Excluded d

variable [IsAlgClosed K]

theorem triple (hs : d.RootSupport) (s : Slope d) (hx : off d x p = 1)
    (hp : off d p x = 3) : Excluded d := by
  have hi : Function.Injective ![x] := Function.injective_of_subsingleton _
  have hsum : ∑ i, off d p (![x] i) = 3 := by simp [hp]
  have hu := s.entry hs p x
  rw [hp] at hu
  obtain ⟨f,hf⟩ := trace_all hs p ![x] hi hsum (by intro i; fin_cases i; exact hx) s
    (by intro i; fin_cases i; exact (s.heavy hs (by omega : 2 ≤ off d p x)).1)
  have he : (f.arm 0).a 1 = x := hf 0
  have h₁ : (f.arm 0).len = 1 := by
    have h := (f.arm 0).pos
    by_contra! hn
    have hb := (f.arm 0).bound hs 2 (by omega)
    rw [he] at hb
    norm_num at hb
    omega
  obtain ⟨c⟩ := f.component hs (w := ![3]) (l := ![1])
    (by funext i; fin_cases i; exact (congrArg (off d p) he).trans hp)
    (by funext i; fin_cases i; exact h₁) tableG2
  exact .G2 c

theorem double (hs : d.RootSupport) (s : Slope d) (hn : x ≠ y)
    (hx : off d x p = 1) (hpx : off d p x = 1)
    (hpy : off d p y = 2) (hy : off d y p = 1) : Excluded d := by
  have hi : Function.Injective ![x,y] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hn,Ne.symm hn]
  have hsum : ∑ i, off d p (![x,y] i) = 3 := by simp [Fin.sum_univ_two,hpx,hpy]
  have hu := (all_neighbors hs p ![x,y] hi hsum).2 s
  simp [Fin.sum_univ_two,hpx,hpy] at hu
  have h₀ := s.half hs (i := p) (j := y) (by omega)
  have h₁ := s.half hs (i := p) (j := x) (by omega)
  obtain ⟨f,hf⟩ := trace_all hs p ![x,y] hi hsum
    (by intro i; fin_cases i; exact hx; exact hy) s
    (by intro i; fin_cases i <;> simp <;> omega)
  have he : (f.arm 0).a 1 = x := hf 0
  have he' : (f.arm 1).a 1 = y := hf 1
  have hw : f.weight = ![1,2] := by
    funext i
    fin_cases i
    · exact (congrArg (off d p) he).trans hpx
    exact (congrArg (off d p) he').trans hpy
  have hl := (f.arm 0).pos
  have hr := (f.arm 1).pos
  by_cases h : (f.arm 1).len = 1
  · obtain ⟨c⟩ := f.component hs hw (l := ![(f.arm 0).len,1])
      (by funext i; fin_cases i; rfl; exact h) (tableB _)
    exact .B (by omega) c
  have h₂ := (f.arm 1).bound hs 2 (by omega)
  rw [he'] at h₂
  norm_num at h₂
  have hl' : (f.arm 0).len = 1 := by
    by_contra! hn'
    have ht := (f.arm 0).bound hs 2 (by omega)
    rw [he] at ht
    norm_num at ht
    omega
  have hr' : (f.arm 1).len = 2 := by
    by_contra! hn'
    have ht := (f.arm 1).bound hs 3 (by omega)
    rw [he'] at ht
    norm_num at ht
    omega
  obtain ⟨c⟩ := f.component hs hw (l := ![1,2])
    (by funext i; fin_cases i; exact hl'; exact hr') tableF4
  exact .F4 c

end
end PhaseTwo.ManuscriptLate.Diagram
