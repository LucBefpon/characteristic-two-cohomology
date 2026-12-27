import PhaseTwo.ManuscriptLateDiagramFork

/-! # Theorem 12.6, every failure of the row bound has a forbidden component

The construction starts with a small patch. The completed component
has one of the seven Cartan tables B, D, E₆, E₇, E₈, F₄, G₂.
The remaining diagrams have only A and C factors.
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
variable [IsAlgClosed K] {z : Node d}

theorem fork (hs : d.RootSupport) (s : Slope d) (hn : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (hx : off d x p = 1) (hpx : off d p x = 1)
    (hy : off d y p = 1) (hpy : off d p y = 1)
    (hz : off d z p = 1) (hpz : off d p z = 1) : Excluded d := by
  obtain ⟨hne,hne',hne''⟩ := hn
  have hi : Function.Injective ![x,y,z] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hne,hne',hne'',Ne.symm hne,Ne.symm hne',Ne.symm hne'']
  have hsum : ∑ i, off d p (![x,y,z] i) = 3 := by simp [Fin.sum_univ_three,hpx,hpy,hpz]
  have hu := (all_neighbors hs p ![x,y,z] hi hsum).2 s
  simp [Fin.sum_univ_three,hpx,hpy,hpz] at hu
  have h₀ := s.half hs (i := p) (j := x) (by omega)
  have h₁ := s.half hs (i := p) (j := y) (by omega)
  have h₂ := s.half hs (i := p) (j := z) (by omega)
  obtain ⟨f,hf⟩ := trace_all hs p ![x,y,z] hi hsum
    (by intro i; fin_cases i; exact hx; exact hy; exact hz) s
    (by intro i; fin_cases i <;> simp <;> omega)
  have hw (i : Fin 3) : f.weight i = 1 := by
    rw [Fan.weight,hf]
    fin_cases i <;> simp [hpx,hpy,hpz]
  obtain ⟨u,h₁,h₂⟩ := arrange f.extent
  apply fork_sorted hs (f.change u) _ h₁ h₂
  · change ∑ i, s.v ((f.arm (u i)).a 1) < 2 * s.v p
    rw [Equiv.sum_comp u (fun i => s.v ((f.arm i).a 1))]
    rw [Fin.sum_univ_three,hf,hf,hf]
    exact hu
  funext i
  have he : (f.change u).weight i = 1 := hw (u i)
  rw [he]
  fin_cases i <;> rfl

theorem excluded (hs : d.RootSupport) (hd : d.NoDouble) (hr : ¬ RowBound d) :
    Excluded d := by
  obtain ⟨s⟩ := slope hs hd
  obtain ⟨_,q⟩ := select_patch hs hr
  cases q with
  | g2 x p hx h => exact triple hs s hx h
  | b3 x p y h hx hpx hpy hy _ => exact double hs s h hx hpx hpy hy
  | d4 x p y z h hx hpx hy hpy hz hpz _ _ _ => exact fork hs s h hx hpx hy hpy hz hpz

end
end PhaseTwo.ManuscriptLate.Diagram
