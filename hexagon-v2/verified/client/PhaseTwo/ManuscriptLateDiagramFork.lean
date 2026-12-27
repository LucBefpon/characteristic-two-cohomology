import PhaseTwo.ManuscriptLateDiagramCases

/-! # Theorem 12.6, the branch lengths at a trivalent vertex

Order the three lengths increasingly. The first is one. If the second
is not one, it is two and the last has length between two and four.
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

theorem arrange (l : Fin 3 → ℕ) :
    ∃ u : Equiv.Perm (Fin 3), l (u 0) ≤ l (u 1) ∧ l (u 1) ≤ l (u 2) := by
  suffices h : ∃ u : Fin 3 → Fin 3, (∀ i j, u i = u j → i = j) ∧
      l (u 0) ≤ l (u 1) ∧ l (u 1) ≤ l (u 2) by
    obtain ⟨u,hi,h⟩ := h
    exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp (fun i j => hi i j)),h⟩
  by_cases h : l 0 ≤ l 1
  · by_cases h' : l 1 ≤ l 2
    · exact ⟨![0,1,2],by decide,h,h'⟩
    by_cases h'' : l 0 ≤ l 2
    · exact ⟨![0,2,1],by decide,h'',le_of_not_ge h'⟩
    exact ⟨![2,0,1],by decide,le_of_not_ge h'',h⟩
  by_cases h' : l 0 ≤ l 2
  · exact ⟨![1,0,2],by decide,le_of_not_ge h,h'⟩
  by_cases h'' : l 1 ≤ l 2
  · exact ⟨![1,2,0],by decide,h'',le_of_not_ge h'⟩
  exact ⟨![2,1,0],by decide,le_of_not_ge h'',le_of_not_ge h⟩

def Fan.change (f : Fan s p m) (u : Equiv.Perm (Fin m)) : Fan s p m where
  arm i := f.arm (u i)
  distinct := f.distinct.comp u.injective
  full y hy := by
    obtain ⟨i,rfl⟩ := f.full y hy
    exact ⟨u.symm i,by rw [u.apply_symm_apply]⟩

variable [IsAlgClosed K]

theorem fork_sorted (hs : d.RootSupport) (f : Fan s p 3)
    (hw : f.weight = ![1,1,1]) (h₁ : f.extent 0 ≤ f.extent 1) (h₂ : f.extent 1 ≤ f.extent 2)
    (hu : (∑ i, s.v ((f.arm i).a 1)) < 2 * s.v p) : Excluded d := by
  rw [Fin.sum_univ_three] at hu
  change (f.arm 0).len ≤ (f.arm 1).len at h₁
  change (f.arm 1).len ≤ (f.arm 2).len at h₂
  have h₀ := (f.arm 0).pos
  have hl : (f.arm 0).len = 1 := by
    by_contra! hn
    have a := (f.arm 0).bound hs 2 (by omega)
    have b := (f.arm 1).bound hs 2 (by omega)
    have c := (f.arm 2).bound hs 2 (by omega)
    norm_num at a b c
    omega
  by_cases hd : (f.arm 1).len = 1
  · obtain ⟨c⟩ := f.component hs hw (l := ![1,1,(f.arm 2).len])
      (by funext i; fin_cases i; exact hl; exact hd; rfl) (tableD _)
    exact .D _ c
  have a := (f.arm 0).bound hs 1 (by omega)
  norm_num at a
  have hm : (f.arm 1).len = 2 := by
    by_contra! hn
    have b := (f.arm 1).bound hs 3 (by omega)
    have c := (f.arm 2).bound hs 3 (by omega)
    norm_num at b c
    omega
  have hr : (f.arm 2).len ≤ 4 := by
    by_contra! hn
    have b := (f.arm 1).bound hs 2 (by omega)
    have c := (f.arm 2).bound hs 5 (by omega)
    norm_num at b c
    omega
  have h (n : ℕ) (he : (f.arm 2).len = n) : f.extent = ![1,2,n] := by
    funext i
    fin_cases i
    · exact hl
    · exact hm
    exact he
  rcases (show (f.arm 2).len = 2 ∨ (f.arm 2).len = 3 ∨ (f.arm 2).len = 4 by omega) with e|e|e
  · exact .E6 (f.component hs hw (h _ e) tableE6).some
  · exact .E7 (f.component hs hw (h _ e) tableE7).some
  exact .E8 (f.component hs hw (h _ e) tableE8).some

end
end PhaseTwo.ManuscriptLate.Diagram
