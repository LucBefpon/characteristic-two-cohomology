import PhaseTwo.ACSpinDataSeparate

/-!
# Spin frames and the remaining G₂ case
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {i m j k : Node d} {a b c : F.P}

theorem cases_of_small [IsAlgClosed K] (h : SmallDiagram d) (hsat : SimpleSaturated d) :
    SpinData d ∨ ∃ s m, Hexagon d s m := by
  cases h with
  | g2 s m hall sm ms => exact .inr ⟨s,m,hall,sm,ms⟩
  | b3 k m i hall ne km mk mi im ki =>
    have hh : SpinFrame d i m i k := by
      refine ⟨?_,ne.symm,ne.symm,im,im,km,?_,?_,mk,off_diag _,?_,?_⟩
      · intro z
        rcases hall z with he|he|he
        · exact Or.inr (Or.inr (Or.inr he))
        · exact Or.inr (Or.inl he)
        exact Or.inl he
      · rw [ite_eq_left rfl,mi]
      · rw [ite_eq_left rfl,mi]
      · exact (off_zero k i).mp ki
      exact (off_zero k i).mp ki
    exact .inl (hh.data hsat)
  | d4 i m j k hall ne im mi jm mj km mk ij ik jk =>
    have hh : SpinFrame d i m j k :=
      ⟨hall,ne.2.1,ne.2.2,im,jm,km,by rw [ite_eq_right ne.1,mi],
        by rw [ite_eq_right ne.1,mj],mk,ij,ik,jk⟩
    exact .inl (hh.data hsat)

theorem small_cases [IsAlgClosed K] (_red : G.Reductive) (h : SmallDiagram d)
    (hsat : SimpleSaturated d) : SpinData d ∨ ∃ s m, Hexagon d s m :=
  cases_of_small h hsat

end
end CharTwo.PhaseTwo.AC
