import PhaseTwo.ACSubdiagramSelect

/-!
# Transport of a selected subdiagram along a node embedding
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B}
    {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P} {μ : F.Y}

omit [IsAlgClosed K] in
theorem Patch.transfer {S : Finset (Node d)} (h : Patch d S) (p : Node dL → Node d)
    (hin : Function.Injective p) (hr : ∀ i, i ∈ S ↔ ∃ j, p j = i)
    (hoff : ∀ i j, off dL i j = off d (p i) (p j)) : SmallDiagram dL := by
  cases h with
  | g2 s m sm ms =>
    obtain ⟨s',rfl⟩ := (hr s).mp (by simp)
    obtain ⟨m',rfl⟩ := (hr m).mp (by simp)
    refine .g2 s' m' ?_ (by rw [hoff,sm]) (by rw [hoff,ms])
    intro i
    simpa only [Finset.mem_insert,Finset.mem_singleton,hin.eq_iff] using (hr _).mpr ⟨i,rfl⟩
  | b3 i m s ne im mi ms sm iz =>
    obtain ⟨i',rfl⟩ := (hr i).mp (by simp)
    obtain ⟨m',rfl⟩ := (hr m).mp (by simp)
    obtain ⟨s',rfl⟩ := (hr s).mp (by simp)
    refine .b3 i' m' s' ?_ (mt (congrArg p) ne)
      (by rw [hoff,im]) (by rw [hoff,mi]) (by rw [hoff,ms])
      (by rw [hoff,sm]) (by rw [hoff,iz])
    intro j
    simpa only [Finset.mem_insert,Finset.mem_singleton,hin.eq_iff] using (hr _).mpr ⟨j,rfl⟩
  | d4 i m j k ne im mi jm mj km mk ij ik jk =>
    obtain ⟨i',rfl⟩ := (hr i).mp (by simp)
    obtain ⟨m',rfl⟩ := (hr m).mp (by simp)
    obtain ⟨j',rfl⟩ := (hr j).mp (by simp)
    obtain ⟨k',rfl⟩ := (hr k).mp (by simp)
    refine .d4 i' m' j' k' ?_ ⟨mt (congrArg p) ne.1,mt (congrArg p) ne.2.1,
      mt (congrArg p) ne.2.2⟩ (by rw [hoff,im]) (by rw [hoff,mi])
      (by rw [hoff,jm]) (by rw [hoff,mj]) (by rw [hoff,km]) (by rw [hoff,mk])
      (by rw [hoff,ij]) (by rw [hoff,ik]) (by rw [hoff,jk])
    intro z
    simpa only [Finset.mem_insert,Finset.mem_singleton,hin.eq_iff] using (hr _).mpr ⟨z,rfl⟩

end
end CharTwo.PhaseTwo.AC
