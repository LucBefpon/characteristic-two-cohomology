import PhaseTwo.ACSubdiagramPosition
import PhaseTwo.ACSubdiagramTransfer

/-!
# Simple roots, Cartan entries and saturation on a Levi face

Nonnegativity of the defining functional ensures that every positive
decomposition of a zero-weight root takes place inside the face.
This identifies its simple roots and restricts the odd weight system.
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

section
omit [IsAlgClosed K]

theorem LeviFace.simple (h : LeviFace d ι dL e μ) (a : FL.P) :
    a ∈ simpleRoots dL.roots ↔
      e a ∈ simpleRoots d.roots ∧ Lattice.pair (e a) μ = 0 := by
  rw [mem_simpleRoots,mem_simpleRoots,h.positive]
  constructor
  · rintro ⟨⟨ha,h₀⟩,hi⟩
    refine ⟨⟨ha,?_⟩,h₀⟩
    intro b hb c hc he
    have hb' := h.dominant _ hb
    have hc' := h.dominant _ hc
    rw [← he,add_pair] at h₀
    have hbL : e.symm b ∈ dL.roots := by
      rw [h.positive,e.apply_symm_apply]
      exact ⟨hb,by omega⟩
    have hcL : e.symm c ∈ dL.roots := by
      rw [h.positive,e.apply_symm_apply]
      exact ⟨hc,by omega⟩
    exact hi _ hbL _ hcL (by rw [← map_add,he,e.symm_apply_apply])
  rintro ⟨⟨ha,hi⟩,h₀⟩
  refine ⟨⟨ha,h₀⟩,?_⟩
  intro b hb c hc he
  exact hi _ ((h.positive _).mp hb).1 _ ((h.positive _).mp hc).1 (by rw [← map_add,he])

def LeviFace.node (h : LeviFace d ι dL e μ) (i : Node dL) : Node d :=
  ⟨e i.val,((h.simple _).mp i.property).1⟩

theorem LeviFace.node_injective (h : LeviFace d ι dL e μ) : Function.Injective h.node :=
  fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))

theorem LeviFace.node_range (h : LeviFace d ι dL e μ) (i : Node d) :
    Lattice.pair i.val μ = 0 ↔ ∃ j, h.node j = i := by
  constructor
  · intro hi
    have hm : e.symm i.val ∈ simpleRoots dL.roots := by
      rw [h.simple,e.apply_symm_apply]
      exact ⟨i.property,hi⟩
    exact ⟨⟨_,hm⟩,Subtype.ext (e.apply_symm_apply _)⟩
  rintro ⟨j,rfl⟩
  exact ((h.simple _).mp j.property).2

end

theorem LeviFace.off (h : LeviFace d ι dL e μ) (i j : Node dL) :
    off dL i j = off d (h.node i) (h.node j) := by
  simp only [AC.off,h.node_injective.eq_iff]
  have he : cartan d (h.node i) (h.node j) = cartan dL i j :=
    h.pair (node_root j) i.val
  rw [he]

theorem LeviFace.saturated (h : LeviFace d ι dL e μ) (hsat : SimpleSaturated d) :
    SimpleSaturated dL := by
  obtain ⟨w⟩ := oddWeights_iff_saturated.mpr hsat
  apply oddWeights_iff_saturated.mp
  refine ⟨⟨w.r,fun i => e.symm (w.weight (h.node i)),?_⟩⟩
  intro i j
  rw [← h.pair (node_root j),e.apply_symm_apply]
  exact (w.pair (h.node i) (h.node j)).trans (by simp only [h.node_injective.eq_iff])

end
end CharTwo.PhaseTwo.AC
