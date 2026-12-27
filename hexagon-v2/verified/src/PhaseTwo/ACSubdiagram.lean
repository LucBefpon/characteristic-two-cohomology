import PhaseTwo.ACSubdiagramNodes

/-!
# A small standard Levi for every failure of the row bound

No classification of irreducible root systems is used. The selected
subdiagram occurs on the actual connected centralizer with its original
torus, and odd saturation of simple coroots descends to it.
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

theorem exists_small_levi [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (hsat : SimpleSaturated d) (hn : ¬ RowBound d) :
    ∃ H : Subgroup (G.Point K), (Hull.scheme H).Reductive ∧ IsLevi (Hull.incl H) ∧
      ∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data), SmallDiagram dL ∧ SimpleSaturated dL := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨S,hS⟩ := select_patch rank.support hn
  obtain ⟨μ,hd,hμ⟩ := select_cocharacter rank.support hsat S
  obtain ⟨H,redL,hι,FL,dL,e,h⟩ := levi_face red hd
  exact ⟨H,redL,hι,FL,dL,hS.transfer h.node h.node_injective
    (fun i => (hμ i).symm.trans (h.node_range i)) h.off,h.saturated hsat⟩

end
end CharTwo.PhaseTwo.AC
