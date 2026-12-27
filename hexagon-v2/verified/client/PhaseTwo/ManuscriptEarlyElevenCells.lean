import PhaseTwo.ManuscriptEarlyElevenSupport
import CharTwo.HighestTransverse

/-! # Root lines inside a parabolic containing the negative Borel -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

variable {H : Subgroup (G.Point K)}

def line (F : G.Flag) (H : Subgroup (G.Point K)) (a : F.P) : Prop :=
  ∃ v ∈ subgroupLie H, F.T.Weight a v ∧ v ≠ 0

def simpleSet (d : F.Data) (H : Subgroup (G.Point K)) := simples d (line F H)

omit [IsAlgClosed K] [CharP K 2] in
theorem simple_subset (d : F.Data) (H : Subgroup (G.Point K)) :
    simpleSet d H ⊆ simpleRoots d.roots := by
  classical
  exact Finset.filter_subset _ _

omit [IsAlgClosed K] [CharP K 2] in
theorem torus_le (hb : F.minus ≤ H) : F.T.τ.range ≤ H := by
  rw [← F.opposite]
  exact inf_le_right.trans hb

theorem negative (hp : p.RootSpaces) (hb : F.minus ≤ H)
    (a : F.P) (ha : a ∈ d.roots) : line F H (-a) :=
  ⟨_,(p.root a ha).minus.vector_in (fun t => hb ((p.root a ha).negative t).1),
    (p.root a ha).minus.vector_weight,hp.minus_nonzero ha⟩

theorem whole_line (hp : p.RootSpaces) (h : line F H a) (ha : a ≠ 0)
    {v : G.lie} (hv : F.T.Weight a v) : v ∈ subgroupLie H := by
  obtain ⟨u,hu,hw,hn⟩ := h
  obtain ⟨c,rfl⟩ := hp.multiple ha hw hn hv
  exact Submodule.smul_mem _ c hu

end
end PhaseTwo.Manuscript.Parabolic
