import PhaseTwo.LayerSplitWeight
import PhaseTwo.IsotypicLayer

/-! # Presentations that recover the orbits of a prescribed filtration -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open GroundFiltration
variable {K E A B M N L : Type} [Field K] [Field E] [CharP E 2] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra E B]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {H : AffineGroup K A} {G : AffineGroup E B}
    {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {V : H.Representation M} {W : H.Representation N} {m : ℤ}
open GaloisLayer
variable {P Q : Submodule K M} {a : Decomposition V P Q} {v : Pair V P Q} {c : F.P → ℕ}

structure Marked (j : G.frobeniusTwist.Isomorphism (H.extendField E)) (d : F.Data)
    (v : Pair V P Q) (a : Decomposition V P Q) (m : ℤ) (n : F.P → ℕ)
    extends Presentation j d v.layer m where
  count : toPresentation.c = n
  group : Grouped j split a
  compare : change.e = group.change.e
  constant : ∀ i l, group.index i = group.index l → n i.val = n l.val

namespace Marked
variable (p : Marked j d v a m c)

theorem space (u : a.I) : p.atWeights (labels p.group u) = a.space u := by
  rw [← orbit_space p.group v u]
  apply Submodule.ext
  intro x
  rw [Presentation.mem,Presentation.mem,p.compare]
  rfl

theorem labels_iff (u : a.I) (μ : F.P) :
    μ ∈ labels p.group u ↔ ∃ i : ↥p.split.support, i.val = μ ∧ p.group.index i = u := Iff.rfl

theorem positive (u : a.I) {μ : F.P} (h : μ ∈ labels p.group u) : 0 < c μ := by
  obtain ⟨i,rfl,_⟩ := h
  exact lt_of_lt_of_eq ((p.split.positive _).mp i.property) (congrFun p.count i.val)

theorem label_union : (⋃ u, labels p.group u) = {μ | 0 < c μ} := by
  ext μ
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨u,hu⟩
    exact p.positive u hu
  intro h
  have hi := (p.split.positive μ).mpr (lt_of_lt_of_eq (show 0 < c μ from h) (congrFun p.count.symm μ))
  exact ⟨_,⟨⟨μ,hi⟩,rfl,rfl⟩⟩

end Marked
end
end PhaseTwo.LayerSplit
