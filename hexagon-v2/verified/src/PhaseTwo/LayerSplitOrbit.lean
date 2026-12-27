import PhaseTwo.LayerSplitSupport
import PhaseTwo.IsotypicGrouped

/-! # The supported submodule for an orbit is the given ground summand -/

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
variable {D : Type} [AddCommGroup D] [Module E D] {X : G.frobeniusTwist.Representation D}
    {c : F.P → ℕ} {s : Split d X m c} {P Q : Submodule K M} {a : Decomposition V P Q}
    (g : Grouped j s a) (v : Pair V P Q)

omit [CharP E 2] in
theorem pair_action (w : Pair V P Q) (u : H.Dual) (x : Piece P Q) :
    v.layer.action u x = w.layer.action u x := by
  obtain ⟨x,rfl⟩ := project_onto _ _ x
  rw [v.act_project,w.act_project]
  exact congrArg (HeightKernel.project P Q) (Subtype.ext
    ((v.act_level u x).trans (w.act_level u x).symm))

def fromGrouped : Presentation j d v.layer m where
  U := D
  X := X
  c := c
  split := s
  change := ⟨g.change.e,fun u x => by rw [pair_action v a.pair]; exact g.change.lifts u x⟩

def labels (u : a.I) : Set F.P := {μ | ∃ i : ↥s.support, i.val = μ ∧ g.index i = u}

theorem mem_labels (u : a.I) (i : ↥s.support) : i.val ∈ labels g u ↔ g.index i = u := by
  constructor
  · rintro ⟨l,he,hl⟩
    exact (congrArg g.index (Subtype.ext he.symm)).trans hl
  exact fun h => ⟨i,rfl,h⟩

theorem orbit_space (u : a.I) : (fromGrouped g v).atWeights (labels g u) = a.space u := by
  apply Submodule.ext
  intro x
  rw [← GaloisProjection.one_mem E (a.space u),g.support]
  change (∀ i : ↥s.support, i.val ∉ labels g u → ∀ k,
    s.e (g.change.e ((1:E) ⊗ₜ[K] x)) ⟨i,k⟩ = 0) ↔ _
  exact forall_congr' fun i => imp_congr_left (not_congr (mem_labels g u i))
end
end PhaseTwo.LayerSplit
