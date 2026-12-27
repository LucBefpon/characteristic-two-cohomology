import PhaseTwo.UpperFieldTriple
import PhaseTwo.UpperFieldCouple

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Extension.ConstantRees
open HeightField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 250000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist} {d : F.Data}
    (red : G.Reductive) (u : Upper v F)

variable {red}

structure SplitTriple (t : Triple red v d) where
  ext : Split t.ext
  bar : Split t.bar
  tate : Split t.tate
  bar_eq : ∀ x, bar.equiv x = ext.equiv (iso v (viaBar red) x)
  tate_eq : ∀ x, tate.equiv x = ext.equiv (iso v (viaTate red) x)

def Triple.ofSplit (t : Triple red v d) (s : Split t.ext) : SplitTriple t where
  ext := s
  bar := coupled t.ext (viaBar red) s t.bar t.bar_eq
  tate := coupled t.ext (viaTate red) s t.tate t.tate_eq
  bar_eq _ := rfl
  tate_eq _ := rfl

omit [CharP L 2] [IsAlgClosed L] in
theorem Triple.split (t : Triple red v d) {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) : Nonempty (SplitTriple t) :=
  (t.ext.split hs).map t.ofSplit

variable (red)
include u in
theorem highest (d : F.Data) : Nonempty (Triple red v d) := by
  obtain ⟨a⟩ := ((d.schemeWeights_iff (red.extendField L)
    ((G.extendField L).extUntwist (red.extendField L).smooth)).mp
      (d.ext_weights (red.extendField L))).upper
  exact ⟨tripleOf red (extPresentation red u a)⟩

include u in
theorem highest_split (d : F.Data) {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) : ∃ t : Triple red v d, Nonempty (SplitTriple t) := by
  obtain ⟨t⟩ := highest red u d
  exact ⟨t,t.split hs⟩

end PhaseTwo.UpperField
