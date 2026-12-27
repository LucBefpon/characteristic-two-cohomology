import PhaseTwo.UpperFieldDerived
import PhaseTwo.UpperFieldComparisons

/-! # A common highest-vector presentation in all three cohomology rings -/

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

variable (r : ExtPresentation red v d)

def toBar : BarPresentation red v d :=
  r.pull (viaBar red) (bar_height_iff red) G.barExt_mem_iff (fun _ _ => Iff.rfl)

def toTate : TatePresentation red v d :=
  r.pull (viaTate red) (tate_height_iff red) (tate_degree_iff red) (tate_tail_iff red)

structure Triple (red : G.Reductive) (v : H.Hom G.frobeniusTwist) (d : F.Data) where
  ext : ExtPresentation red v d
  bar : BarPresentation red v d
  tate : TatePresentation red v d
  bar_eq : ∀ x, bar.coords x = ext.coords (iso v (viaBar red) x)
  tate_eq : ∀ x, tate.coords x = ext.coords (iso v (viaTate red) x)

def tripleOf : Triple red v d where
  ext := r
  bar := toBar red r
  tate := toTate red r
  bar_eq _ := rfl
  tate_eq _ := rfl


end PhaseTwo.UpperField
