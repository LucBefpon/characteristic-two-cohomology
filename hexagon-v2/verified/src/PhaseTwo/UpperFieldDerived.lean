import PhaseTwo.UpperFieldLabels
import PhaseTwo.FrobeniusActionExtension

/-! # The highest-vector coordinates of actual Ext over the ground field -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Extension.ConstantRees
open HeightField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist} {d : F.Data}
    (red : G.Reductive) (u : Upper v F)

def extGeometric (L : Type) [Field L] [Algebra K L] [CharP L 2] :
    Geometric (derived (G := G) red.smooth) (G.extendField L).extAction (G.scalarExt L) :=
  geometric red.smooth (G.scalarExt_extends L) (derived_change L red.smooth)
    (derived_factor (G := G.extendField L) (red.extendField L).smooth)

abbrev ExtPresentation (red : G.Reductive) (v : H.Hom G.frobeniusTwist) (d : F.Data) :=
  Presentation v d (derived red.smooth) (CohomologyHeight.H red) G.FirstExtq (extTail G)

variable (a : d.UpperIso ((G.extendField L).extUntwist (red.extendField L).smooth))

theorem derived_stage (m : ℤ) :
    extendSpace (G.scalarExt_extends L) ((CohomologyHeight.H red).space m) =
      d.W (G.extendField L).extAction.rep (2*m) := by
  have h := (CohomologyHeight.H_base red L).layers m
  exact h.trans (height_closed (red.extendField L) _ d (2*m))

theorem derived_height_support (m : ℤ)
    (x : ((G.extendField L).extUntwist (red.extendField L).smooth).upperFixed F) :
    x.val.val ∈ extendSpace (G.scalarExt_extends L) ((CohomologyHeight.H red).space m) ↔
    ∀ i, (a.equiv x).coeff i ≠ 0 → d.height i.val ≤ m := by
  have h := ext_height (red.extendField L) a m x
  rw [derived_height,Untwist.mem_sub] at h
  rw [derived_stage red (d := d)]
  exact h

theorem derived_degree_support (q : ℕ)
    (x : ((G.extendField L).extUntwist (red.extendField L).smooth).upperFixed F) :
    x.val.val ∈ extendSpace (G.scalarExt_extends L) (G.FirstExtq q) ↔
    ∀ i, (a.equiv x).coeff i ≠ 0 → d.degree i.val = q := by
  have h : extendSpace (G.scalarExt_extends L) (G.FirstExtq q) =
      (G.extendField L).FirstExtq q := G.extendExt_degree L q
  exact (Iff.of_eq (congrArg (x.val.val ∈ ·) h)).trans (ext_degree (red.extendField L) a q x)

theorem derived_tail_support (q : ℕ)
    (x : ((G.extendField L).extUntwist (red.extendField L).smooth).upperFixed F) :
    x.val.val ∈ extendSpace (G.scalarExt_extends L) (extTail G q) ↔
    ∀ i, (a.equiv x).coeff i ≠ 0 → q ≤ d.degree i.val := by
  exact (Iff.of_eq (congrArg (x.val.val ∈ ·) (extend_tail red L q))).trans
    (ext_tail (red.extendField L) a q x)

def extPresentation : ExtPresentation red v d :=
  presentation (d := d) (J := CohomologyHeight.H red) (D := G.FirstExtq) (Z := extTail G)
    (extGeometric red L) u a (derived_height_support red a) (derived_degree_support red a)
      (derived_tail_support red a)

end PhaseTwo.UpperField
