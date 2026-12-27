import PhaseTwo.UpperFieldPull
import PhaseTwo.HeightSymbolsDegree

/-! # The bar, Tate and derived presentations agree on highest vectors -/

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

def barTail (G : AffineGroup K A) (q : ℕ) :=
  (extTail G q).comap G.barExt.toLinearMap

def tateTail (G : AffineGroup K A) (q : ℕ) : Submodule K G.T :=
  (G.F q).restrictScalars K

abbrev BarPresentation (red : G.Reductive) (v : H.Hom G.frobeniusTwist) (d : F.Data) :=
  Presentation v d (bar red.smooth) (CohomologyHeight.BarH red) G.Hq (barTail G)

abbrev TatePresentation (red : G.Reductive) (v : H.Hom G.frobeniusTwist) (d : F.Data) :=
  Presentation v d (tate red.smooth) (CohomologyHeight.T red) (ABReview.tatePiece red) (tateTail G)

theorem viaBar : RationalIso (bar red.smooth) (derived red.smooth) G.barExt :=
  ⟨bar_to_derived red.smooth,derived_to_bar red.smooth⟩

theorem viaTate : RationalIso (tate red.smooth) (derived red.smooth) (splitting red).symm :=
  ⟨splitting_backward red,splitting_forward red⟩

theorem bar_height_iff (m : ℤ) (x : G.H) :
    G.barExt x ∈ (CohomologyHeight.H red).space m ↔
      x ∈ (CohomologyHeight.BarH red).space m :=
  ⟨fun hx => (G.barExt.symm_apply_apply x) ▸
    (show G.barExt.symm (G.barExt x) ∈ (CohomologyHeight.BarH red).space m from
      CohomologyHeight.bar_backward red m _ hx),CohomologyHeight.bar_forward red m x⟩

theorem tate_height_iff (m : ℤ) (x : G.T) :
    (splitting red).symm x ∈ (CohomologyHeight.H red).space m ↔
      x ∈ (CohomologyHeight.T red).space m := by
  rw [← CohomologyHeight.splitting_iff,(splitting red).apply_symm_apply]

theorem tate_degree_iff (q : ℕ) (x : G.T) :
    (splitting red).symm x ∈ G.FirstExtq q ↔ x ∈ ABReview.tatePiece red q := by
  refine ⟨fun hx => ⟨_,hx,(splitting red).apply_symm_apply x⟩,?_⟩
  rintro ⟨y,hy,rfl⟩
  change (splitting red).symm (splitting red y) ∈ _
  rwa [AlgEquiv.symm_apply_apply]

theorem tate_tail_iff (q : ℕ) (x : G.T) :
    (splitting red).symm x ∈ extTail G q ↔ x ∈ tateTail G q := by
  rw [← (splitting_spec red).mem_F_iff,(splitting red).apply_symm_apply]
  rfl

end PhaseTwo.UpperField
