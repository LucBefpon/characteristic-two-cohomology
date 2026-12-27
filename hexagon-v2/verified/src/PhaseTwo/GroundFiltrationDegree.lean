import PhaseTwo.GroundFiltrationOrdinary

/-! # Finite filtrations over K on the three graded algebras in each degree -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open HeightField HeightKernel UpperField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
variable [IsAlgClosed L] {F : (G.extendField L).Flag} (d : F.Data)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist} (hs : Matches F σ)


theorem ext_piece_base (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] (q : ℕ) :
    Untwist.sub (extendSpace (G.scalarExt_extends L) (G.FirstExtq q)) =
      ABDegree.piece (G.extendField L) q := by
  have he : extendSpace (G.scalarExt_extends L) (G.FirstExtq q) =
      (G.extendField L).FirstExtq q := G.extendExt_degree L q
  rw [he]


theorem bar_piece_base (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] (q : ℕ) :
    Untwist.sub (extendSpace (G.scalarBarH_extends L) (G.Hq q)) =
      Untwist.sub ((G.extendField L).Hq q) := by
  have he : extendSpace (G.scalarBarH_extends L) (G.Hq q) =
      (G.extendField L).Hq q := G.extendBarH_degree L q
  rw [he]


theorem tate_piece_base (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] (q : ℕ) :
    Untwist.sub (extendSpace (G.scalarT_extends L) (ABReview.tatePiece red q)) =
      ABDegree.tatePiece (red.extendField L) q := by
  have he : extendSpace (G.scalarT_extends L) (ABReview.tatePiece red q) =
      ABReview.tatePiece (red.extendField L) q := extend_tatePiece red L q
  rw [he]
  exact Submodule.ext fun x => Iff.rfl

include hs

theorem ext_degree (q : ℕ) :
    Refined d (derived red.smooth).rep (G.FirstExtq q)
      (fun m => G.FirstExtq q ⊓ (CohomologyHeight.H red).space m) (targetCount d q) := by
  exact cut_descent (extGeo red L) red hs G.extAction (G.scalarExt_coaction L) rfl
    (ext_known (red.extendField L) d q) (ext_piece_base (G := G) L q)


theorem bar_degree (q : ℕ) :
    Refined d (bar red.smooth).rep (G.Hq q)
      (fun m => G.Hq q ⊓ (CohomologyHeight.BarH red).space m) (targetCount d q) := by
  exact cut_descent (barGeo red L) red hs G.cupAction (G.scalarBarH_coaction L) rfl
    (bar_known (red.extendField L) d q) (bar_piece_base (G := G) L q)


theorem tate_degree (q : ℕ) :
    Refined d (tate red.smooth).rep (ABReview.tatePiece red q)
      (fun m => ABReview.tatePiece red q ⊓ (CohomologyHeight.T red).space m) (targetCount d q) := by
  exact cut_descent (tateGeo red L) red hs G.tateAction (G.scalarT_coaction L) rfl
    (tate_known (red.extendField L) d q) (tate_piece_base red L q)

end
end PhaseTwo.GroundFiltration
