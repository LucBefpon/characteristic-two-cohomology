import PhaseTwo.GaloisLayerStable
import PhaseTwo.GroundFiltrationAlong

/-! # The degree and height filtrations on the three restricted source representations -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup CharTwo.Geometric CharTwo.AstraSprint.Levi
open GroundFiltration HeightKernel HeightField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)

def sourceBasis {C : Type} [CommRing C] [Algebra K C] (U : Increasing K C)
    {D : ℕ → Submodule K C} (e : SumData ⊤ D) (hf : ∀ q, Module.Finite K (D q))
    (hz : U.space (-1) = ⊥) : Basis ⊤ D (fun q m => D q ⊓ U.space m) where
  sum := e
  finite := hf
  mono _ _ _ h := inf_le_inf_left _ (U.mono h)
  le _ _ := inf_le_left
  negative _ := by rw [hz,inf_bot_eq]
  exhaustive _ x hx := by
    obtain ⟨m,hm⟩ := U.exhaustive x
    exact ⟨m,hx,hm⟩

def extBasis : Basis ⊤ G.FirstExtq (extPart redH ι) := by
  let L := AlgebraicClosure K
  let F := Classical.choice (flag_existence L _ (redH.extendField L))
  let d := Classical.choice (F.data_exists (redH.extendField L))
  exact sourceBasis (half (height redH (G.extAction.alongHom ι))) (extSum G)
    (ABDimension.finite_degree red)
    (GroundSequence.half_negative (along (extGeo red L) redH ι) redH d (G.extAction.alongHom ι)
      (along_scalar (G.scalarExt_extends L) (G.scalarExt_coaction L) ι))

def barBasis : Basis ⊤ G.Hq (barPart redH ι) := by
  let L := AlgebraicClosure K
  let F := Classical.choice (flag_existence L _ (redH.extendField L))
  let d := Classical.choice (F.data_exists (redH.extendField L))
  exact sourceBasis (half (height redH (G.cupAction.alongHom ι))) (barSum G)
    (ABDimension.bar_finite red)
    (GroundSequence.half_negative (along (barGeo red L) redH ι) redH d (G.cupAction.alongHom ι)
      (along_scalar (G.scalarBarH_extends L) (G.scalarBarH_coaction L) ι))

def tateBasis : Basis ⊤ (ABReview.tatePiece red) (tatePart redH ι red) := by
  let L := AlgebraicClosure K
  let F := Classical.choice (flag_existence L _ (redH.extendField L))
  let d := Classical.choice (F.data_exists (redH.extendField L))
  exact sourceBasis (half (height redH (G.tateAction.alongHom ι))) (tateSum red)
    (ABDimension.tate_finite red)
    (GroundSequence.half_negative (along (tateGeo red L) redH ι) redH d (G.tateAction.alongHom ι)
      (along_scalar (G.scalarT_extends L) (G.scalarT_coaction L) ι))

end PhaseTwo.GaloisLayer
