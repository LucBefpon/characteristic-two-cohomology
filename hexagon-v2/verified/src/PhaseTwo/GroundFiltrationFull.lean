import PhaseTwo.GroundFiltrationCohomology
import PhaseTwo.GroundFiltrationLevi
import PhaseTwo.GroundFiltrationSource

/-! # Exhaustive filtrations for the cohomology algebras and the Levi restriction kernels -/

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
variable [IsAlgClosed L]


section Ordinary
variable {F : (G.extendField L).Flag} (d : F.Data)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist} (hs : Matches F σ)
include hs

theorem ext_good : Through d (derived red.smooth).rep ⊤ G.FirstExtq :=
  collect (extSum G) (ext_degree red d hs)

theorem bar_good : Through d (bar red.smooth).rep ⊤ G.Hq :=
  collect (barSum G) (bar_degree red d hs)

theorem tate_good : Through d (tate red.smooth).rep ⊤ (ABReview.tatePiece red) :=
  collect (tateSum red) (tate_degree red d hs)

end Ordinary

section Levi
variable {F : (H.extendField L).Flag} (d : F.Data)
    {σ : (splitTorus K F.rank).Hom H.frobeniusTwist}
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (hs : Matches F σ)
include hι hs redH

theorem ext_source_good :
    Through d ((derived red.smooth).alongHom ι.frobeniusTwist).rep ⊤ G.FirstExtq :=
  collect (extSum G) (ext_source redH ι red d hι hs)

theorem ext_kernel_good :
    Through d ((derived red.smooth).alongHom ι.frobeniusTwist).rep
      (LinearMap.ker ι.pullExt.toLinearMap) (extKernel ι) :=
  collect (extKernelSum ι) (ext_kernel redH ι red d hι hs)

theorem bar_source_good :
    Through d ((bar red.smooth).alongHom ι.frobeniusTwist).rep ⊤ G.Hq :=
  collect (barSum G) (bar_source redH ι red d hι hs)

theorem bar_kernel_good :
    Through d ((bar red.smooth).alongHom ι.frobeniusTwist).rep
      (LinearMap.ker ι.pullH.toLinearMap) (barKernel ι) :=
  collect (barKernelSum ι) (bar_kernel redH ι red d hι hs)

theorem tate_source_good :
    Through d ((tate red.smooth).alongHom ι.frobeniusTwist).rep ⊤ (ABReview.tatePiece red) :=
  collect (tateSum red) (tate_source redH ι red d hι hs)

theorem tate_kernel_good :
    Through d ((tate red.smooth).alongHom ι.frobeniusTwist).rep
      (LinearMap.ker ι.pullT.toLinearMap) (tateKernel ι red) :=
  collect (tateKernelSum ι red redH hι) (tate_kernel redH ι red d hι hs)

end Levi
end
end PhaseTwo.GroundFiltration
