import PhaseTwo.GroundFiltrationAlong
import PhaseTwo.HeightKernelJointGood

/-! # The relative Frobenius actions and the original homogeneous kernels -/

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


def extGeo (L : Type) [Field L] [Algebra K L] [CharP L 2] :
    Geometric (derived (G := G) red.smooth) (G.extendField L).extAction (G.scalarExt L) :=
  geometric red.smooth (G.scalarExt_extends L) (derived_change L red.smooth)
    (derived_factor (G := G.extendField L) (red.extendField L).smooth)

abbrev extKernel (q : ℕ) := G.FirstExtq q ⊓ LinearMap.ker ι.pullExt.toLinearMap

theorem extKernel_base (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] (q : ℕ) :
    Untwist.sub (extendSpace (G.scalarExt_extends L) (extKernel ι q)) =
      extDegreeKernel (ι.scalarExtension L) q := by
  have he : extendSpace (G.scalarExt_extends L) (G.FirstExtq q) =
      (G.extendField L).FirstExtq q := G.extendExt_degree L q
  rw [extKernel,extend_inter,he,extend_kernel
    (G.scalarExt_extends L) (H.scalarExt_extends L) (ι.scalarExt_natural L)]
  exact Submodule.ext fun x => Iff.rfl


def barGeo (L : Type) [Field L] [Algebra K L] [CharP L 2] :
    Geometric (bar (G := G) red.smooth) (G.extendField L).cupAction (G.scalarBarH L) :=
  geometric red.smooth (G.scalarBarH_extends L) (bar_change L red.smooth)
    (bar_factor (G := G.extendField L) (red.extendField L).smooth)

abbrev barKernel (q : ℕ) := G.Hq q ⊓ LinearMap.ker ι.pullH.toLinearMap

theorem barKernel_base (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] (q : ℕ) :
    Untwist.sub (extendSpace (G.scalarBarH_extends L) (barKernel ι q)) =
      barDegreeKernel (ι.scalarExtension L) q := by
  have he : extendSpace (G.scalarBarH_extends L) (G.Hq q) =
      (G.extendField L).Hq q := G.extendBarH_degree L q
  rw [barKernel,extend_inter,he,extend_kernel
    (G.scalarBarH_extends L) (H.scalarBarH_extends L) (ι.scalarBarH_natural L)]
  exact Submodule.ext fun x => Iff.rfl


def tateGeo (L : Type) [Field L] [Algebra K L] [CharP L 2] :
    Geometric (tate (G := G) red.smooth) (G.extendField L).tateAction (G.scalarT L) :=
  geometric red.smooth (G.scalarT_extends L) (tate_change L red.smooth)
    (tate_factor (G := G.extendField L) (red.extendField L).smooth)

abbrev tateKernel (q : ℕ) := ABReview.tatePiece red q ⊓ LinearMap.ker ι.pullT.toLinearMap

omit [Algebra.FiniteType K B] in
theorem tateKernel_base (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] (q : ℕ) :
    Untwist.sub (extendSpace (G.scalarT_extends L) (tateKernel ι red q)) =
      tateDegreeKernel (ι.scalarExtension L) (red.extendField L) q := by
  have he : extendSpace (G.scalarT_extends L) (ABReview.tatePiece red q) =
      ABReview.tatePiece (red.extendField L) q := extend_tatePiece red L q
  rw [tateKernel,extend_inter,he,extend_kernel
    (G.scalarT_extends L) (H.scalarT_extends L) (BarFunctor.pullT_scalar ι L)]
  exact Submodule.ext fun x => Iff.rfl

end
end PhaseTwo.GroundFiltration
