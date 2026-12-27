import PhaseTwo.HeightImageCohomology
import CharTwo.CentralInvariants

/-! # The geometric image criterion for all three associated graded restriction maps -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction R} {Y : H.AlgebraAction S} {π : R →ₐ[K] S}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive) (hι : IsLevi ι)

include redH redG hι in
theorem geom_preserves (hπ : Y.Over X ι π) (d : F.Data) (u : P.Data) :
    (u.heightFiltration X).Preserves (d.heightFiltration Y) π :=
  fun m x hx => map_W redH redG hι hπ d u m ⟨x,hx,rfl⟩

include redH redG hι in
theorem geometric_image {d : F.Data} {u : P.Data} (hs : Standard ι e d u)
    (hπ : Y.Over X ι π) (U : u.HeightIso X) (D : d.HeightIso Y)
    (hn : ∀ i : d.Λ, ∀ j : u.Λ, e i.val = j.val → NonzeroAt X j π)
    (z : d.GrW Y) :
    z ∈ (geom_preserves redH redG hι hπ d u).grMap.range ↔ Supported u e (D.equiv z) := by
  let p := geom_preserves redH redG hι hπ d u
  rw [← exact_image redH redG hι.1 hπ U D p hs (fun i _ => hn i) (D.equiv z)]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,congrArg D.equiv hx⟩,fun ⟨x,hx⟩ => ⟨x,D.equiv.injective hx⟩⟩

theorem ext_over (ι : H.Hom G) :
    (H.extUntwist redH.smooth).Over (G.extUntwist redG.smooth) ι (Untwist.extend ι.pullExt) :=
  AlgebraAction.Over.untwist ι.ext_over redH.smooth redG.smooth
    ((H.extAction.frobenius_factor_iff redH.smooth).mpr (H.extAction_frobenius redH.smooth))
    ((G.extAction.frobenius_factor_iff redG.smooth).mpr (G.extAction_frobenius redG.smooth))

theorem tate_over (ι : H.Hom G) :
    (H.tateUntwist redH.smooth).Over (G.tateUntwist redG.smooth) ι (Untwist.extend ι.pullT) :=
  AlgebraAction.Over.untwist ι.tate_over redH.smooth redG.smooth
    (H.tate_factors redH.smooth) (G.tate_factors redG.smooth)

theorem bar_over (ι : H.Hom G) :
    (H.cupUntwist redH.smooth).Over (G.cupUntwist redG.smooth) ι (Untwist.extend ι.pullH) :=
  AlgebraAction.Over.untwist ι.cup_over redH.smooth redG.smooth
    (H.cup_factors redH.smooth) (G.cup_factors redG.smooth)

variable {d : F.Data} {u : P.Data} (hs : Standard ι e d u)
include hs

theorem geometric_Ext (D : d.HeightIso (H.extUntwist redH.smooth))
    (z : d.GrW (H.extUntwist redH.smooth)) :
    z ∈ (geom_preserves redH redG hι (ext_over redH redG ι) d u).grMap.range ↔
      Supported u e (D.equiv z) :=
  geometric_image redH redG hι hs (ext_over redH redG ι) (u.extRows redG) D
    (ext_nonzero redH redG hι hs.torus) z

theorem geometric_T (D : d.HeightIso (H.tateUntwist redH.smooth))
    (z : d.GrW (H.tateUntwist redH.smooth)) :
    z ∈ (geom_preserves redH redG hι (tate_over redH redG ι) d u).grMap.range ↔
      Supported u e (D.equiv z) :=
  geometric_image redH redG hι hs (tate_over redH redG ι) (u.tateRows redG) D
    (tate_nonzero redH redG hs.torus) z

theorem geometric_H (D : d.HeightIso (H.cupUntwist redH.smooth))
    (z : d.GrW (H.cupUntwist redH.smooth)) :
    z ∈ (geom_preserves redH redG hι (bar_over redH redG ι) d u).grMap.range ↔
      Supported u e (D.equiv z) :=
  geometric_image redH redG hι hs (bar_over redH redG ι)
    (CharTwo.theoremB K G redG P u).cohomological.choose D (bar_nonzero redH redG hι hs.torus) z


end
end PhaseTwo.HeightImage
