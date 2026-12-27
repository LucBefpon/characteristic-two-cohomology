import PhaseTwo.ManuscriptPicardCenter
import PhaseTwo.DerivedCoverCenterScalar

/-! # The geometric structure used in the arbitrary-characteristic Picard formula -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L E A B C R T : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

structure GeometricCover (π : H.Hom G) : Prop where
  source : SmoothConnected H
  target : SmoothConnected G
  finite : π.pull.toRingHom.Finite
  central : ∀ (T : Type) [CommRing T] [Algebra K T] (z : H.Point T),
    π.point z = 1 → z ∈ Subgroup.center (H.Point T)
  center : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L], CenterInTorus (H.extendField L)
  image : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L], DerivedImage (π.scalarExtension L)

namespace GeometricCover

theorem diagonal (h : GeometricCover π) (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    Diagonal ((kernel π).scheme.extendField L) := by
  let U := kernel π
  let : Module.Finite K U.Coord := Rep.isoKernel_finite h.finite
  let := Module.Finite.base_change K L U.Coord
  apply diagonal_center (h.center L) (ABReview.closed_scalar L U.immersion)
  let R := L ⊗[K] U.Coord
  let x := (U.scheme.extendField L).generic
  have hc : H.restrictPoint L R ((U.incl.scalarExtension L).point x) ∈
      Subgroup.center (H.Point R) := by
    rw [Hom.scalarExtension_point]
    apply h.central R
    change U.incl.point _ ∈ (π.point (R := R)).ker
    rw [← DerivedCover.SchemeKernel.range π R]
    exact ⟨_,rfl⟩
  simpa only [MulEquiv.symm_apply_apply] using
    DerivedCover.SchemeCenter.image_center (H.restrictPoint L R).symm hc

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem cover (p : ℕ) [Fact p.Prime] [CharP K p] (h : GeometricCover π) : Cover π := by
  refine ⟨h.finite,h.central,h.diagonal,?_⟩
  intro L _ _ _ x hx
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (h.target.extend L).domain p
  obtain ⟨y,hy⟩ := (h.image L).image (extension_finite L h.finite) _ hx
  exact ⟨H.restrictPoint L L y,by rw [← Hom.scalarExtension_point,hy,MulEquiv.apply_symm_apply]⟩

omit [Algebra.FiniteType K A] in
theorem perfect (p : ℕ) [Fact p.Prime] [CharP K p] (h : GeometricCover π)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    _root_.commutator (H.Point L) = ⊤ := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (h.source.extend L).domain p
  let ρ := π.scalarExtension L
  let f := ρ.point (R := L)
  have he : f.rangeRestrict.ker = f.ker := by
    ext x
    exact ⟨fun hx => congrArg Subtype.val (show f.rangeRestrict x = 1 from hx),
      fun hx => Subtype.ext hx⟩
  have hf : Finite f.rangeRestrict.ker := by
    rw [he]
    let : Module.Finite L (kernel ρ).Coord := Rep.isoKernel_finite (extension_finite L h.finite)
    let := DerivedCover.finite_scheme_points (kernel ρ).scheme
    rw [show f = _ from rfl,← DerivedCover.SchemeKernel.range ρ L]
    exact Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  let e := H.restrictPoint L L
  exact DerivedCover.perfect_quotient e.toMonoidHom e.surjective
    (FlagImage.perfect_finite f.rangeRestrict f.rangeRestrict_surjective hf
      (h.image L).perfect ((h.source.extend L).connected L))

theorem formula [Fact p.Prime] [CharP K p] [FiniteDimensional K E] [IsGalois K E] [IsAlgClosed L]
    (h : GeometricCover π) (d : SplitRegular p H E L) (hf : CharacterRank (H.extendField L)) :
    (h.cover p).Formula p :=
  (h.cover p).formula_perfect h.source d (h.perfect p L) hf

end GeometricCover

end PhaseTwo.ManuscriptPicard.Unipotent
