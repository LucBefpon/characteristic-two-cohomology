import PhaseTwo.ManuscriptOrbitTranslationImage
import PhaseTwo.MultiplicityOrigins
import CharTwo.DegreeClosure

/-!
# The range and quotient presentations of the ordinary orbit ring

We compare the range of the conjugation pullback to the quotient used
throughout the manuscript. This also identifies normality with equality
inside the group algebra of functions.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open _root_.PhaseTwo.Multiplicity
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (redY : Y.Reductive) (y : Null Y)

theorem ordinary_restrict (a : A) :
    (group_inclusion redY y (groupProjection redY y a)).val = fromOrbit redY y a :=
  pulled redY y (Inversion.restrict Y.σ a)

theorem ordinary_image (a : GroupCoord redY y) :
    (group_inclusion redY y a).val ∈ ordinary redY y := by
  obtain ⟨a,rfl⟩ := groupProjection_surj redY y a
  exact ⟨a,(ordinary_restrict redY y a).symm⟩

def identify : GroupCoord redY y ≃ₐ[K] ordinary redY y :=
  let i := ((orbit_normal redY y).val.comp (group_inclusion redY y)).codRestrict
    (ordinary redY y) (ordinary_image redY y)
  AlgEquiv.ofBijective i ⟨fun _ _ he => (group_normalization redY y).injective
    (Subtype.ext (congrArg (ordinary redY y).val he)),by
      rintro ⟨a,b,hb⟩
      exact ⟨groupProjection redY y b,Subtype.ext ((ordinary_restrict redY y b).trans hb)⟩⟩

theorem identify_restrict (a : A) :
    identify redY y (groupProjection redY y a) = (fromOrbit redY y).rangeRestrict a :=
  Subtype.ext (ordinary_restrict redY y a)

theorem normal_iff : IsIntegrallyClosed (GroupCoord redY y) ↔
    orbit_normal redY y ≤ ordinary redY y := by
  have hn := group_normalization redY y
  let := hn.domain
  let := hn.target
  let := hn.normal
  have he : Function.Surjective (group_inclusion redY y) ↔
      IsIntegrallyClosed (GroupCoord redY y) :=
    (Degree.surjective_iff _ hn.injective hn.squares).trans
      (and_iff_right ((Degree.degree_one_iff _ hn.injective).mpr hn.birational))
  rw [← he]
  constructor
  · intro h a ha
    obtain ⟨b,hb⟩ := h ⟨a,ha⟩
    exact (show (group_inclusion redY y b).val = a from congrArg Subtype.val hb) ▸
      ordinary_image redY y b
  intro h a
  obtain ⟨b,hb⟩ := h a.property
  exact ⟨groupProjection redY y b,Subtype.ext ((ordinary_restrict redY y b).trans hb)⟩

def origin : ordinary redY y →ₐ[K] K :=
  (group_origin redY y).choose.comp (identify redY y).symm.toAlgHom

theorem origin_eval (a : A) : origin redY y ((fromOrbit redY y).rangeRestrict a) = Y.ε a := by
  rw [origin,← identify_restrict,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (group_origin redY y).choose_spec.1 a

theorem origin_value :
    value Y (fromOrbit redY y).rangeRestrict (origin redY y) = 1 :=
  Point.ext (AlgHom.ext fun a => origin_eval redY y a)

end PhaseTwo.ManuscriptOrbit.Translation
