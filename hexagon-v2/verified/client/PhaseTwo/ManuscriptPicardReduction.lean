import PhaseTwo.ManuscriptPicardGeometricCover
import PhaseTwo.FrobeniusActionTower

/-!
# From reductivity and a central isogeny onto the derived subgroup

The existing geometric group theory gives all the structural inputs for
the Picard descent proof in characteristic two, over any base field.
-/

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

open _root_.PhaseTwo.Rep _root_.PhaseTwo.Derived _root_.PhaseTwo.DerivedCover

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem center_torus [IsAlgClosed K] (red : G.Reductive) : CenterInTorus G := by
  obtain ⟨F⟩ := flag_existence K G red
  refine ⟨F.rank,F.T,fun R _ _ x hx => ?_⟩
  rw [← Torus.splitMap_range]
  exact centralizer_torus red F.maximal (fun _ => (Subgroup.mem_center_iff.mp hx _).symm)

omit [Algebra.FiniteType K B] in
theorem image_torus [IsAlgClosed K] (red : G.Reductive)
    (h : (π.point (R := K)).range = _root_.commutator (G.Point K)) : DerivedImage π := by
  obtain ⟨F⟩ := flag_existence K G red
  refine ⟨h,center_generate red,F.rank,F.T,?_⟩
  exact fun _ hx => fixed_maximal red F.maximal (fun _ => (Subgroup.mem_center_iff.mp hx _).symm)

theorem commutator_image (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (red : G.Reductive)
    {ρ : H.Hom (Commutator.group red)} (hρ : CentralIsogeny ρ) :
    DerivedImage (((Commutator.incl red).comp ρ).scalarExtension L) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  obtain ⟨e,he⟩ := Commutator.geometric L red
  have hs := ((centralIsogeny_extension_iff L ρ).mpr hρ).point_surjective
  rw [FrobeniusAction.scalar_comp]
  apply image_torus (red.extendField L)
  rw [←derived_range (red.extendField L),←he]
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := (Commutator.iso_points e L).surjective ((ρ.scalarExtension L).point y)
    exact ⟨z,congrArg ((Commutator.incl red).scalarExtension L).point hz⟩
  rintro ⟨z,rfl⟩
  obtain ⟨y,hy⟩ := hs (e.hom.point z)
  exact ⟨y,congrArg ((Commutator.incl red).scalarExtension L).point hy⟩

theorem reductive_cover (red : G.Reductive) (redH : H.Reductive)
    {ρ : H.Hom (Commutator.group red)} (hρ : CentralIsogeny ρ) :
    GeometricCover ((Commutator.incl red).comp ρ) := by
  have hf : ρ.pull.toRingHom.Finite := hρ.finite
  refine ⟨⟨redH.smooth,redH.connected⟩,⟨red.smooth,red.connected⟩,?_,?_,?_,?_⟩
  · exact hf.comp (RingHom.Finite.of_surjective (Commutator.incl red).pull.toRingHom
      (Commutator.closed red))
  · intro R _ _ z hz
    apply hρ.central R
    apply (Commutator.closed red).injective
    rw [map_one]
    exact hz
  · intro L _ _ _
    let := charP_of_injective_algebraMap (algebraMap K L).injective 2
    exact center_torus (redH.extendField L)
  exact fun L _ _ _ => commutator_image L red hρ

theorem formula_two [FiniteDimensional K E] [IsGalois K E] [IsAlgClosed L] (red : G.Reductive)
    {ρ : H.Hom (Commutator.group red)} (hρ : SchemeCover ρ)
    (d : SplitRegular 2 H E L) (hf : CharacterRank (H.extendField L)) :
    ((reductive_cover red hρ.reductive hρ.isogeny).cover 2).Formula 2 :=
  (reductive_cover red hρ.reductive hρ.isogeny).formula d hf

end PhaseTwo.ManuscriptPicard.Unipotent
