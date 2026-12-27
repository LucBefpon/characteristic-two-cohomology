import PhaseTwo.ManuscriptGorensteinDerived
import PhaseTwo.ManuscriptOrbitExtension
import PhaseTwo.ManuscriptEarlyProjectiveDescent

/-!
# Gorenstein descent in Corollary 10.2

Use the finite projective map and its explicit retraction for the central isogeny.
The preceding comparison identifies the orbit for the derived subgroup.
-/
namespace PhaseTwo.ManuscriptGorenstein
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
open _root_.PhaseTwo.Manuscript.Cartan CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open _root_.PhaseTwo.DerivedCover CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.ManuscriptIdeal

open _root_.PhaseTwo.Derived _root_.PhaseTwo.Manuscript.Descent
variable {H : AffineGroup K B} {π : H.Hom G}

theorem through_cover [Algebra.FiniteType K B] (red : G.Reductive)
    (hp : _root_.commutator (G.Point K) = ⊤) (hπ : SchemeCover π)
    (x : Null G) : Gorenstein (orbit_normal red x) := by
  let rh := hπ.reductive
  obtain ⟨z,hz,hp'⟩ := lift_point rh hπ.isogeny _ (expPoint red x).property
  obtain ⟨y,hy⟩ := (expEquiv rh).surjective ⟨z,hz⟩
  have he : π.point (expPoint rh y).val = (expPoint red x).val :=
    (congrArg (fun v : {t : H.Point K // t ^ 2 = 1} => π.point v.val) hy).trans hp'
  obtain ⟨f,_,_,hpj,p,hf⟩ := ManuscriptOrbit.Translation.extension red rh hπ.isogeny x y he
  let := f.toAlgebra
  let := orbit_normal_finite red x
  let := Algebra.FiniteType.isNoetherianRing K (orbit_normal red x)
  have hs := semisimple_of_perfect rh (isogeny_perfect rh hπ.isogeny hp)
  have hu : p 1 = 1 := by simpa only [map_one] using hf 1
  exact gorenstein_of_split_projective p hu (simply_connected hs hπ.simply y)

theorem normalizations (red : G.Reductive) (x : Null G) :
    Gorenstein (orbit_normal red x) := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  let := kernelChars_finite (root_structure K G red F d).1.support
  obtain ⟨B,_,_,_,H,π,hπ,_⟩ := exists_based red d
  exact by_derived red x (through_cover (derived_reductive red) (hull_perfect red) hπ)

end
end PhaseTwo.ManuscriptGorenstein
