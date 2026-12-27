import PhaseTwo.ManuscriptLateMixedChange
import PhaseTwo.ManuscriptGorensteinSimple

/-! # Corollary 12.5, the height presentation on ordinary normalizations -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped _root_.Classical TensorProduct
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

open CharTwo.Vertex _root_.PhaseTwo.ManuscriptGorenstein

theorem at_normalizer (hs : Semisimple G) (hc : SimplyConnected G) (d : F.Data)
    (x : Null G) (hn : F.Implements (expPoint hs.reductive x).val w.toLinearMap)
    (ho : OpenAt F (expPoint hs.reductive x).val) (hi : w.symm = w) :
    Stable K (orbit_normal hs.reductive x) := by
  let red := hs.reductive
  have hw : Function.Involutive w := fun a => by
    have he := w.symm_apply_apply a
    rwa [hi] at he
  obtain ⟨J,⟨hj,hL,_⟩,_⟩ := paired_face.{0} red d x
  have he := CReview.anti_eq_faceLattice hj hL (IsConj.refl _) ho hn
  let u := toCut (lines red x hn ho hw he)
  obtain ⟨I⟩ := ABDegree.algebra_sub (orbit_normal_good red x d).choose
  have hδ := delta hs hc hj (w := w) (fun h => CReview.open_action h hj hL (IsConj.refl _) ho hn)
  obtain ⟨hdom,hft,_,_,_⟩ := sections_regular d J _ red hj (index he)
  exact height (u.height red I) (heightGrading d J _) (height_connected d J _ red)
    (height_bounded d J _ red hj (index he) hδ)

theorem simply_connected (hs : Semisimple G) (hc : SimplyConnected G) (x : Null G) :
    Stable K (orbit_normal hs.reductive x) := by
  obtain ⟨F⟩ := flag_existence K G hs.reductive
  obtain ⟨d⟩ := F.data_exists hs.reductive
  obtain ⟨g,ho,w,hn,_,hi,_⟩ := exists_open_pair hs.reductive d x
  exact Stable.of_iso (model_motion hs.reductive x g).equiv
    (at_normalizer hs hc d (tr x g) hn ho hi)

end
end PhaseTwo.ManuscriptLate.Mixed
