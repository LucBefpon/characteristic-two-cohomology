import PhaseTwo.ManuscriptLateMixedResidue
import PhaseTwo.ManuscriptLateSpinSource

/-! # Corollary 12.5, the Pfaffian bases of the Spin covers -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.Vertex CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint.Orbit PhaseTwo.Orbit
open CharTwo.Extension.Integration CharTwo.ExtensionA204.ConcreteExamples
open PhaseTwo.Clauses CharTwo.FamilyFields
attribute [local instance] Sp.finite
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem invariants (red : G.Reductive) (x : Null G) :
    Stable K (groupAction red x).firstInvariants := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨J,⟨hj,_,hf⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.height
  let : IsDomain (Untwist K (groupAction red x).firstInvariants) := hf.ring.domain
  let H := restriction_face_transfer red u v (groupU_equiv red x)
    (lift_group red d x) hj (hf.survives u)
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hj.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact residue H (faceHeightGrading d J) (faceHeight_connected d J red)
    (cartanFace_height_residuePairing d J red hj)

theorem pfaffian (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) (alt : Bool) :
    Stable K (SO.Locus K n r alt) := by
  unfold SO.Locus
  rw [SO.rank_ideal]
  obtain ⟨x,⟨e⟩⟩ := Sp.invariant_model K n r alt
  exact Stable.of_iso e (invariants (Sp.reductive K n) x)

theorem double (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) (alt : Bool) :
    Stable K (Spin.Cover K n r alt) := by
  let := Spin.locus_domain (K := K) (n := n) (r := r) (alt := alt)
  let q := Spin.parameter K n r alt
  exact (pfaffian K n r alt).up (Spin.basis q) _ (Spin.perfect q)

end
end PhaseTwo.ManuscriptLate.Mixed
