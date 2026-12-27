import PhaseTwo.ManuscriptPicardIndependent
import PhaseTwo.ManuscriptPicardRank
import PhaseTwo.ManuscriptPicardSemiInvariant
import PhaseTwo.ManuscriptOrbitPairs
import PhaseTwo.ManuscriptOrbitTranslationTorsor
import PhaseTwo.ABDimensionIntegral

/-!
# Dimension and full rank of the translated orbit determinant
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Cartier Module
open _root_.PhaseTwo.OrbitFieldGradedLocal

namespace Toral
open _root_.PhaseTwo.ManuscriptPicard.Label
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

variable (m : Mark red redY π x y F w)

theorem krull : ringKrullDim (orbit_normal red x) = ↑(p_w m.data w + r_w w) := by
  have ht := normalized_torsor red redY m.isogeny m.data m.label m.square m.isOpen
    m.conjugate m.related
  have hc := (ManuscriptOrbit.dimension_of_pair redY m.data m.label m.square y m.conjugate).2.1
  rw [open_omega_empty redY m.data m.square m.label m.isOpen,Finset.card_empty,add_zero] at hc
  have hu := group_normalization redY y
  exact (ABDimension.finite_dimension (inclusion red redY π x y m.related).toRingHom
    (inclusion_injective red redY m.isogeny x y m.related) ht.finite).symm.trans
      ((ABDimension.finite_dimension (group_inclusion redY y).toRingHom
        hu.injective hu.finite).trans hc)

theorem tangent_dim (g : A →ₐ[K] K) :
    finrank K (tangentSpace (g.comp (morphism red π x))) = p_w m.data w + r_w w := by
  have h := (dimension red π x g).symm.trans (krull m)
  exact_mod_cast h

variable {q : m.data.RootGroups}

theorem total_rank (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (ho : OpenAt F (expPoint redY y).val) (hq : q.RootSpaces) :
    Fintype.card (Index m) = p_w m.data w + r_w w := by
  let := orbit_normal_finite red x
  refine le_antisymm ((lower_bound (laws m q) (independent m hn ho hq)).trans_eq
    (tangent_dim m Y.ε)) ?_
  change p_w m.data w + r_w w ≤ Fintype.card
    (Positive m.data w ⊕ Fin (finrank ℤ (lattice m.data (morphism red π x))))
  rw [Fintype.card_sum,count hq.support.signed,Fintype.card_fin]
  exact Nat.add_le_add_left (rank m hn) _

theorem determinant (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (ho : OpenAt F (expPoint redY y).val) (hq : q.RootSpaces) :
    Frame (morphism red π x) (volume (fields m q)) := by
  apply volume_frame (laws m q) (stable red π x) (independent m hn ho hq)
  intro g
  exact (tangent_dim m g).trans (total_rank m hn ho hq).symm

end Toral
end PhaseTwo.ManuscriptPicard
