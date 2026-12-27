import PhaseTwo.ManuscriptPicardCommutator
import CharTwo.LocalLeviTangent
import CharTwo.CentralRoots

/-!
# Root directions detected by commutator coordinates

Torus directions depend only on restriction to the torus. A linear
combination of ordinary Lie derivatives that agrees there must therefore
map to a torus-fixed vector after applying the orbit differential.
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

def derivative (v : Y.lie) (f : R →ₐ[K] A) := (Cartier.field Y v).comp f.toLinearMap

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem derivative_law (sep : Y.separating) (v : Y.lie) (f : R →ₐ[K] A) :
    Operator Y f (derivative v f) := by
  constructor
  · intro a b
    change Cartier.field Y v (f (a*b)) = _
    rw [map_mul,Cartier.field_product]
    rfl
  intro g a b he
  change Cartier.field Y v (f b) = _
  rw [he,Cartier.commute sep]
  rfl

def ambient (red : G.Reductive) (x : Null G) (c : C) : orbit_normal red x :=
  ⟨translated red x c,fromOrbit_mem red x _⟩

theorem ambient_eval (he : π.point (expPoint redY y).val = (expPoint red x).val)
    (c : C) : morphism red π x (ambient red x c) = translated redY y (π.pull c) := by
  apply Y.separating_of_smooth redY.smooth
  intro g
  change (π.point g).eval (translated red x c) = _
  rw [translated_eval,translated_eval,← Hom.point_eval,commutatorPoint,commutatorPoint,
    conjugated,conjugated,map_mul,map_mul,map_mul,map_inv,map_inv,point_base,he]

theorem ambient_first (he : π.point (expPoint redY y).val = (expPoint red x).val)
    (v : Y.lie) (c : C) :
    Y.ε (derivative v (morphism red π x) (ambient red x c)) =
      (π.tangent (v + localAd (expPoint redY y).val v)).val.lin c := by
  change Y.ε (Cartier.field Y v (morphism red π x (ambient red x c))) = _
  rw [ambient_eval he,Cartier.field_counit (Y.separating_of_smooth redY.smooth),
    translated_first,Hom.tangent_apply]

theorem ambient_conjugate (he : π.point (expPoint redY y).val = (expPoint red x).val)
    (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (t u : TorusPoints K F.rank) (c : C) :
    (F.T.τ u).eval (morphism red π x (ambient red x ((AffineGroup.conjugate (π.point (F.T.τ t))⁻¹).pull c))) =
      (F.T.τ u).eval (morphism red π x (ambient red x c)) := by
  rw [ambient_eval he,ambient_eval he,translated_eval,translated_eval,
    torus_commute hn (expPoint redY y).property,← Hom.point_eval,← Hom.point_eval,
    ← Hom.point_eval,conjugate_at,inv_inv]
  congr 2
  have ht (z : TorusPoints K F.rank) :
      Commute (π.point (F.T.τ t)) (π.point (F.T.τ z)) :=
    ((Commute.all t z).map F.T.τ).map π.point
  rw [(ht _).eq,mul_inv_cancel_right]

omit [Algebra.FiniteType K C] in
theorem central_projection (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (d : F.Data) (v : Y.lie)
    (h : ∀ t, localAd (π.point (F.T.τ t)) (π.tangent v) = π.tangent v)
    (b : F.P) (hb : b ≠ 0) : d.weightProj b v = 0 := by
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hb
  have ht' (u : Y.lie) (hu : localAd (F.T.τ t) (d.weightProj b u) = d.weightProj b u) :
      d.weightProj b u = 0 := by
    by_contra hz
    apply ht
    rw [character_zero]
    rw [d.weightProj_weight b u] at hu
    exact Units.ext (smul_left_injective K hz (hu.trans (one_smul K _).symm))
  have hk : π.tangent (localAd (F.T.τ t) v - v) = 0 := by
    rw [map_sub,← Hom.tangent_localAd redY.smooth,h,sub_self]
  have he := hπ.tangent_ker_localAd hk (F.T.τ t)
  have hz := ht' _ ((d.weightProj_torus b _ t).symm.trans (congrArg (d.weightProj b) he))
  rw [map_sub,sub_eq_zero,d.weightProj_torus] at hz
  exact ht' _ hz

end Toral
end PhaseTwo.ManuscriptPicard
