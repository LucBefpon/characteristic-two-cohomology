import PhaseTwo.ManuscriptPicardRestrict
import PhaseTwo.ManuscriptOrbitLieMinus
import PhaseTwo.ChartVelocity

/-!
# The commutator with an open normalizer

Translating the orbit map back to the identity isolates the torus
and differentiates to the sum of the identity and the adjoint action.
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

def commutatorPoint (n : Y.Point K) (g : Y.Point R) := conjugated n g * (base R n)⁻¹

def translated (redY : Y.Reductive) (y : Null Y) (c : A) :=
  fromOrbit redY y (Y.rightPull (expPoint redY y).val⁻¹ c)

theorem translated_eval (redY : Y.Reductive) (y : Null Y) (c : A) (g : Y.Point R) :
    g.eval (translated redY y c) = (commutatorPoint (expPoint redY y).val g).eval c := by
  rw [translated,fromOrbit_eval]
  change (Point.extend (conjugated (expPoint redY y).val g).eval
    (Y.generic * base A (expPoint redY y).val⁻¹)).eval c = _
  rw [map_mul,extend_base,base_inv]
  rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem torus_commute (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (t : TorusPoints K F.rank) :
    commutatorPoint n (F.T.τ t) = F.T.τ (t * (torusAct w.toLinearMap t)⁻¹) := by
  have he := congrArg Inv.inv (implements_torusAct hn t)
  rw [mul_inv_rev,mul_inv_rev,inv_inv,(Chart.invol_iff _).mp hi] at he
  change F.T.τ t * n * (F.T.τ t)⁻¹ * n⁻¹ = _
  rw [(Chart.invol_iff _).mp hi,mul_assoc,mul_assoc,he,map_mul,map_inv]

theorem translated_torus (redY : Y.Reductive) (y : Null Y)
    (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (b : F.P) (t : TorusPoints K F.rank) :
    (F.T.τ t).eval (translated redY y (F.T.charLift b)) =
      (character (b - w b) t : K) := by
  rw [translated_eval,torus_commute hn (expPoint redY y).property,F.T.charLift_eval,
    character_mul,character_inv,character_torusAct,sub_eq_add_neg,character_add,character_neg]
  rfl

open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem commute_step (n : Y.Point K) (v : Y.lie) :
    commutatorPoint n (step v) = step (v + localAd n v) := by
  have hv : -v = v := neg_eq_of_add_eq_zero_right (CharTwo.twice K v)
  rw [commutatorPoint,conjugated,← step_neg,hv,step_add,step_ad,mul_assoc,mul_assoc,mul_assoc]

theorem translated_first (redY : Y.Reductive) (y : Null Y) (v : Y.lie) (a : A) :
    v.val.lin (translated redY y a) = (v + localAd (expPoint redY y).val v).val.lin a := by
  have ht := translated_eval redY y a (step v)
  rw [commute_step] at ht
  rw [← dual_slope,← dual_slope]
  exact congrArg (vel K) ht

end Toral
end PhaseTwo.ManuscriptPicard
