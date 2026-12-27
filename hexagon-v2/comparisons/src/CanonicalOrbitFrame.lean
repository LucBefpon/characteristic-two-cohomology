import CanonicalOrbitAction
import CanonicalOrbitSymbol
import PhaseTwo.ManuscriptOrbitSmoothLocal

/-!
# Top multiderivations on the open Lie orbit

The affine group maps densely to the normalization, and all the resulting
rational points have tangent dimension equal to the Krull dimension.
A nonzero invariant top multiderivation therefore gives a frame there.
A regular ratio upstairs descends by cancellation in the stationary ring.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.TheoremD
open CharTwo.AstraSprint.Lines (Null)
open CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Extension
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptVolume
open _root_.PhaseTwo.OrbitFieldStabilizer
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (x : Null G)

open _root_.PhaseTwo.ManuscriptPicard (Along poly)
open _root_.PhaseTwo.OrbitFieldGradedLocal CharTwo.AffineGroup.OrbitRank

theorem finite_type : Algebra.FiniteType K (S red x) := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  rw [← RingHom.finiteType_algebraMap,← (inj red x).comp_algebraMap]
  exact (normal red x).finite.finiteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem translated_value (g u : G.Point K) (z : S red x) :
    u.eval ((ringAction red x).act g z).val = (g⁻¹*u).eval z.val := by
  unfold ringAction modelAction
  rw [stationary_act,← G.regular_apply,G.regular_left,G.regular_apply]

theorem smooth_point (u : G.Point K) : ringKrullDim (S red x) =
    Module.finrank K (tangentSpace (u.eval.comp (S red x).val)) := by
  let := finite_type red x
  let := (normal red x).target
  have sep := G.separating_of_smooth red.smooth
  apply (PhaseTwo.ManuscriptOrbit.Smooth.regular_iff _).mp
  apply regular_dense sep (ringAction red x)
  intro a b he
  apply Subtype.ext
  apply sep
  intro v
  have h (z : S red x) :
      (v*u⁻¹).eval ((ringAction red x).orbitAt (u.eval.comp (S red x).val) z) = v.eval z.val := by
    rw [orbitAt_eval]
    change u.eval (((ringAction red x).act _ z).val) = _
    rw [translated_value,inv_inv,inv_mul_cancel_right]
  rw [← h,← h,he]

theorem seen {z : S red x} (hz : z ≠ 0) : ∃ u : G.Point K, u.eval z.val ≠ 0 := by
  by_contra! h
  apply hz
  apply Subtype.ext
  apply G.separating_of_smooth red.smooth
  intro u
  exact (h u).trans (map_zero u.eval).symm

theorem saturated {a : A} {b : S red x} (hb : b.val ≠ 0) (hab : a*b.val ∈ S red x) :
    a ∈ S red x := by
  let := red.domain
  constructor
  · intro g hg
    have he := hab.1 g hg
    rw [map_mul,b.property.1 g hg] at he
    exact mul_right_cancel₀ hb he
  intro v hv
  have he := hab.2 v hv
  rw [Cartier.field_product,b.property.2 v hv,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left hb

variable {D : ℕ} {J : poly K (Fin D) (S red x)}

theorem open_frame (hd : ringKrullDim (S red x) = ↑D)
    (hn : ∃ s, J.val s ≠ 0)
    (hg : ∀ (g : G.Point K) s, J.val ((ringAction red x).act g ∘ s) =
      (ringAction red x).act g (J.val s)) :
    PhaseTwo.ManuscriptPicard.Frame (S red x).val (fun s => (J.val s).val) := by
  have hj : PhaseTwo.ManuscriptVolume.Jacobian K J.val := J.property
  refine ⟨?_,fun q => ?_,fun q => ?_⟩
  · constructor
    · intro s i a b
      rw [hj.add]
      rfl
    · intro s i a b
      rw [hj.mul]
      rfl
    · intro s i a
      rw [hj.constant]
      rfl
    intro s i k he
    rw [hj.repeat' _ _ _ he]
    rfl
  · rw [Fintype.card_fin]
    exact_mod_cast (smooth_point red x (⟨q⟩ : G.Point K)).symm.trans hd
  obtain ⟨s,hs⟩ := hn
  obtain ⟨v,hv⟩ := seen red x hs
  let u : G.Point K := ⟨q⟩
  refine ⟨(ringAction red x).act (u*v⁻¹) ∘ s,?_⟩
  change u.eval (J.val _).val ≠ 0
  rw [hg,translated_value,mul_inv_rev,inv_inv,inv_mul_cancel_right]
  exact hv

theorem spans_poly (h : PhaseTwo.ManuscriptPicard.Frame (S red x).val
    (fun s => (J.val s).val)) : Function.Bijective (fun a : S red x => a • J) := by
  let := red.domain
  let := finite_type red x
  obtain ⟨s,hs⟩ := h.somewhere
  constructor
  · intro a b hab
    apply Subtype.ext
    apply mul_right_cancel₀ hs
    exact congrArg Subtype.val (congrFun (congrArg Subtype.val hab) s)
  intro W
  obtain ⟨a,ha⟩ := h.ratio W
  have hm : a * (J.val s).val ∈ S red x := by
    rw [← ha]
    exact (W.val s).property
  refine ⟨⟨a,saturated red x (b := J.val s) hs hm⟩,?_⟩
  exact Subtype.ext (funext fun t => Subtype.ext (ha t).symm)

#print axioms CanonicalOrbit.open_frame
#print axioms CanonicalOrbit.spans_poly

end
end CanonicalOrbit
