import PhaseTwo.ManuscriptPicardDirection
import PhaseTwo.ManuscriptPicardMovement

/-!
# A linearly independent family of orbit directions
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

abbrev Index := Positive m.data w ⊕ axes m.data (morphism red π x)

def fields (q : m.data.RootGroups) : Index m → orbit_normal red x →ₗ[K] A :=
  Sum.elim (fun i => derivative (plus q i) (morphism red π x))
    (radial m.data (morphism red π x))

theorem laws (q : m.data.RootGroups) (i : Index m) :
    Operator Y (morphism red π x) (fields m q i) := by
  cases i with
  | inl j => exact derivative_law (Y.separating_of_smooth redY.smooth) _ _
  | inr j => exact radial_law _ _ _

theorem direction_test (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (v : Y.lie) (c : axes m.data (morphism red π x) → K)
    (h : ∀ r, Y.ε (derivative v (morphism red π x) r) +
      (∑ i, c i * Y.ε (radial m.data (morphism red π x) i r)) = 0) :
    ∀ b : F.P, b ≠ 0 →
      m.data.weightProj b (v + localAd (expPoint redY y).val v) = 0 := by
  apply central_projection redY m.isogeny
  intro t
  apply Subtype.ext
  apply AffineGroup.Dual.ext
  intro a
  let b := (AffineGroup.conjugate (π.point (F.T.τ t))⁻¹).pull a
  have h₁ := h (ambient red x b)
  have h₂ := h (ambient red x a)
  rw [ambient_first m.related] at h₁ h₂
  have ht (i : axes m.data (morphism red π x)) :
      Y.ε (radial m.data (morphism red π x) i (ambient red x b)) =
        Y.ε (radial m.data (morphism red π x) i (ambient red x a)) :=
    euler_agrees _ _ _ (fun u => ambient_conjugate m.related hn t u a)
  simp_rw [ht] at h₁
  exact add_right_cancel (h₁.trans h₂.symm)

theorem independent (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (ho : OpenAt F (expPoint redY y).val) {q : m.data.RootGroups} (hq : q.RootSpaces) :
    Independent Y (fields m q) := by
  intro c h
  let u (i : Positive m.data w) := c (.inl i)
  let b (i : axes m.data (morphism red π x)) := c (.inr i)
  have hh (r : orbit_normal red x) :
      (∑ i, u i * Y.ε (derivative (plus q i) (morphism red π x) r)) +
      (∑ i, b i * Y.ε (radial m.data (morphism red π x) i r)) = 0 := by
    have hr := h r
    rw [Fintype.sum_sum_type] at hr
    exact hr
  have h₀ (r : orbit_normal red x) :
      Y.ε (derivative (∑ i, u i • plus q i) (morphism red π x) r) +
      (∑ i, b i * Y.ε (radial m.data (morphism red π x) i r)) = 0 := by
    simpa only [derivative,LinearMap.comp_apply,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul] using hh r
  have hu := detect_positive redY hn (expPoint redY y).property ho hq u
    (direction_test m hn _ b h₀)
  have hb : ∀ i, b i = 0 := by
    apply radial_independent (Y.separating_of_smooth redY.smooth) m.data (stable red π x)
    intro r
    simpa only [hu,zero_mul,Finset.sum_const_zero,zero_add] using hh r
  exact Sum.rec hu hb

end Toral
end PhaseTwo.ManuscriptPicard
