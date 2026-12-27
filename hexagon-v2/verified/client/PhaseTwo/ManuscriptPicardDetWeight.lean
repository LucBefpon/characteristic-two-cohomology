import PhaseTwo.ManuscriptPicardFixed

/-!
# The descent character of the group determinant

Compute the coefficient on the universal stabilizer point after lifting
its central translation to the torus over a faithfully flat extension.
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
    (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (ho : OpenAt F (expPoint redY y).val)
    {ρ : F.P} (hρ : (2 : ℤ) • ρ = ∑ b ∈ m.data.roots, b) {q : m.data.RootGroups}

include hn ho hρ

theorem coefficient (hq : q.RootSpaces) (s : Index m → orbit_normal red x) (g : Y.Point K) :
    (base (fiber red π x).Coord g * (fiber red π x).incl.point (source red π x).generic).eval
      (volume (fields m q) s) =
      g.eval (volume (fields m q) s) • profile m (restrict m ρ) := by
  let E := fiber red π x
  let b := E.incl.point E.scheme.generic
  let z := Z red redY π x y
  have hz : z ∈ minus π F w E.Coord :=
    shift_minus red redY m.isogeny m.data m.label m.square m.isOpen m.conjugate m.related
  obtain ⟨S,_,_,e,he,v,hv,hχ⟩ := ManuscriptPicard.torus_lift hn (expPoint redY y).property hz
  let t := F.T.splitMap.hom S v
  have h₁ : conjugated (expPoint redY y).val (Point.extend e b) =
      conjugated (expPoint redY y).val t := by
    rw [← conjugated_extend,hv]
    change _ = Point.extend e (conjugated (expPoint redY y).val b *
      (base E.Coord (expPoint redY y).val)⁻¹) * _
    rw [map_mul,map_inv,extend_base,inv_mul_cancel_right]
  have h₂ : conjugated (expPoint redY y).val (base S g * Point.extend e b) =
      conjugated (expPoint redY y).val (base S g * t) := by
    unfold conjugated at h₁ ⊢
    simp only [mul_inv_rev,mul_assoc]
    rw [← mul_assoc _ (Point.extend e b)⁻¹,← mul_assoc _ t⁻¹]
    simpa only [mul_assoc] using congrArg (fun u => base S g * u * (base S g)⁻¹) h₁
  have h₃ : π.point (Point.extend e z) = 1 := by
    change Point.extend e (π.point z) = _
    rw [hz.1,map_one]
  have h₄ := congrArg π.point hv
  rw [conjugated,map_mul,map_mul,map_inv,map_mul,point_base,m.related,h₃,one_mul,
    mul_inv_eq_iff_eq_mul] at h₄
  apply he
  change (Point.extend e (base E.Coord g * b)).eval (volume (fields m q) s) = _
  rw [map_mul,extend_base,same_orbit (ordinary m hn ho hρ hq s) h₂,
    transform m q hn ho hρ v h₄,map_smul,profile_restrict,hχ,Algebra.smul_def,mul_comm]

theorem weight (hq : q.RootSpaces) (s : Index m → orbit_normal red x) :
    eig m (restrict m ρ) (volume (fields m q) s) := by
  apply slice_ext
  intro μ
  rw [slice_tmul]
  change project (fiber red π x).incl μ (volume (fields m q) s) = _
  apply Y.separating_of_smooth redY.smooth
  intro g
  rw [ground_slice,coefficient m hn ho hρ hq,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

end Toral
end PhaseTwo.ManuscriptPicard
