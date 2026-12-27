import PhaseTwo.ManuscriptPicardDifference

/-!
# Diagonal action of the character projections

For the representative implementing the label the right-torus expansion
also diagonalizes the translation coefficients. This includes the
infinitesimal translations in the commutator image.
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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

namespace Label
variable (m : Mark red redY π x y F w)

def label (i : F.P) : X m := restrict m (preweight w i)

variable (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    {a : A}

include hn

theorem ground (ha : a ∈ orbit_normal redY y) (g : Y.Point K) :
    (base (fiber red π x).Coord g * (fiber red π x).incl.point (source red π x).generic).eval a =
      ∑ i ∈ m.data.rightSplit.support a,
        (g.eval (m.data.rightSplit.proj i a)) • profile m (label m i) := by
  let E := fiber red π x
  let b := E.incl.point E.scheme.generic
  let z := Z red redY π x y
  have hz : z ∈ minus π F w E.Coord :=
    shift_minus red redY m.isogeny m.data m.label m.square m.isOpen m.conjugate m.related
  obtain ⟨S,_,_,e,he,v,hv,hχ⟩ := torus_lift hn (expPoint redY y).property hz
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
  apply he
  change (Point.extend e (base E.Coord g * b)).eval a = _
  rw [map_mul,extend_base,same_orbit ha h₂,map_sum]
  conv_lhs => rw [← m.data.rightSplit.sum_proj a,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : m.data.rightSplit.proj i a = 0
  · rw [hi,map_zero,map_zero,zero_smul,map_zero]
  rw [torus_eval (m.data.right_eig i a),map_smul,label,profile_restrict,hχ,
    ← right_image hn ha hi,Algebra.smul_def,mul_comm]

theorem diagonal (ha : a ∈ orbit_normal redY y) (μ : (fiber red π x).Coord →ₗ[K] K) :
    project (fiber red π x).incl μ a =
      ∑ i ∈ m.data.rightSplit.support a, μ (profile m (label m i)) • m.data.rightSplit.proj i a := by
  apply Y.separating_of_smooth redY.smooth
  intro g
  rw [ground_slice,ground m hn ha,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem diagonal_entry (ha : a ∈ orbit_normal redY y)
    (μ : (fiber red π x).Coord →ₗ[K] K) (i : F.P) :
    m.data.rightSplit.proj i (project (fiber red π x).incl μ a) =
      μ (profile m (label m i)) • m.data.rightSplit.proj i a := by
  rw [diagonal m hn ha,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,m.data.rightSplit.proj_same (m.data.rightSplit.weight_proj _ _)]
  · intro j _ hj
    rw [map_smul,m.data.rightSplit.proj_other hj.symm (m.data.rightSplit.weight_proj _ _),
      smul_zero]
  intro hi
  rw [show m.data.rightSplit.proj i a = 0 from m.data.rightSplit.zero_outside hi,smul_zero,map_zero]

theorem eig_iff (ha : a ∈ orbit_normal redY y) (χ : X m) :
    eig m χ a ↔ ∀ i, m.data.rightSplit.proj i a ≠ 0 → label m i = χ := by
  constructor
  · intro h i hi
    apply profile_injective m
    by_contra hz
    obtain ⟨μ,hμ⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr hz)
    have he := diagonal_entry m hn ha μ i
    rw [eig_slice m h,map_smul] at he
    rw [map_sub,smul_left_injective K hi he,sub_self] at hμ
    exact zero_ne_one hμ
  intro h
  apply slice_ext
  intro μ
  rw [slice_tmul]
  change project (fiber red π x).incl μ a = _
  apply m.data.right_ext
  intro i
  rw [diagonal_entry m hn ha,map_smul]
  by_cases hi : m.data.rightSplit.proj i a = 0
  · rw [hi,smul_zero,smul_zero]
  rw [h i hi]

end Label
end PhaseTwo.ManuscriptPicard
