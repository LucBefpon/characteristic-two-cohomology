import PhaseTwo.ManuscriptPicardCommutator

/-!
# The orbit weight lattice has at least the anti-invariant rank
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

theorem squares (red : G.Reductive) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (he : π.point (expPoint redY y).val = (expPoint red x).val) (c : A) :
    ∃ r, morphism red π x r = (translated redY y c)^2 := by
  have hc := central_fiber red hπ x he
  obtain ⟨q⟩ := hc.average redY (expPoint redY y).property
  exact (fixed_iff red hπ x _).mp (hc.fixed_square q _)

theorem twice_diff (m : Mark red redY π x y F w)
    (hn : F.Implements (expPoint redY y).val w.toLinearMap) (b : F.P) :
    (b-w b)+(b-w b) ∈ lattice m.data (morphism red π x) := by
  obtain ⟨r,hr⟩ := squares red redY m.isogeny m.related (F.T.charLift b)
  apply included _ _ r
  rw [rightSupport_iff,hr]
  apply restrict_nonzero
  intro t
  rw [map_pow,translated_torus redY y hn,character_add,Units.val_mul,sq]

theorem rank (m : Mark red redY π x y F w)
    (hn : F.Implements (expPoint redY y).val w.toLinearMap) :
    r_w w ≤ finrank ℤ (lattice m.data (morphism red π x)) := by
  let l := lattice m.data (morphism red π x)
  have hm (a : antiFixed w) : (4 : ℤ) • a.val ∈ l := by
    have h := twice_diff m hn a.val
    rw [(mem_antiFixed _ _).mp a.property] at h
    convert h using 1
    module
  let p : antiFixed w →ₗ[ℤ] l := ((4 : ℤ) • (antiFixed w).subtype).codRestrict l hm
  have hi : Function.Injective p := by
    intro a b he
    have he' : (4 : ℤ) • a.val = (4 : ℤ) • b.val := congrArg Subtype.val he
    apply Subtype.ext
    funext i
    have hh := congrFun he' i
    simp only [Pi.smul_apply,smul_eq_mul] at hh
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) hh
  exact LinearMap.finrank_le_finrank_of_injective hi

end Toral
end PhaseTwo.ManuscriptPicard
