import PhaseTwo.ManuscriptPicardDiagonal
import PhaseTwo.ManuscriptPicardUnits

/-!
# The character spaces are invertible modules

Project both factors in the coproduct formula of the translation torsor
to the desired character. The product still sums to one, now with each
factor a normalized function of the prescribed character.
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

variable (p : Average (source red π x) (Z red redY π x y))

include p

theorem vanish (χ : X m) (hn : χ ≠ 1) : p.μ (profile m χ) = 0 := by
  let B := (fiber red π x).Coord
  let D := source red π x
  obtain ⟨a,ha⟩ := profile_image m χ
  have h := p.shift B D.generic a
  rw [ha,(profile_mul m χ).eval_mul] at h
  change slice p.μ ((profile m χ ⊗ₜ[K] (1 : B)) * ((1 : B) ⊗ₜ[K] profile m χ)) = _ at h
  rw [tmul_mul_tmul,mul_one,one_mul,slice_tmul] at h
  by_contra he
  apply hn
  apply profile_injective m
  rw [map_one]
  apply smul_right_injective B he
  dsimp only
  rw [h,Algebra.smul_def,mul_one]

theorem dual_product {a : A} {χ : X m} (ha : eig m χ a) (b : A) :
    project (fiber red π x).incl p.μ (a*b) =
      a * project (fiber red π x).incl (against p.μ (profile m χ)) b := by
  let j := (fiber red π x).incl
  change slice p.μ (co j (a*b)) = a * slice (against p.μ (profile m χ)) (co j b)
  rw [map_mul,ha,slice_against,mul_comm a,← sliced_mul,mul_right_comm,
    tmul_mul_tmul,mul_one,one_mul]

variable (hn : F.Implements (expPoint redY y).val w.toLinearMap)

include hn

theorem pure_project (χ : X m) {a : A} (ha : a ∈ orbit_normal redY y) :
    eig m χ (project (fiber red π x).incl (against p.μ (profile m χ)) a) := by
  apply (eig_iff m hn (project_mem (central_fiber red m.isogeny x m.related) ha _) _).mpr
  intro i hi
  rw [diagonal_entry m hn ha] at hi
  by_contra he
  have hne : χ * label m i ≠ 1 := fun h => he ((inv_eq_of_mul_eq_one_right h).symm.trans
    (inverse_char m χ))
  have hz := vanish m p _ hne
  rw [map_mul] at hz
  exact hi ((congrArg (· • m.data.rightSplit.proj i a) hz).trans (zero_smul _ _))

omit p in
theorem strong (χ : X m) : (grading m).Strong χ := by
  let j := (fiber red π x).incl
  have h := central_fiber red m.isogeny x m.related
  obtain ⟨p⟩ := h.average redY (expPoint redY y).property
  obtain ⟨a,ha⟩ := profile_image m χ
  obtain ⟨I,fi,u,v,he⟩ := h.coproduct a
  let μ := against p.μ (profile m χ)
  have hμ : μ (profile m χ) = 1 := by
    change p.μ (profile m χ * profile m χ) = 1
    rw [← map_mul,square m,map_one,p.one]
  have h₁ : ∑ i, project j μ (u i).val * (v i).val = 1 := by
    have hh := congrArg (slice μ : (fiber red π x).Coord ⊗[K] A →ₗ[K] A) he
    rw [map_sum,ha,slice_tmul,hμ,one_smul] at hh
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hh
    rw [sliced_mul]
    rfl
  have h₂ : project j p.μ 1 = 1 := by
    rw [project,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_one]
    change slice p.μ ((1 : (fiber red π x).Coord) ⊗ₜ[K] (1 : A)) = _
    rw [slice_tmul,p.one,one_smul]
  have hu (i) := pure_project m p hn χ (u i).property
  refine ⟨I,fi,fun i => project j μ (u i).val,fun i => project j μ (v i).val,hu,
    fun i => ?_,?_⟩
  · rw [inverse_char m]
    exact pure_project m p hn χ (v i).property
  rw [← h₂,← h₁,map_sum]
  exact Finset.sum_congr rfl fun i _ => (dual_product m p (hu i) _).symm

end Label
end PhaseTwo.ManuscriptPicard
