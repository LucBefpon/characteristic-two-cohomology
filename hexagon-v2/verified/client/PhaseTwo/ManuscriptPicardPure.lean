import PhaseTwo.ManuscriptPicardSupport
import PhaseTwo.ManuscriptPicardScalar
import PhaseTwo.ManuscriptPicardDual

/-!
# Purity of the descent factors

Choose any right weight present in the first factor. Projection to
the corresponding translation character is multiplication by a regular
function on the whole family. It does not enlarge right support and
preserves the chosen weight, hence it acts by one. The second factor
has the opposite character by the product formula.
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

variable {L : Type} [Field L] [Algebra R L] [IsFractionRing R L] {I J : Submodule R L}

omit [Algebra K R] in
theorem pure_factors (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (h : I*J = 1) (f : R →+* A)
    (hf : ∀ r, Fixed (fiber red π x).incl (f r)) (u : I → A) (v : J → A)
    (hu : ∀ i, u i ∈ orbit_normal redY y) (hv : ∀ j, v j ∈ orbit_normal redY y)
    (he : ∀ i j, f (pair h i j) = u i * v j) :
    ∃ χ : X m, (∀ i, eig m χ (u i)) ∧ ∀ j, eig m χ⁻¹ (v j) := by
  let := redY.domain
  obtain ⟨i,j,hh⟩ := pair_nonzero h f
  rw [he] at hh
  have hi := left_ne_zero_of_mul hh
  obtain ⟨k,hk⟩ := right_nonempty m.data hi
  rw [rightSupport_iff] at hk
  let χ := label m k
  let D := fiber red π x
  obtain ⟨p⟩ := (central_fiber red m.isogeny x m.related).average redY (expPoint redY y).property
  let μ := against p.μ (profile m χ)
  have hμ : μ (profile m (label m k)) = 1 := by
    change p.μ (profile m χ * profile m χ) = 1
    rw [← map_mul,square m,map_one,p.one]
  obtain ⟨b,hb⟩ := common h f (project D.incl μ)
    (fun a r => project_mul D.incl μ a (hf r)) u v he
  have hs : rightSupport m.data (b*u i) ⊆ rightSupport m.data (u i) := by
    intro l hl
    rw [rightSupport_iff,← hb,diagonal_entry m hn (hu i)] at hl
    exact rightSupport_iff.mpr fun h => hl (by rw [h,smul_zero])
  have hb' : b = 1 := support_rigid hk hs (by
    rw [← hb,diagonal_entry m hn (hu i),hμ,one_smul])
  have hfix (r : I) : project D.incl μ (u r) = u r := (hb r).trans (by rw [hb',one_mul])
  have hu' (r : I) : eig m χ (u r) := hfix r ▸ pure_project m p hn χ (hu r)
  refine ⟨χ,hu',fun l => ?_⟩
  rw [inverse_char m]
  have hl : project D.incl p.μ (u i * v l) = u i * v l := by
    rw [← he]
    exact project_fixed D.incl p.μ p.one (hf _)
  rw [dual_product m p (hu' i)] at hl
  have hv' : project D.incl μ (v l) = v l := mul_left_cancel₀ hi hl
  exact hv' ▸ pure_project m p hn χ (hv l)

end Label
end PhaseTwo.ManuscriptPicard
