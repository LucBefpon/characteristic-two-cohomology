import PhaseTwo.ManuscriptSpringerModel
import PhaseTwo.ManuscriptSteinbergRank
import PhaseTwo.ManuscriptSteinbergDomain
import PhaseTwo.ManuscriptPicardSectionClass
import PhaseTwo.ManuscriptBoundRoot

/-!
# The character fibre is scheme-theoretically reduced and normal in every positive characteristic
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

open CharTwo.PhaseTwo.AC
variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem count (g : Geometry d) :
    F.rank + Fintype.card (↥d.roots ⊕ ↥d.roots) ≤ Module.finrank K G.lie := by
  have hd : Disjoint d.roots (d.roots.image (fun a => -a)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hm
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    exact g.support.signed.asymmetric ha hx
  have h := columns_lower d
  rw [signedRoots,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _
    (fun _ _ hxy => neg_injective hxy)] at h
  simpa only [Fintype.card_sum,Fintype.card_coe] using h

theorem regular_upper (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (g : Geometry d) (hc : Function.Bijective (restriction d)) :
    ∃ x ∈ F.T.rising d.twiceRho, Power p x ∧ Incidence.Dense p x := by
  let := hs.domain p
  let := hs.normal p
  let := CrossSection.domain p hs g
  obtain ⟨y,hy,hd⟩ := SectionOrbit.dense_class (p := p) g (ManuscriptBound.root_rank g) hc
  obtain ⟨v,hv⟩ := (CrossSection.unipotent_iff p hs g _).mp hy
  refine ⟨_,hv,by simpa only [inv_inv] using hy.conjugate v⁻¹,?_⟩
  intro Z hZ h y' hy'
  apply hd Z hZ _ y' hy'
  intro a
  simpa only [mul_assoc,mul_inv_rev,mul_inv_cancel_left,mul_inv_cancel,mul_one] using h (a*v)

theorem character_rank (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (g : Geometry d) (hc : Function.Bijective (restriction d)) : CharacterRank G := by
  let := hs.domain p
  let := CrossSection.domain p hs g
  have hr := ManuscriptBound.root_rank g
  obtain ⟨χ,he,hpt⟩ := CrossSection.rank p hs g hc
  obtain ⟨x,hx,hp,hd⟩ := regular_upper p hs g hc
  obtain ⟨c⟩ := oppositeCharts g hr
  obtain ⟨m⟩ := coweights g
  exact (c.cells (p := p) g hs hr).rank (c.parameters g hs hr m hx)
    hs.smooth he (count g) hp hd hpt

theorem normal (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (g : Geometry d) (hc : Function.Bijective (restriction d)) :
    TraceCut p G ∧ IsIntegrallyClosed (Coord p G) := by
  let := CrossSection.domain p hs g
  exact ((character_rank p hs g hc).equations p).cut hs.smooth

end
end PhaseTwo.ManuscriptSpringer
