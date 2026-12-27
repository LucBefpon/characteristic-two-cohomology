import RealizationOpposite
import RealizationMatch

/-! # Identification with the target's own longest action and self-dual labels

The lift in the forms argument implements the *transported* source
involution. Here we prove equality with the actual target w₀. This
makes the comparison bidirectional on dominant self-dual labels.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Match

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}
  {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} (e : Match d E)

def opposition : D.P ≃ₗ[ℤ] D.P := (e.wt.symm.trans d.w₀).trans e.wt

theorem opposition_apply (a : F.P) : e.opposition (e.wt a) = e.wt (d.w₀ a) :=
  e.transport_apply _ _

variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]

theorem opposition_eq (g : Geometry E) (h : d.Expansion) (o : d.Opposes) :
    e.opposition = E.w₀ := by
  obtain ⟨P⟩ := g.pins
  obtain ⟨z,_,hz⟩ := E.longest
  have hi := Implements.inv_equiv (show D.Implements z E.w₀.toLinearMap from hz)
  let w := e.opposition.trans E.w₀.symm
  have hw : D.Implements (z⁻¹ * e.longest P) w.toLinearMap :=
    hi.mul (e.implements P h)
  have hp : ∀ a ∈ E.roots, w a ∈ E.roots := by
    intro a ha
    obtain ⟨b,rfl⟩ := e.wt.surjective a
    have hn := g.inverseNegative ((e.positive _).mpr (o _ ((e.positive b).mp ha)))
    rw [map_neg,map_neg,neg_neg] at hn
    change E.w₀.symm (e.opposition (e.wt b)) ∈ E.roots
    rwa [e.opposition_apply]
  apply LinearEquiv.ext
  intro a
  exact E.w₀.symm.injective ((g.fixesPositive hw hp a).trans (E.w₀.symm_apply_apply a).symm)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive) (g : Geometry E)
include red g

theorem longest_eq (a : F.P) : E.w₀ (e.wt a) = e.wt (d.w₀ a) := by
  obtain ⟨hs,he⟩ := d.index_geometry red
  rw [← e.opposition_eq g he (hs.opposes he),e.opposition_apply]

include e in
theorem targetExpansion : E.Expansion := by
  intro x
  obtain ⟨a,rfl⟩ := e.wt.surjective x
  obtain ⟨hs,he⟩ := d.index_geometry red
  rw [e.longest_eq red g,← map_sub,he,← e.cascade hs,Finset.sum_image e.wt.injective.injOn,map_sum]
  exact Finset.sum_congr rfl fun _ ha => by rw [e.coroot _ (d.recursion.subset ha),map_smul]

theorem gamma_iff (a : F.P) : e.wt a ∈ E.Γ ↔ a ∈ d.Γ := by
  rw [Data.mem_Γ,Data.mem_Γ,e.longest_eq red g,← map_neg,e.wt.injective.eq_iff]

theorem lambda_iff (a : F.P) : e.wt a ∈ E.Λ ↔ a ∈ d.Λ := by
  change (e.wt a ∈ E.Γ ∧ E.Dominant (e.wt a)) ↔ (a ∈ d.Γ ∧ d.Dominant a)
  rw [e.gamma_iff red g,e.dominant_iff]

def labels (red : G.Reductive) (g : Geometry E) : d.Λ ≃+ E.Λ where
  toFun i := ⟨e.wt i.val,(e.lambda_iff red g _).mpr i.property⟩
  invFun i := ⟨e.wt.symm i.val,(e.lambda_iff red g _).mp (by
    rw [LinearEquiv.apply_symm_apply];exact i.property)⟩
  left_inv i := Subtype.ext (e.wt.symm_apply_apply i.val)
  right_inv i := Subtype.ext (e.wt.apply_symm_apply i.val)
  map_add' i j := Subtype.ext (map_add e.wt i.val j.val)

theorem label_degree (i : d.Λ) : E.degree (e.labels red g i).val = d.degree i.val :=
  e.degree (d.index_geometry red).1 i.val

#print axioms longest_eq
#print axioms targetExpansion
#print axioms labels
#print axioms label_degree

end PhaseTwo.Manuscript.Forms.Match
