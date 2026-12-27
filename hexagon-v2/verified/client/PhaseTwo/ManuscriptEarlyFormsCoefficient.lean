import PhaseTwo.ManuscriptEarlyFormsSign
import PhaseTwo.ManuscriptEarlyFormsHighest

/-! # The extremal matrix coefficient on the double cell -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {m n : ℤ}

namespace Match
variable (e : Match d E) (P : Pins E)
open Module.End
variable [Infinite L] {M : Type} [AddCommGroup M] [Module L M] {V : H.Representation M}
   {x y v : M} {φ ψ : Module.Dual L M} {σ : L}

theorem lowest (hex : d.Expansion) (ha : a ∈ d.Γ)
    (hv : v ∈ E.weights.eig V.onPoints (e.wt a)) :
    V.onPoints (e.longest P) v ∈ E.weights.eig V.onPoints (-(e.wt a)) := by
  apply (E.eig_iff V).mpr
  intro t
  obtain ⟨s,hs,hc⟩ := e.implements P hex t
  have hh : D.T.τ t * e.longest P = e.longest P * D.T.τ s := by
    rw [← hs,← mul_assoc,mul_inv_cancel_left]
  rw [← mul_apply_eq_comp,← map_mul,hh,map_mul,mul_apply_eq_comp,(E.eig_iff V).mp hv,
    map_smul,← hc,e.transport_apply]
  have he : d.w₀ a = -a := by
    have h := congrArg Neg.neg ((d.mem_Γ a).mp ha)
    rw [neg_neg] at h
    exact h.symm
  rw [LinearEquiv.coe_coe,he,map_neg]

theorem coefficient (hex : d.Expansion) (ha : a ∈ d.Γ)
    (hx : Highest E V (e.wt a) v) (hu : E.RootSupport) :
    ∃ φ : Module.Dual L M, ∀ u ∈ upper E, φ (V.onPoints u (V.onPoints (e.longest P) v)) = 1 := by
  refine constant_on_upper hu.positive (e.lowest P hex ha hx.weight) ?_
  intro h
  have he := congrArg (V.onPoints (e.longest P)⁻¹) h
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at he
  exact hx.nonzero he

theorem at_cell [Infinite K] (hex : d.Expansion) (ha : a ∈ d.Γ)
    (hx : Highest E V (e.wt a) v) (hs : d.RootSupport) (hu : E.RootSupport)
    (hφ : ∀ u ∈ upper E, φ (V.onPoints u (V.onPoints (e.longest P) v)) = 1)
    {u y : H.Point L} (h₁ : u ∈ upper E) (t : TorusPoints L D.rank) (h₂ : y ∈ upper E) :
    φ (V.onPoints (u * D.T.τ t * e.longest P * y)⁻¹ v) =
      sign L (d.degree a) * φ (V.onPoints (u * D.T.τ t * e.longest P * y) v) := by
  simp only [mul_inv_rev,← map_inv D.T.τ,map_mul,mul_apply_eq_comp,
    hx.fixed hu.positive (upper_inv h₁),hx.fixed hu.positive h₂,
    (E.eig_iff V).mp hx.weight,(E.eig_iff V).mp (e.lowest P hex ha hx.weight),
    e.inverse_action P hs hu hx.weight,map_smul,hφ _ h₁,hφ _ (upper_inv h₂),
    character_neg,character_inv,smul_eq_mul,mul_one]
  exact mul_comm _ _

end Match

end
end PhaseTwo.Manuscript.Forms
