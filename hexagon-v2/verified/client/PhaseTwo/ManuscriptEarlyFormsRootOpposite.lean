import PhaseTwo.ManuscriptEarlyFormsRootLines

/-! # Opposite limits for two representatives of the reflection -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Pointwise

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a : F.P} {g g' u : G.Point K}

theorem paired_limits (h : d.Reflects a g) (h' : d.Reflects a g') (ha : a ∈ d.roots)
    (hu : F.Contracts (d.coroot a) u) (he : g*u*g' = u) :
    F.HasLimit (-(d.coroot a)) u (g*g') := by
  intro b
  obtain ⟨p,hp,ep⟩ := hu.limit (G.biaction (g⁻¹,g') b)
  refine ⟨p,?_,fun z => ?_⟩
  · rw [hp,← G.regular_apply,G.biaction_regular,inv_inv,mul_one]
    rfl
  rw [ep,← G.regular_apply,G.biaction_regular,inv_inv]
  let t := F.T.τ (cocharacter (d.coroot a) z)
  have ht : F.T.τ (cocharacter (-d.coroot a) z) = t⁻¹ := by
    have he : cocharacter (-d.coroot a) z = (cocharacter (d.coroot a) z)⁻¹ :=
      funext fun _ => zpow_neg _ _
    rw [he,map_inv]
  have h₁ : t*g = g*t⁻¹ := h.flip ha z
  have h₂ : t⁻¹*g = g*t := by
    have hh := congrArg (fun x => t⁻¹*x*t) h₁
    exact (by simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hh.symm)
  have h₃ : t⁻¹*g' = g'*t := by
    have hh := congrArg (fun x => t⁻¹*x*t) (show t*g' = g'*t⁻¹ from h'.flip ha z)
    exact (by simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hh.symm)
  have hh : g*(t*u*t⁻¹)*g' = t⁻¹*u*t := by
    calc
      _ = (g*t)*u*(t⁻¹*g') := by simp only [mul_assoc]
      _ = (t⁻¹*g)*u*(g'*t) := by rw [← h₂,h₃]
      _ = t⁻¹*(g*u*g')*t := by simp only [mul_assoc]
      _ = _ := by rw [he]
  rw [ht,inv_inv]
  exact congrArg (fun x : G.Point K => x.eval b) hh

theorem translate_reflection (h : d.Reflects a g) (s : TorusPoints K F.rank) :
    d.Reflects a (g * F.T.τ s) := by
  intro t
  simp only [mul_inv_rev,mul_assoc]
  rw [← mul_assoc g⁻¹,← mul_assoc (g⁻¹ * F.T.τ t),h,← map_inv,← map_mul,← map_mul,
    ← mul_assoc,mul_comm s⁻¹,inv_mul_cancel_right]

theorem reverse_reflection [IsAlgClosed K] (P Q : F.Parameter a) (M : F.Parameter (-a))
    (ha : a ∈ d.roots) {x y z : K} (h : d.Reflects a (P.u x * M.u y * Q.u z)) :
    d.Reflects a ((P.u x)⁻¹ * (M.u y)⁻¹ * (Q.u z)⁻¹) := by
  obtain ⟨t,ht⟩ := root_value ha (-1 : Kˣ)
  have he := h.conjugate t
  change MulAut.conj (F.T.τ t) (P.u x * M.u y * Q.u z) = _ at he
  rw [map_mul,map_mul,MulAut.conj_apply,MulAut.conj_apply,MulAut.conj_apply,P.scales,
    Q.scales,M.scales,character_neg,ht,inv_neg,inv_one,Units.val_neg,Units.val_one,
    neg_one_mul,neg_one_mul,neg_one_mul] at he
  rw [Parameter.inv P,Parameter.inv M,Parameter.inv Q,he]
  exact translate_reflection h _

end
end PhaseTwo.Manuscript.Forms
