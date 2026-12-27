import PhaseTwo.ManuscriptEarlyFormsParameter

/-! # Rank one and the square of the Weyl representative -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

/-- Upper and lower root maps with the standard rank-one Gauss formula,
written with the lift [[0,-1],[1,0]] of the reflection. -/
structure Pin (E : D.Data) (a : D.P) where
  plus : D.Parameter a
  minus : D.Parameter (-a)
  n : H.Point L
  gauss : ∀ z : Lˣ, minus.u z = plus.u (↑(z⁻¹) : L) * n *
    D.T.τ (cocharacter (E.coroot a) z) * plus.u (↑(z⁻¹) : L)

namespace Pin
variable {a : D.P} (p : Pin E a)

theorem one : p.minus.u 1 = p.plus.u 1 * p.n * p.plus.u 1 := by
  have ht : cocharacter (E.coroot a) (1 : Lˣ) = 1 := funext fun _ => one_zpow _
  simpa only [inv_one,Units.val_one,ht,map_one,mul_one] using p.gauss 1

theorem word : p.n = p.plus.u (-1) * p.minus.u 1 * p.plus.u (-1) := by
  rw [p.one,← mul_assoc,← mul_assoc,← p.plus.add,neg_add_cancel,p.plus.zero,
    one_mul,mul_assoc,← p.plus.add,add_neg_cancel,p.plus.zero,mul_one]

theorem square : p.n * p.n = D.T.τ (cocharacter (E.coroot a) (-1)) := by
  have h := p.gauss (-1)
  rw [inv_neg,inv_one,Units.val_neg,Units.val_one,← Parameter.inv p.minus,
    p.one,mul_inv_rev,mul_inv_rev,← Parameter.inv p.plus,mul_assoc] at h
  have he : p.n⁻¹ = p.n * D.T.τ (cocharacter (E.coroot a) (-1)) := by
    apply mul_left_cancel (a := (p.plus.u 1)⁻¹)
    apply mul_right_cancel (b := (p.plus.u 1)⁻¹)
    simpa only [mul_assoc] using h
  let t := cocharacter (E.coroot a) (-1 : Lˣ)
  have ht : t⁻¹ = t := by
    ext i : 1
    change (((-1:Lˣ) ^ (E.coroot a i))⁻¹) = _
    rw [← inv_zpow,inv_neg,inv_one]
    rfl
  have h' := congrArg Inv.inv he
  rw [inv_inv,mul_inv_rev,← map_inv,ht] at h'
  exact (congrArg (· * p.n) h').trans (inv_mul_cancel_right _ _)

theorem conjugate (t : TorusPoints L D.rank) :
    D.T.τ t * p.n * (D.T.τ t)⁻¹ = p.n * D.T.τ (cocharacter (E.coroot a) (character a t)⁻¹) := by
  let s := character a t
  have he := congrArg (MulAut.conj (D.T.τ t)) p.one
  rw [map_mul,map_mul,MulAut.conj_apply,MulAut.conj_apply,MulAut.conj_apply,
    p.minus.scales,p.plus.scales,character_neg,mul_one,mul_one,p.gauss,inv_inv] at he
  apply mul_left_cancel (a := p.plus.u (s : L))
  apply mul_right_cancel (b := p.plus.u (s : L))
  rw [← mul_assoc (p.plus.u (s : L)) p.n]
  exact he.symm

theorem implements : D.Implements p.n (E.rootReflection a) := by
  intro t
  refine ⟨t * (cocharacter (E.coroot a) (character a t))⁻¹,?_,fun i => ?_⟩
  · have he := p.conjugate t
    have hi : cocharacter (E.coroot a) (character a t)⁻¹ =
        (cocharacter (E.coroot a) (character a t))⁻¹ := funext fun _ => inv_zpow _ _
    rw [hi] at he
    have h' := congrArg (fun x => p.n⁻¹ * x * D.T.τ t) he
    simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] at h'
    rw [mul_assoc,h',← map_mul,mul_comm _ t]
  · rw [E.reflection_apply,sub_eq_add_neg,character_add,character_neg,character_smul,
      character_mul,character_inv,character_pair]

end Pin

end
end PhaseTwo.Manuscript.Forms
