import RealizationOpposite
import CharTwo.VertexCentralCharacter

/-! # The normalized rank-one adjoint calculation

The cocharacter tangent is negated by the pinned representative. Expand
its three-letter expression using toral displacement. This fixes both
the scalar and the sign in the adjoint action of the lower parameter.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
  {a : D.P} [CharZero L] [IsAlgClosed L] (g : Geometry E) (ha : a ∈ E.roots) (p : Pin E a)

abbrev toral (E : D.Data) (a : D.P) := D.T.cocharacterTangent (E.coroot a)

omit [CharZero L] in
include ha in
theorem pin_reflect : localAd p.n (toral E a) = -toral E a := by
  have ht : toral E a ∈ subgroupLie D.T.τ.range :=
    (D.T.cocharacter_velocity (E.coroot a)).choose_spec.toral
  have hp (b : D.P) : D.T.dChar b (toral E a) = (Lattice.pair b (E.coroot a) : L) :=
    (D.T.cocharacter_velocity (E.coroot a)).choose_spec.pairing b
  have hi := p.implements.inv_of_involution (E.reflectionSymmetry a ha).square
  have h (t : TorusPoints L D.rank) : ∃ u, p.n * D.T.τ t * p.n⁻¹ = D.T.τ u ∧
      ∀ b, character (E.rootReflection a b) t = character b u := by
    simpa only [inv_inv] using hi t
  have hm : localAd p.n (toral E a) ∈ subgroupLie D.T.τ.range := by
    intro b hb
    rw [localAd,Hom.tangent_apply]
    apply ht
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,he,_⟩ := h t
    rw [localAd_pull,he]
    exact hb _ ⟨u,rfl⟩
  apply eq_neg_iff_add_eq_zero.mpr
  apply D.T.dChar_detect ((subgroupLie D.T.τ.range).add_mem hm ht)
  intro b
  have he : D.T.dChar b (localAd p.n (toral E a)) =
      D.T.dChar (E.rootReflection a b) (toral E a) := by
    rw [D.T.dChar_apply,localAd,Hom.tangent_apply]
    symm
    apply D.T.dChar_eq ht
    intro t
    obtain ⟨u,hu,hw⟩ := h t
    rw [localAd_pull,hu,D.T.charLift_eval,hw]
  rw [map_add,he,hp,hp,E.reflection_apply,sub_pair,smul_pair,(E.reflection _ ha).1]
  push_cast
  ring

include ha g in
theorem pin_one :
    localAd (p.minus.u 1) (Forms.Parameter.vector p.plus) =
      Forms.Parameter.vector p.plus - toral E a - Forms.Parameter.vector p.minus := by
  have ht : toral E a ∈ subgroupLie D.T.τ.range :=
    (D.T.cocharacter_velocity (E.coroot a)).choose_spec.toral
  have hc : D.T.dChar a (toral E a) = 2 := by
    have h := (D.T.cocharacter_velocity (E.coroot a)).choose_spec.pairing a
    rw [(E.reflection _ ha).1,Int.cast_ofNat] at h
    exact h
  have hy := toralDisplacement p.plus ht
  have hz := toralDisplacement p.minus ht
  rw [hc,neg_smul] at hy
  rw [D.T.dChar_neg ht,hc,neg_neg] at hz
  have fix := parameterFixed g ha p.plus (parameterWeight p.plus) 1
  have hu : localAd (p.plus.u (-1)) (toral E a) =
      toral E a + (2 : L) • Forms.Parameter.vector p.plus := by
    apply (localAdEquiv (p.plus.u 1)).injective
    change localAd (p.plus.u 1) _ = localAd (p.plus.u 1) _
    rw [← localAd_mul,← p.plus.add,add_neg_cancel,p.plus.zero,localAd_one,map_add,map_smul,
      fix,sub_eq_iff_eq_add.mp hy]
    abel
  have he := congrArg (localAd (p.plus.u 1)) (pin_reflect ha p)
  rw [p.word,← localAd_mul,← mul_assoc,← mul_assoc,← p.plus.add,add_neg_cancel,p.plus.zero,
    one_mul,localAd_mul,hu,map_add,map_smul,map_neg,sub_eq_iff_eq_add.mp hy,
    sub_eq_iff_eq_add.mp hz] at he
  apply smul_right_injective _ (two_ne_zero (α := L))
  simp only [two_smul] at he ⊢
  exact sub_eq_zero.mp (by
    convert sub_eq_zero.mpr he using 1
    abel)

include ha g in
theorem pin_lower (z : Lˣ) :
    localAd (p.minus.u (z : L)) (Forms.Parameter.vector p.plus) =
      Forms.Parameter.vector p.plus - (z : L) • toral E a -
        (z : L)^2 • Forms.Parameter.vector p.minus := by
  obtain ⟨u,hu⟩ := roots_units z⁻¹ (by decide : 0 < 2)
  let t := cocharacter (E.coroot a) u
  have hc : character a t = z⁻¹ := by
    rw [show t = _ from rfl,character_pair,(E.reflection _ ha).1,zpow_ofNat,hu]
  have hd : character (-a) t = z := by rw [character_neg,hc,inv_inv]
  have hm : D.T.τ t * p.minus.u 1 = p.minus.u (z : L) * D.T.τ t := by
    have h := p.minus.scales t 1
    rw [hd,mul_one] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have ht : toral E a ∈ subgroupLie D.T.τ.range :=
    (D.T.cocharacter_velocity (E.coroot a)).choose_spec.toral
  have hh := congrArg (localAd (D.T.τ t)) (pin_one g ha p)
  rw [← localAd_mul,hm,localAd_mul,parameterWeight p.plus t,map_smul,map_sub,map_sub,
    parameterWeight p.plus t,parameterWeight p.minus t,D.T.tangent_weight_zero ht t,
    character_zero,Units.val_one,one_smul,hc,hd] at hh
  have h := congrArg (fun v : H.lie => (z : L) • v) hh
  have hz : (z : L) * (↑(z⁻¹) : L) = 1 := z.val_inv
  simpa only [smul_sub,smul_smul,hz,one_smul,pow_two] using h

#print axioms pin_reflect
#print axioms pin_lower
end PhaseTwo.Manuscript.Forms.Comparison
