import CharTwo.DegreeMaps
import CharTwo.DegreeEquality
import CharTwo.DegreeFrobenius

/-!
# Field degrees of the three inclusions

All three maps are between fraction fields of the rings in an orbit
row. Each is injective. The first copy of the coordinate ring maps
to the actual squares under restriction. The two outer degrees agree
because squaring identifies the right invariant ring with the image.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open Degree
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}

namespace OrbitRow
variable (h : Y.OrbitRow y f F D)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)

section Domains
variable [IsDomain B] [IsDomain C]

include h s in
theorem middle_degree :
    degree (middle f).toRingHom h.middle_injective =
      2 ^ Module.finrank K (LinearMap.range (Y.orbitDifferential y)) :=
  Y.dense_degree y _ h.middle_injective (h.middle_range s)
    (fun x hx => h.detects x fun g _ => hx g)

variable [Algebra.FiniteType K B] {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D)

include hr in
theorem lower_degree :
    degree (h.lower s) (h.lower_injective s) = 2^e := by
  let : CharP B 2 := charP_of_injective_ringHom (algebraMap K B).injective 2
  apply Nat.eq_of_mul_eq_mul_right (show 0 < degree (middle f).toRingHom h.middle_injective by
    rw [h.middle_degree s]; exact Nat.pow_pos (by decide))
  rw [degree_comp,h.middle_degree s,← pow_add,Nat.add_comm e,hr,← frobenius_degree K h.dimension]
  apply degree_congr
  exact h.middle_lower s

variable [IsDomain A]

include s hr in
theorem upper_degree : degree h.upper.toRingHom h.upper_injective = 2^e := by
  have he := degree_comp h.upper.toRingHom h.upper_injective (h.roots s).symm.toRingHom
    (h.roots s).symm.injective
  rw [degree_bijective (h.roots s).symm.toRingHom (h.roots s).symm.injective
    (h.roots s).symm.surjective,mul_one] at he
  exact he.trans (h.lower_degree s hr)

end Domains

variable [Algebra.FiniteType K B] (red : G.Reductive) {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D)

include h red hr in
theorem field_equal_iff :
    (∀ a : Y.reducedRight y, ∃ b c : B, c ≠ 0 ∧ a.val * Y.orbitAt y c = Y.orbitAt y b) ↔
      e = 0 := by
  let := h.domain
  let := red.domain
  let := h.bounds.domain
  have he := degree_one_iff h.upper.toRingHom h.upper_injective
  rw [h.upper_degree red.smooth hr,Nat.pow_eq_one,
    or_iff_right (by decide : (2:ℕ) ≠ 1)] at he
  rw [he]
  exact forall_congr' fun a => exists_congr fun b => exists_congr fun c =>
    and_congr_right fun _ => ⟨fun t => Subtype.ext t,fun t => congrArg Subtype.val t⟩

/-- The three field extensions and the maps that identify their sources. -/
def FieldDegrees (h : Y.OrbitRow y f F D) (red : G.Reductive) (e : ℕ) : Prop :=
  letI := h.domain
  letI := red.domain
  letI := h.bounds.domain
  (∀ x : B, middle f (h.lower red.smooth x) = x^2) ∧
  (∀ x : C, h.upper (middle f x) = (h.roots red.smooth x)^2) ∧
  degree (h.lower red.smooth) (h.lower_injective red.smooth) = 2^e ∧
  degree (middle f).toRingHom h.middle_injective = 2^(D-e) ∧
  degree h.upper.toRingHom h.upper_injective = 2^e

include hr in
theorem field_degrees : h.FieldDegrees red e := by
  let := h.domain
  let := red.domain
  let := h.bounds.domain
  exact ⟨h.middle_lower red.smooth,h.upper_middle red.smooth,h.lower_degree red.smooth hr,
    (h.middle_degree red.smooth).trans (by rw [← hr,Nat.add_sub_cancel]),
    h.upper_degree red.smooth hr⟩

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction

#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.field_degrees
#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.field_equal_iff
