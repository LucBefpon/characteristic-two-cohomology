import CharTwo.Torus
import CharTwo.PointSeparation
import CharTwo.Nullcone

/-!
# Restricted square on a torus

A tangent functional on the torus depends only on restrictions. In
particular its convolution square on a character is the ordinary
square of its value on that character. Laurent expansions then detect
the vanishing of the functional.
-/

namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} (T : G.Torus r) {x : G.lie}

theorem tangent_restrict (hx : x ∈ subgroupLie T.τ.range) {a b : A}
    (h : ∀ t, (T.τ t).eval a = (T.τ t).eval b) : x.val.lin a = x.val.lin b := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hx
  rintro _ ⟨t,rfl⟩
  rw [map_sub,h,sub_self]

theorem tangent_character (hx : x ∈ subgroupLie T.τ.range)
    (a : Lattice r) {b : A} (hb : ∀ t, (T.τ t).eval b = (character a t : K)) :
    (x.val*x.val).lin b = x.val.lin b * x.val.lin b := by
  rw [G.dual_left, ← smul_eq_mul, ← map_smul]
  apply T.tangent_restrict hx
  intro t
  rw [map_smul, smul_eq_mul, hb, mul_comm]
  change (G.pointDual (T.τ t)).lin _ = _
  rw [← G.dual_left, G.dual_right, ← smul_eq_mul, ← map_smul]
  apply T.tangent_restrict hx
  intro s
  rw [map_smul, smul_eq_mul, hb]
  change (G.pointDual (T.τ s)).lin _ = _
  rw [← G.dual_right, ← map_mul, ← map_mul, G.pointDual_apply,hb,character_mul,
    Units.val_mul]

theorem tangent_detect (hx : x ∈ subgroupLie T.τ.range)
    (h : ∀ (a : Lattice r) (b : A), (∀ t, (T.τ t).eval b = (character a t : K)) →
      x.val.lin b = 0) : x = 0 := by
  apply Subtype.ext
  apply Dual.ext
  intro b
  obtain ⟨S,c,hc⟩ := T.regular b
  choose f hf using T.character_regular
  have he : x.val.lin b = x.val.lin (∑ a ∈ S, c a • f a) := by
    apply T.tangent_restrict hx
    intro t
    simp only [hc,map_sum,map_smul,hf,smul_eq_mul]
  rw [he,map_sum]
  change _ = (0 : K)
  exact Finset.sum_eq_zero (fun a _ => by rw [map_smul,h a _ (hf a),smul_zero])

theorem tangent_sq_zero [CharP K 2] (hx : x ∈ subgroupLie T.τ.range)
    (h : G.rsq x = 0) : x = 0 := by
  apply T.tangent_detect hx
  intro a b hb
  have hz : x.val * x.val = 0 := congrArg (fun y : G.lie => y.val) h
  have he := T.tangent_character hx a hb
  rw [hz, Dual.lin_zero, LinearMap.zero_apply] at he
  exact (mul_eq_zero.mp he.symm).elim id id

end
end CharTwo.AffineGroup.Torus
