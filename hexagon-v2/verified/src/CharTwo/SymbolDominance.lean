import CharTwo.SymbolRootParameters
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Dominance of highest characters from the rank-one identity

Restriction to two polynomial root subgroups relates two ordinary
polynomials by a Laurent monomial and inversion of the variable.
The pole at infinity bounds the degree by the coroot pairing, which
in particular has to be nonnegative for a nonzero highest vector.
-/
namespace CharTwo.AffineGroup
open Symbol CharTwo.Lattice Polynomial
noncomputable section
set_option autoImplicit false

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [AddCommGroup M] [Module K M] {F : G.Flag}

theorem poly_reciprocal_degree [Infinite K] {p q : K[X]} {m : ℤ}
    (hp : p ≠ 0) (he : ∀ z : Kˣ, p.eval (z : K) = (↑(z ^ m) : K) * q.eval (↑(z⁻¹) : K)) :
    (p.natDegree : ℤ) ≤ m := by
  by_contra! hm
  let n := ((p.natDegree : ℤ) - m).toNat
  have hn : (n : ℤ) = (p.natDegree : ℤ) - m := Int.toNat_of_nonneg (sub_nonneg.mpr hm.le)
  have hr : p.reverse = X^n * q := by
    apply poly_units_ext
    intro z
    let y := z⁻¹
    let : Invertible (y : K) := ⟨(↑(y⁻¹) : K),y.inv_val,y.val_inv⟩
    have h : p.reverse.eval (↑(y⁻¹) : K) * (y : K) ^ p.natDegree = p.eval (y : K) :=
      eval₂_reverse_mul_pow (RingHom.id K) (y : K) p
    rw [he y,show y⁻¹ = z from inv_inv z] at h
    rw [eval_mul,eval_pow,eval_X]
    apply mul_right_cancel₀ (pow_ne_zero p.natDegree y.ne_zero)
    rw [h,mul_right_comm,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,
      ← Units.val_mul,← zpow_natCast,← zpow_natCast,show z = y⁻¹ from (inv_inv z).symm,
      inv_zpow y (n : ℤ),← zpow_neg,← zpow_add,hn,neg_sub,sub_add_cancel]
  have hz := congrArg (fun f : K[X] => f.coeff 0) hr
  rw [coeff_reverse,revAt_le zero_le,tsub_zero,← leadingCoeff,coeff_zero_eq_eval_zero,eval_mul,eval_pow,
    eval_X,zero_pow (by omega),zero_mul] at hz
  exact (leadingCoeff_ne_zero.mpr hp) hz

namespace Flag.Data
variable [Infinite K] {d : F.Data} {π : Action K (G.Point K) M}
  {a i : F.P} (r : d.Root a)

include r in
theorem Root.nonnegative (reg : RegularCoefficients π) {x : M}
    (hx : d.weights.Highest π i x) (hn : x ≠ 0) : 0 ≤ Lattice.pair i (d.coroot a) := by
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K hn
  obtain ⟨b,hb⟩ := reg e x
  obtain ⟨c,hc⟩ := reg e (π r.n x)
  obtain ⟨p,hp⟩ := r.minus.regular b
  obtain ⟨q,hq⟩ := r.plus.regular c
  have hp0 : p ≠ 0 := by
    intro h
    apply he
    have h0 := hp 0
    rwa [h,eval_zero,r.minus.zero,hb,map_one,one_apply_eq_self,eq_comm] at h0
  refine Int.natCast_nonneg p.natDegree |>.trans
    (poly_reciprocal_degree (q := q) hp0 (fun z => ?_))
  rw [hp,hq,hb,hc,r.gauss,map_mul,mul_apply_eq_comp,hx.2 _ (r.positive _),map_mul,
    mul_apply_eq_comp,cocharacter_eig d hx.1,map_smul,map_smul,smul_eq_mul,map_mul,
    mul_apply_eq_comp]

theorem RootGroups.dominant (R : d.RootGroups) (reg : RegularCoefficients π)
    {x : M} (hx : d.weights.Highest π i x) (hn : x ≠ 0) : d.Dominant i :=
  fun a ha => (R.root a ha).nonnegative reg hx hn

theorem RootGroups.dominant_regular (R : d.RootGroups)
    {x : A} (hx : d.weights.Highest G.regularL i x) (hn : x ≠ 0) : d.Dominant i :=
  R.dominant (regular_coefficients G) hx hn

end Flag.Data
end
end CharTwo.AffineGroup
