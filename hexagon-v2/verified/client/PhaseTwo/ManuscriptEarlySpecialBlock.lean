import PhaseTwo.ManuscriptEarlySpecialMinor

/-! # Restriction of the unipotent action to the corner block -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

namespace Corner
variable (K) [CharP K 2] (c : Corner n)

variable [IsAlgClosed K] [NeZero n] {u : (group K n).Point K}

theorem inverse_upper (hu : u ∈ (flag K n).U) : u⁻¹ ∈ (flag K n).U := by
  obtain ⟨hu,r,hr⟩ := hu
  exact ⟨(flag K n).plus.inv_mem hu,r,by rw [inv_pow,hr,inv_one]⟩

theorem block (hu : u ∈ (flag K n).U) {r s : I n} (hr : c.i ≤ r) (hs : s ≤ c.b) :
    (onN K n).act u (z K n r s) =
      (points K n K u⁻¹ r c.i * points K n K u c.a s) • z K n c.i c.a +
      (points K n K u⁻¹ r c.i * points K n K u c.b s) • z K n c.i c.b +
      ((points K n K u⁻¹ r c.j * points K n K u c.a s) • z K n c.j c.a +
      (points K n K u⁻¹ r c.j * points K n K u c.b s) • z K n c.j c.b) := by
  rw [z_act]
  let f (p q : I n) := (points K n K u⁻¹ r p * points K n K u q s) • z K n p q
  have he (p : I n) : ∑ q, f p q = f p c.a + f p c.b := by
    rw [← Finset.sum_pair c.ab.ne]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ h
    have hb : c.b < q := lt_of_not_ge fun hq => h (by simpa using c.left q hq)
    have hsq := hs.trans_lt hb
    dsimp only [f]
    rw [upper K hu hsq.le,Matrix.one_apply,ite_eq_right hsq.ne',mul_zero,zero_smul]
  change ∑ p, ∑ q, f p q = _
  have hrange : ∑ p, ∑ q, f p q = ∑ p ∈ ({c.i,c.j} : Finset _), ∑ q, f p q := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ h
    have hi : p < c.i := lt_of_not_ge fun hp => h (by simpa using c.right p hp)
    have hpr := hi.trans_le hr
    apply Finset.sum_eq_zero
    intro q _
    dsimp only [f]
    rw [upper K (inverse_upper K hu) hpr.le,Matrix.one_apply,ite_eq_right hpr.ne',zero_mul,zero_smul]
  rw [hrange,Finset.sum_pair c.ij.ne,he,he]

end Corner

end
end PhaseTwo.Manuscript.Special
