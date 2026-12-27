import PhaseTwo.ManuscriptEarlyStabilizerLift
import PhaseTwo.ManuscriptEarlyStabilizerCriterion

/-! # Uniqueness of the two stabilizer parameters on every test algebra -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.Geometric

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (r : d.CascadeParameters)
include red

theorem upper_trivial {c : ↥d.cascade → R} (he : upper r c = 1) : c = 0 := by
  have hc := (detect red r c 1 (by rw [he,map_one,mul_one,action_one])).2
  let I := Ideal.span (Set.range c)
  have hI : I ≤ nilradical R := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact show IsNilpotent (c i) from ⟨2,hc i⟩
  have hsq : I ≤ I ^ 2 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro L
    let ℓ := L.comp (Ideal.Quotient.mkₐ K (I^2)).toLinearMap
    have hℓ (q) (hq : q ∈ I^2) : ℓ q = 0 := by
      change L (Ideal.Quotient.mk (I^2) q) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq,map_zero]
    have h := upper_delta hℓ r (c := c) (fun j =>
      Ideal.subset_span (Set.mem_range_self j)) (probe red r i)
    rw [he,delta_one,LinearMap.zero_apply,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _),probe_eval,ite_eq_left rfl,mul_one] at h
    · exact h.symm
    intro j _ hj
    rw [probe_eval,ite_eq_right hj,mul_zero]
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := ⊥)
    hI (Submodule.fg_span (Set.finite_range c))
  have hp (m : ℕ) : I ≤ I^m := by
    induction m with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact le_top
    | succ m ih =>
      rw [pow_succ]
      exact hsq.trans (by rw [sq]; exact Ideal.mul_mono ih le_rfl)
  funext i
  exact hn (hp n (Ideal.subset_span (Set.mem_range_self i)))

theorem upper_injective : Function.Injective (upper r (R := R)) := by
  intro c b h
  apply sub_eq_zero.mp
  apply upper_trivial red r
  rw [sub_eq_add_neg,upper_add r red,h,← upper_add r red,add_neg_cancel,upper_zero]

theorem unique {c b : ↥d.cascade → R} {s t : (Hull.scheme F.T.τ.range).Point R}
    (he : upper r c * (Hull.incl _).point s = upper r b * (Hull.incl _).point t) :
    c = b ∧ s = t := by
  have h : (upper r b)⁻¹ * upper r c = (Hull.incl _).point (t * s⁻¹) := by
    rw [map_mul,map_inv,eq_mul_inv_iff_mul_eq,mul_assoc,he,inv_mul_cancel_left]
  have hu := (points (F.T.rising d.twiceRho) R).mul_mem
    (Subgroup.inv_mem _ (upper_rising r red b)) (upper_rising r red c)
  have he' := rising_torus red F d hu ⟨_,h.symm⟩
  have heq := (inv_mul_eq_one.mp he').symm
  exact ⟨upper_injective red r heq,Hull.point_inj _ (mul_left_cancel (heq ▸ he))⟩

end
end PhaseTwo.Manuscript.Stabilizer
