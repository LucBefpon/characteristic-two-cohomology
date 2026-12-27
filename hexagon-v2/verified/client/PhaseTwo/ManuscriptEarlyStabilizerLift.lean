import PhaseTwo.ManuscriptEarlyStabilizerCoordinates
import PhaseTwo.ManuscriptEarlyStabilizerParametric
import PhaseTwo.ManuscriptEarlyStabilizerSlice
import PhaseTwo.ManuscriptEarlyStabilizerFactor

/-! # Successive lifting of cascade parameters along the nilpotent congruence filtration -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.Geometric CharTwo.Highest

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (r : d.CascadeParameters)
include red

/-- If the residual unipotent action agrees on X with a cascade-torus product,
its first variation lies in the positive cascade. This uses the direct-sum
statement of Lemma 2.2, already verified independently of this scheme equality. -/
theorem step {z : G.Point R} {I : Ideal R} (hz : z ∈ points (F.T.rising d.twiceRho) R)
    (hI : reduce I z = 1) (c : ↥d.cascade → R) (t : (Hull.scheme F.T.τ.range).Point R)
    (he : action z (G.scalarLie R (∑ i, r.E i)) =
      action (upper r c * (Hull.incl _).point t) (G.scalarLie R (∑ i, r.E i))) :
    ∃ b : ↥d.cascade → R, reduce (I^2) z = reduce (I^2) (upper r b) := by
  let b (i : ↥d.cascade) := z.eval (probe red r i) - (1 : G.Point R).eval (probe red r i)
  have hb (i : ↥d.cascade) : b i ∈ I := reduce_one hI _
  refine ⟨b,delta_detect ?_⟩
  intro ℓ hℓ
  let w := variation hI hℓ
  have hw : w ∈ unipotentLie F d := variation_in hI hℓ hz
  have hrow : G.model.ad (∑ i, r.E i) w =
      row r (fun i => ℓ (phase t i - 1)) (fun i => ℓ (phase t i * c i))
        (fun i => ℓ (phase t i * c i ^ 2)) := by
    apply Subtype.ext
    apply Dual.ext
    intro a
    unfold w
    rw [variation_action hI hℓ red.smooth,he,row_slice red]
  have hv : mkVminus F (G.model.ad (∑ i, r.E i) w) ∈ L_K F r.E := by
    rw [hrow]
    exact row_quotient _ _ _ _
  ext a
  rw [upper_delta hℓ r hb]
  exact reconstruct red r w hw hv a

theorem lift_parameters {u : G.Point R} (t : (Hull.scheme F.T.τ.range).Point R)
    (hu : u ∈ points (F.T.rising d.twiceRho) R)
    (he : action (u * (Hull.incl _).point t) (G.scalarLie R (∑ i, r.E i)) =
      G.scalarLie R (∑ i, r.E i)) : ∃ c : ↥d.cascade → R, upper r c = u := by
  obtain ⟨I,⟨m,hm⟩,hI⟩ := near_torus red F d r t hu he
  have h (n : ℕ) :
      ∃ c : ↥d.cascade → R, reduce (I^(2^n : ℕ)) (upper r c) = reduce (I^(2^n : ℕ)) u := by
    induction n with
    | zero =>
      refine ⟨0,?_⟩
      rw [pow_zero,pow_one,hI,upper_zero,map_one]
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      let z := upper r c * u⁻¹
      have hz : z ∈ points (F.T.rising d.twiceRho) R :=
        Subgroup.mul_mem _ (upper_rising r red c) (Subgroup.inv_mem _ hu)
      have hzI : reduce (I^(2^n : ℕ)) z = 1 := by
        rw [show z = _ from rfl,map_mul,map_inv,hc,mul_inv_cancel]
      have he' : action z (G.scalarLie R (∑ i, r.E i)) =
          action (upper r c * (Hull.incl _).point t) (G.scalarLie R (∑ i, r.E i)) := by
        have hm : z * (u * (Hull.incl _).point t) = upper r c * (Hull.incl _).point t := by
          rw [show z = _ from rfl,mul_assoc,inv_mul_cancel_left]
        rw [← hm,action_mul z (u * (Hull.incl _).point t),he]
      obtain ⟨b,hb⟩ := step red r hz hzI c t he'
      refine ⟨-b+c,?_⟩
      have hi : upper r (-b) = (upper r b)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← upper_add r red,neg_add_cancel,upper_zero]
      rw [pow_succ,pow_mul,upper_add r red,hi,map_mul,map_inv,← hb]
      rw [show z = _ from rfl,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,
        inv_mul_cancel,mul_one]
  obtain ⟨c,hc⟩ := h m
  rw [hm] at hc
  exact ⟨c,reduce_bot hc⟩

end
end PhaseTwo.Manuscript.Stabilizer
