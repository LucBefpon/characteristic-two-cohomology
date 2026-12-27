import PhaseTwo.GroundSectionWeights

/-! # Rational extraction of the value of each Cartan section -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}
variable (p : Model d X Y e)
variable {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
  (hs : UpperField.Matches F σ)
open UpperField

variable [Algebra.FiniteType K A]
include hs

theorem extract_weight (x : R) (i : d.Λ) :
    ∃ y : R, Eigen d i.val (p.E (e y)) ∧ value p i 1 (e y) = value p i 1 (e x) := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  let W := d.split p.geo.ordinary.rep
  let j := Untwist.of L S
  let z := j (e x)
  let w := fun a => j.symm (W.proj a z)
  let t := fun a => p.geo.scalar.part u (w a)
  have he (a : F.P) : Eigen d a (p.E (e (t a))) := by
    apply eigen_part_cartan p hs
    change j (j.symm _) ∈ _
    rw [RingEquiv.apply_symm_apply]
    exact W.weight_proj a z
  have ht : ∑ a ∈ W.support z, t a = x := by
    unfold t w
    rw [← map_sum,← map_sum,W.sum_proj]
    change p.geo.scalar.part u (j.symm (j (e x))) = x
    rw [RingEquiv.symm_apply_apply,p.geo.scalar.part_apply,hu,one_smul]
  refine ⟨t i.val,he _,?_⟩
  have hv := congrArg (fun r => value p i 1 (e r)) ht
  change value p i 1 (e (∑ a ∈ W.support z, t a)) = _ at hv
  rw [map_sum,map_sum] at hv
  rw [← hv]
  symm
  apply Finset.sum_eq_single
  · intro a _ ha
    rw [value_apply,sq_eq_zero_iff]
    exact Classical.byContradiction fun hn => ha (at_one (he a) i hn)
  intro h
  unfold t w
  rw [show W.proj i.val z = 0 from W.zero_outside h,map_zero,map_zero,map_zero,map_zero]

theorem extract_top (x : R) (i : d.Λ) :
    ∃ y : R, Eigen d i.val (p.E (e y)) ∧
      p.E (e y) ∈ d.cartanPiece d.height (d.height i.val) ∧
      value p i 1 (e y) = value p i 1 (e x) := by
  obtain ⟨v,hv,he⟩ := extract_weight p hs x i
  obtain ⟨y,hy,hm⟩ := p.layer v (d.height i.val)
  refine ⟨y,?_,hy,?_⟩
  · intro t ht k g
    by_cases h : d.height k.val = d.height i.val
    · rw [hm k h,hv t ht]
    rw [hy k h,Pi.zero_apply,Pi.zero_apply,mul_zero]
  rw [value_apply,hm i rfl,← he,value_apply]

end
end PhaseTwo.GroundSection
