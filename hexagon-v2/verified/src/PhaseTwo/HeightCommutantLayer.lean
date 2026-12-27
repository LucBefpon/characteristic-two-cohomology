import PhaseTwo.HeightCommutantLinear

/-! # Geometric detection of the maximal-weight part of any Cartan section -/
namespace PhaseTwo.HeightCommutant
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem weight_layer (p : d.SectionData) (i : d.Λ) (z : d.Cartan)
    (hz : GroundSection.Eigen d i.val z) (hv : z.val.coeff i 1 = 0) :
    ∀ j : d.Λ, d.height j.val = d.height i.val → z.val.coeff j = 0 := by
  intro j hj
  let y := d.cartanFamily.incl j (d.cartanFamily.component j z)
  have hjj : y.val.coeff j = z.val.coeff j :=
    congrArg Subtype.val (d.cartanFamily.component_incl j (d.cartanFamily.component j z))
  have hko (k : d.Λ) (hk : k ≠ j) : y.val.coeff k = 0 :=
    congrArg Subtype.val (d.cartanFamily.component_other hk (d.cartanFamily.component j z))
  have hm : y ∈ d.cartanPiece d.height (d.height i.val) := by
    intro k hk
    exact hko k (fun h => hk (h.symm ▸ hj))
  have he : GroundSection.Eigen d i.val y := by
    intro t ht k g
    by_cases h : k = j
    · rw [h,hjj,hz t ht]
    rw [hko k h,Pi.zero_apply,Pi.zero_apply,mul_zero]
  rw [← hjj]
  refine GroundSection.top_zero p he hm j ?_
  rw [hjj]
  by_contra hn
  have h : i = j := Subtype.ext (GroundSection.at_one hz j hn)
  subst j
  exact hn hv

end
end PhaseTwo.HeightCommutant
