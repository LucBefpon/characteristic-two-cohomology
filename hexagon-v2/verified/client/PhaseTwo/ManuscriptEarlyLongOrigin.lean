import PhaseTwo.ManuscriptEarlyLongDerivatives

/-! # The derivative of the lifted numerator at the origin -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype J] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

variable (m : W →ₗ[K] G.lie) (B : I → Block G W)
open scoped Classical
variable {R ι : Type} [CommRing R] [Algebra K R] {x : R →ₐ[K] K}
    {v : ι → tangentSpace x} {z : (R →ₐ[K] K) → W} {dz : ι → W}

theorem deriv_common (hz : DAt v z dz) :
    ∃ d, DAt v (fun t => common B (z t)) d := by
  obtain ⟨d,hd,_⟩ := deriv_prod (fun i => deriv_den (B i) hz) Finset.univ
  exact ⟨d,hd⟩

theorem deriv_row_zero (hz : DAt v z dz) (hz₀ : z x = 0) (i : I) :
    DAt v (fun t => row m B i (z t)) (fun j => (B i).part (dz j)) := by
  obtain ⟨_,hd⟩ := deriv_common B hz
  obtain ⟨_,he,_⟩ := deriv_prod (fun j => deriv_den (B j) hz) (Finset.univ.erase i)
  have hk := (hd.smul he).smul (deriv_num (B i) m hz)
  have h := (hd.square.smul (deriv_lower (B i) hz)).add (hk.smul (deriv_upper (B i) hz))
  refine h.congr (fun _ => rfl) (fun j => ?_)
  change (common B (z x))^2 • (B i).lower (dz j) + (0 : K) • _ +
    ((common B (z x) * rest B i (z x) * (B i).num m (z x)) • _ +
      ((common B (z x) * rest B i (z x)) • _ + _ • (B i).num m (z x)) • (B i).U (z x)) = _
  rw [hz₀,common_zero,rest_zero,Block.U_zero,Block.num_zero,map_zero,G.model.ad_symm 0,
    map_zero,map_zero,add_zero,smul_zero,add_zero,one_pow,one_smul,zero_smul,add_zero,
    one_mul,mul_zero,zero_smul,zero_add,one_smul,Block.part_apply]

theorem deriv_lift_zero (hz : DAt v z dz) (hz₀ : z x = 0) :
    DAt v (fun t => lift m B (z t)) (fun j => representative m B (dz j)) := by
  obtain ⟨_,hd⟩ := deriv_common B hz
  have h := (hd.square.smul (hz.lin m)).add
    (DAt.sum Finset.univ (fun i _ => deriv_row_zero m B hz hz₀ i))
  refine h.congr (fun _ => rfl) (fun j => ?_)
  rw [hz₀,common_zero,one_pow,one_smul,zero_smul,add_zero,representative,LinearMap.add_apply,
    LinearMap.sum_apply]

end
end PhaseTwo.Manuscript.Long
