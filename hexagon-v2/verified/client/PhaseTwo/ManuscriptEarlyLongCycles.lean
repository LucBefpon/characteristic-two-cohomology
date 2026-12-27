import PhaseTwo.ManuscriptEarlyLongDerivatives

/-! # The toral error coefficients and block denominators are cycles -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

variable {m : W →ₗ[K] G.lie} {B : I → Block G W}
    (s : Blocks m B hy P)
open scoped Classical
variable {R ι : Type} [CommRing R] [Algebra K R] {x : R →ₐ[K] K}
    {v : ι → tangentSpace x} {z : (R →ₐ[K] K) → W} {dz : ι → W}

theorem self_bracket (u : G.lie) : G.model.ad u u = 0 := by
  apply G.model.inj
  rw [G.model.incl_ad,twice K,map_zero]

namespace Blocks
include s

theorem error_cycle (w : W) : G.model.ad (m w) (m (P.sq w)) = 0 := by
  have h : G.model.ad (m w) (G.rsq (m w)) = 0 := by
    rw [← G.model_rsq,G.model.ad_square,self_bracket,map_zero]
  rw [s.error,map_add,map_sum] at h
  simpa only [map_smul,s.central,smul_zero,Finset.sum_const_zero,add_zero] using h

theorem num_cycle (hz : DAt v z (fun _ => P.sq (z x))) (i : I) :
    DAt v (fun t => (B i).num m (z t)) (fun _ => 0) := by
  refine (deriv_num (B i) m hz).congr (fun _ => rfl) (fun j => ?_)
  rw [s.end_cycle,s.error_cycle,map_zero,zero_add]

theorem den_cycle (hz : DAt v z (fun _ => P.sq (z x))) (i : I) :
    DAt v (fun t => (B i).den (z t)) (fun _ => 0) := by
  refine (deriv_den (B i) hz).congr (fun _ => rfl) (fun j => ?_)
  rw [s.lower_cycle,s.upper_cycle,add_comm,← G.model.ad_ad,
    ← (B i).den_eq _ (s.mixed (z x) i),map_smul,s.central,smul_zero,map_zero]

theorem prod_cycle (hz : DAt v z (fun _ => P.sq (z x))) (S : Finset I) :
    DAt v (fun t => ∏ i ∈ S, (B i).den (z t)) (fun _ => 0) := by
  obtain ⟨_,hd,he⟩ := deriv_prod (fun i => s.den_cycle hz i) S
  exact hd.congr (fun _ => rfl) (fun j => he j (fun _ => rfl))

theorem coeff_cycle (hz : DAt v z (fun _ => P.sq (z x))) (i : I) :
    DAt v (fun t => coefficient m B i (z t)) (fun _ => 0) := by
  have h := (s.prod_cycle hz Finset.univ).smul (s.prod_cycle hz (Finset.univ.erase i))
  refine (h.smul (s.num_cycle hz i)).congr (fun _ => rfl) (fun _ => ?_)
  simp only [smul_zero,zero_smul,zero_add]

end Blocks

end
end PhaseTwo.Manuscript.Long
