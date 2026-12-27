import PhaseTwo.ManuscriptEarlyLongPath

/-! # The second path coefficient on the lower end -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open CharTwo.Lattice
variable {i : r.I} {x y : G.lie}

theorem Frame.up_low (i : r.I) : r.shiftUp i (r.low i) = r.high i := by
  let t := r.root i
  have hh := r.F.T.tangent_weight_zero t.coroot_mem
  have hn := t.implements.adjoint t.plus.vector_weight
  rw [r.d.reflection_neg _ (r.hc.sub i.property)] at hn
  have hf := t.minus.vector_weight
  have hs := r.path_weight i hf (by rw [neg_pair,r.two]) 1
  have hu : r.F.T.Weight i.val (r.shiftUp i t.minus.vector) := by
    rw [hs.2]
    exact Grade.top_weight t hf
  have h₀ := ((r.d.positive _).mp (r.hc.sub i.property)).1
  have h₁ : i.val ≠ -i.val := by
    intro e
    have h := congrArg (fun x => pair x (r.d.coroot i.val)) e
    rw [neg_pair,r.two] at h
    contradiction
  have he := r.d.weightProj_other h₀ hh
  have hmul := hs.1
  rw [G.model.ad_symm,t.coroot_bracket (r.hc.sub i.property),one_smul,one_pow,one_smul] at hmul
  change r.d.weightProj i.val (localAd t.n t.plus.vector + localAd (t.plus.u 1) t.minus.vector +
    t.plus.vector) = 0 at he
  rw [hmul,map_add,map_add,map_add,map_add,r.d.weightProj_other h₁ hn,
    r.d.weightProj_other h₁ hf,r.d.weightProj_other h₀ hh,r.d.weightProj_same hu,
    r.d.weightProj_same t.plus.vector_weight,zero_add,zero_add,zero_add] at he
  rw [r.low_eq]
  exact add_right_cancel (he.trans (twice K t.plus.vector).symm)

theorem Frame.path_square (hx : x ∈ r.layer i (-2)) :
    G.model.ad x (r.shiftUp i x) = G.rsq (G.model.ad (r.high i) x) := by
  have h := (quadratic_compare (G := G) x (G.model.ad (r.high i) x) (r.shiftUp i x) 0 0
    (fun t => by
      rw [← r.path hx,localAd_sq,r.layer_square hx (.inr rfl),map_zero,smul_zero,
        smul_zero,zero_add,add_zero])).1
  exact add_left_cancel (h.trans (twice K _).symm)

variable [Algebra.FiniteType K B]

theorem Frame.up_equivariant (hx : x ∈ r.V) (i : r.I) (y : G.lie) :
    r.shiftUp i (G.model.ad x y) = G.model.ad x (r.shiftUp i y) := by
  let g := (r.root i).plus.u 1
  have he : localAd g x = x := by
    have h := r.up_fixed hx i
    change localAd g x - (x + G.model.ad (r.high i) x) = 0 at h
    rwa [G.model.ad_symm,r.V_high hx,add_zero,sub_eq_zero] at h
  change localAd g (G.model.ad x y) - (G.model.ad x y +
    G.model.ad (r.high i) (G.model.ad x y)) =
    G.model.ad x (localAd g y - (y + G.model.ad (r.high i) y))
  rw [← localAd_ad,he,map_sub,map_add,r.V_raise hx]

end
end PhaseTwo.Manuscript.Long
