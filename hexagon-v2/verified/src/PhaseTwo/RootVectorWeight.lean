import PhaseTwo.NormalSplitProjection
import PhaseTwo.KernelFieldLie

/-! # Adjoint weights as opposite conjugation weights on coordinate functions -/

namespace PhaseTwo.RootVector
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
open CharTwo.Lattice
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
    {a b : F.P} {v : G.lie}

theorem kills (hv : F.T.Weight a v) (hne : b ≠ -a)
    {x : A} (hx : x ∈ d.weight G.conjugation.rep b) : v.val.lin x = 0 := by
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  have hp := (d.weights.mem_eig _).mp hx (F.T.τ t) ⟨t,rfl⟩
  change G.conjugation.rep.onPoints (F.T.τ t) x = F.T.χ b (F.T.τ t) • x at hp
  rw [AlgebraAction.act_rep,G.conjugation_act,F.T.χ_apply] at hp
  have he := congrArg (fun w : G.lie => w.val.lin x) (hv t⁻¹)
  rw [localAd,map_inv,inv_inv,Hom.tangent_apply,hp,map_smul,character_inv,
    ← character_neg] at he
  by_contra hn
  exact ht (Units.ext (mul_right_cancel₀ hn he))

theorem projected (hv : F.T.Weight a v) (x : A) :
    v.val.lin ((d.split G.conjugation.rep).proj (-a) x) = v.val.lin x := by
  let s := d.split G.conjugation.rep
  rw [← s.sum_proj x,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b = -a
  · rw [← h,s.proj_same (s.weight_proj b x)]
  rw [s.proj_other (Ne.symm h) (s.weight_proj b x),map_zero,kills d hv h (s.weight_proj b x)]

theorem of_projected
    (hv : ∀ x, v.val.lin ((d.split G.conjugation.rep).proj (-a) x) = v.val.lin x) :
    F.T.Weight a v := by
  intro t
  apply Subtype.ext
  apply Dual.ext
  intro x
  rw [localAd,Hom.tangent_apply,← G.conjugation_act,← AlgebraAction.act_rep,← map_inv,
    ← hv ((G.conjugation.rep.onPoints _) x),
    (d.split G.conjugation.rep).torus_proj (t := F.T.τ t⁻¹) ⟨t⁻¹,rfl⟩,map_smul,hv]
  change F.T.χ (-a) (F.T.τ t⁻¹) * v.val.lin x = (character a t : K) * v.val.lin x
  rw [F.T.χ_apply,character_neg,character_inv,inv_inv]
end
end PhaseTwo.RootVector
