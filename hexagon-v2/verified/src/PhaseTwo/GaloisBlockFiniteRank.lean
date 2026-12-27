import PhaseTwo.GaloisBlockFiniteEquiv
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # Cardinal and finite dimensions of finite sums, without ambient finiteness -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K M I : Type} [Field K] [AddCommGroup M] [Module K M]
    (p : I → Module.End K M)
    (idem : ∀ i, (p i).comp (p i) = p i)
    (orth : ∀ {i j}, i ≠ j → (p i).comp (p j) = 0)
    (sep : ∀ {x y}, (∀ i, p i x = p i y) → x = y)
    (fin : ∀ x, (Function.support fun i => p i x).Finite)


open Module
include idem orth

theorem finite_rank (S : Finset I) :
    Module.rank K (LinearMap.range (∑ j ∈ S, p j)) =
      ∑ j ∈ S, Module.rank K (LinearMap.range (p j)) := by
  rw [finite_range p idem orth]
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty,rank_bot,Finset.sum_empty]
  | @insert i S hi ih =>
    let U := S.sup (fun j => LinearMap.range (p j))
    have hd : Disjoint (LinearMap.range (p i)) U := by
      refine (independent p idem orth i).mono_right (Finset.sup_le fun j hj => ?_)
      exact le_iSup_of_le j (le_iSup_of_le (show j ≠ i from fun e => hi (e ▸ hj)) le_rfl)
    have he := Submodule.rank_sup_add_rank_inf_eq (LinearMap.range (p i)) U
    rw [hd.eq_bot,rank_bot,add_zero] at he
    rw [Finset.sup_insert,Finset.sum_insert hi,← ih]
    exact he

theorem finite_finite (S : Finset I) (h : ∀ j ∈ S, Module.Finite K (LinearMap.range (p j))) :
    Module.Finite K (LinearMap.range (∑ j ∈ S, p j)) := by
  rw [finite_range p idem orth]
  exact Module.Finite.iff_fg.mpr (Submodule.fg_finset_sup _ _
    (fun i hi => Module.Finite.iff_fg.mp (h i hi)))

theorem finite_finrank (S : Finset I) (h : ∀ j ∈ S, Module.Finite K (LinearMap.range (p j))) :
    finrank K (LinearMap.range (∑ j ∈ S, p j)) =
      ∑ j ∈ S, finrank K (LinearMap.range (p j)) := by
  let _ (j : S) : Module.Finite K (LinearMap.range (p j.val)) := h _ j.property
  rw [(finiteEquiv p idem orth S).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_attach S (fun i => finrank K (LinearMap.range (p i)))

include sep fin in
theorem total_rank : Module.rank K M = Cardinal.sum (fun j => Module.rank K (LinearMap.range (p j))) := by
  let U (i) := LinearMap.range (p i)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap U)
    (directSum_internal p idem orth sep fin)
  exact e.rank_eq.symm.trans (rank_directSum K _)
end
end PhaseTwo.GaloisBlock
