import PhaseTwo.ManuscriptEarlySpecialSwap
import PhaseTwo.ManuscriptEarlySpecialLabel

/-! # The canonical permutation representative of the open label -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

variable {K} {x : Null (group K n)}
namespace Label
variable (a : Label K x)


theorem perm_inv : a.σ⁻¹ = a.σ := by
  apply inv_eq_of_mul_eq_one_right
  exact Equiv.Perm.ext a.hs.involutive

theorem perm_self : (permPt K a.σ)⁻¹ = permPt K a.σ := by
  rw [permPt,← map_inv,permMat_inv,a.perm_inv]

theorem perm_implements : (flag K n).Implements (permPt K a.σ) a.w.toLinearMap := by
  intro t
  obtain ⟨v,_,hv⟩ := a.hw t
  refine ⟨v,?_,hv⟩
  apply (points K n K).injective
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change points K n K ((permPt K a.σ)⁻¹ * (torus K n).τ t * _) i j =
    points K n K ((torus K n).τ v) i j
  have hh : character (a.w (letter i)) t = character (letter i) v := hv _
  rw [a.hp,character_letter,character_letter] at hh
  rw [permPt_conj_diag,a.perm_inv,torus_matrix,diagonal_apply,diagonal_apply,hh]
  simp only [a.σ.injective.eq_iff]

theorem conj_perm : IsConj (expPoint (reductive K n) x).val (permPt K a.σ) := by
  have hc : IsConj (expPoint (reductive K n) x).val
      (expPoint (reductive K n) (movePoint x a.g)).val :=
    isConj_iff.mpr ⟨a.g,(expPoint_equivariant (reductive K n) a.g x).symm⟩
  apply hc.trans
  exact conjugate_lifts (reductive K n) (data K n) a.hw a.perm_implements
    (inv_eq_of_mul_eq_one_right (by rw [← pow_two,(expPoint _ _).property])) a.perm_self

theorem conj_matrix :
    IsConj (points K n K (expPoint (reductive K n) x).val)
      (asInvolution (stair_square a.hs.bound)) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp a.conj_perm
  have hm := congrArg (points K n K) hg
  rw [map_mul,map_mul,map_inv,permPt,MulEquiv.apply_symm_apply] at hm
  have hc := isConj_iff.mpr ⟨_,hm⟩
  exact hc.trans (isConj_iff.mpr ⟨shear K a.hs.bound,by rw [swap_identity K a.hs,mul_inv_cancel_right]⟩)

end Label

end
end PhaseTwo.Manuscript.Special
