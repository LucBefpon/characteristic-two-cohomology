import PhaseTwo.ManuscriptEarlySpecialMonomial
import PhaseTwo.RepMovingPoint

/-! # Every square-zero orbit is classified by ordinary matrix rank -/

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

abbrev rk {K : Type} [Field K] [CharP K 2] (x : Null (group K n)) :=
  (tangent K n x.val).rank

def rep {s : ℕ} (h : 2*s ≤ n+1) : Null (group K n) :=
  ⟨nullVector (Y := stair K n s) (stair_square h),nullVector_square _⟩

omit [IsAlgClosed K] [NeZero n] in
theorem rep_matrix {s : ℕ} (h : 2*s ≤ n+1) : tangent K n (rep K h).val = stair K n s :=
  tangent_nullVector _

omit [IsAlgClosed K] [NeZero n] in
theorem rep_rank {s : ℕ} (h : 2*s ≤ n+1) : rk (rep K h) = s := by
  rw [rk,rep_matrix,stair_rank h]

omit [IsAlgClosed K] [NeZero n] in
theorem rank_move (x : Null (group K n)) (g : (group K n).Point K) :
    rk (movePoint x g) = rk x := by
  change (tangent K n ((conjugate g⁻¹).tangent x.val)).rank = _
  rw [lie_conj_inv,Matrix.rank_mul_eq_left_of_det_ne_zero _ _ ((determinant _).trans_ne one_ne_zero),
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ ((determinant _).trans_ne one_ne_zero)]

namespace Label
variable {K} {x : Null (group K n)} (a : Label K x)

theorem representative : ∃ g : (group K n).Point K, movePoint x g = rep K a.hs.bound := by
  obtain ⟨m,hm⟩ := isConj_iff.mp a.conj_matrix
  let g := (points K n K).symm m
  refine ⟨g,?_⟩
  have he : (points K n K (expPoint (reductive K n) (movePoint x g)).val).val =
      1 + stair K n (pairs a.σ) := by
    have heq : (expPoint (reductive K n) (movePoint x g)).val =
        g * (expPoint (reductive K n) x).val * g⁻¹ :=
      expPoint_equivariant (reductive K n) g x
    rw [heq,map_mul,map_mul,map_inv]
    dsimp only [g]
    rw [MulEquiv.apply_symm_apply,hm]
    rfl
  rw [matrix_exp] at he
  apply Subtype.ext
  apply tangent_injective
  rw [rep_matrix]
  exact add_left_cancel he

theorem rank : rk x = pairs a.σ := by
  obtain ⟨g,hg⟩ := a.representative
  rw [← rank_move K x g,hg,rep_rank]

end Label

theorem rank_bound (x : Null (group K n)) : 2 * rk x ≤ n+1 := by
  obtain ⟨a⟩ := label K x
  rw [a.rank]
  exact a.hs.bound

theorem reaches (x : Null (group K n)) {s : ℕ} (h : 2*s ≤ n+1) (he : rk x = s) :
    ∃ g : (group K n).Point K, movePoint x g = rep K h := by
  obtain ⟨a⟩ := label K x
  rw [a.rank] at he
  subst s
  exact a.representative

theorem orbit_iff (x y : Null (group K n)) :
    (∃ g, movePoint x g = y) ↔ rk x = rk y := by
  constructor
  · rintro ⟨g,rfl⟩
    exact (rank_move K x g).symm
  intro h
  obtain ⟨g,hg⟩ := reaches K x (rank_bound K y) h
  obtain ⟨b,hb⟩ := reaches K y (rank_bound K y) rfl
  refine ⟨b⁻¹ * g,?_⟩
  change CharTwo.AstraSprint.Lines.tr x (b⁻¹ * g) = y
  rw [← tr_mul,show CharTwo.AstraSprint.Lines.tr x g = CharTwo.AstraSprint.Lines.tr y b from
    hg.trans hb.symm,tr_cancel]

end
end PhaseTwo.Manuscript.Special
