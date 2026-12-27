import PhaseTwo.ManuscriptEarlySpecialTransvection
import PhaseTwo.ManuscriptEarlySpecialMaximal
import PhaseTwo.ManuscriptEarlySpecialReductive
import CharTwo.LocalFlagChoice

/-! # A flag containing the standard upper transvections -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open Polynomial
variable (K) {i j : I n}

theorem rises (h : i < j) (x : K) :
    trans K h.ne x ∈ (torus K n).rising (chamber n) := by
  let m := Lattice.pair (letter i - letter j) (chamber n)
  have hm : 0 < m := regular_difference h
  intro a
  obtain ⟨p,hp⟩ := trans_regular K h.ne a
  refine ⟨p.comp (X^m.toNat * C x),?_,fun z => ?_⟩
  · rw [eval_comp,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul,hp,trans_zero,
      Point.one_eval,Algebra.algebraMap_self_apply]
  rw [eval_comp,eval_mul,eval_pow,eval_X,eval_C,hp,Torus.flow_eq,diagonal_scaling,character_pair,
    ← Units.val_pow_eq_pow_val,← zpow_natCast,Int.toNat_of_nonneg hm.le]

variable (n : ℕ) [CharP K 2] [IsAlgClosed K] [NeZero n]

structure Standard where
  pos : Subgroup ((group K n).Point K)
  neg : Subgroup ((group K n).Point K)
  plus : (group K n).Borel pos
  minus : (group K n).Borel neg
  opposite : pos ⊓ neg = (torus K n).τ.range
  upper : ∀ {i j : I n} (h : i < j) (x : K), trans K h.ne x ∈ pos

def standard : Standard K n := by
  let := (reductive K n).domain
  let T := torus K n
  obtain ⟨B,hB,hb⟩ := Classical.indefiniteDescription _ (T.half_solvable (chamber n)).in_borel
  have ht := (T.torus_half (chamber n)).trans hb
  obtain ⟨D,hD,he⟩ := Classical.indefiniteDescription _
    (T.opposite_for_borel (reductive K n) (maximal K n) hB ht)
  exact ⟨B,D,hB,hD,he,fun h x => hb (T.rising_half _ (rises K h x))⟩

abbrev flag : (group K n).Flag :=
  ⟨n,torus K n,maximal K n,(standard K n).pos,(standard K n).neg,(standard K n).plus,
    (standard K n).minus,(standard K n).opposite⟩

def data : (flag K n).Data := Classical.choice ((flag K n).data_exists (reductive K n))

end
end PhaseTwo.Manuscript.Special
