import PhaseTwo.ManuscriptEarlySpecialPositive
import CharTwo.FlagComparison

/-! # Contraction detects the entries of both unipotent radicals -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n] {i j a b : I n}

open Polynomial

omit [CharP K 2] [IsAlgClosed K] [NeZero n] in
theorem scale_matrix (t : TorusPoints K n) (Y : MatrixN n K) (i j : I n) :
    ((diagonal t).val * Y * (diagonal t⁻¹).val) i j =
      (character (letter i - letter j) t : K) * Y i j := by
  change (Matrix.diagonal (fun k => (value t k).val) * Y *
    Matrix.diagonal (fun k => (value t⁻¹ k).val)) i j = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,sub_eq_add_neg,character_add,character_neg,
    ← character_letter,← character_letter,character_inv,Units.val_mul]
  ring

theorem strict_height (h : i < j) : 0 < (data K n).height (letter i - letter j) := by
  let := (reductive K n).domain
  obtain ⟨r,s⟩ := root_structure K (group K n) (reductive K n) (flag K n) (data K n)
  exact (r.spaces s).support.positive _ (positive K h)

theorem contracts : (data K n).ContractsBoth := by
  let := (reductive K n).domain
  obtain ⟨r,s⟩ := root_structure K (group K n) (reductive K n) (flag K n) (data K n)
  exact (r.rootGroups s).contracts (r.spaces s).support.positive

theorem contracted_entry {η : Lattice n} {u : (group K n).Point K}
    (hu : (flag K n).Contracts η u) (h : Lattice.pair (letter i - letter j) η ≤ 0) :
    points K n K u i j = (1 : MatrixN n K) i j := by
  obtain ⟨p,hp,he⟩ := hu (entry K n i j)
  rw [counit] at hp
  change p.eval 0 = (1 : MatrixN n K) i j at hp
  apply sub_eq_zero.mp
  apply poly_nonpositive (p - C ((1 : MatrixN n K) i j)) _ h
  · rw [eval_sub,eval_C,hp,sub_self]
  intro z
  rw [eval_sub,eval_C,he,zpow_zero,Units.val_one,one_mul]
  let t := cocharacter η z
  change ((torus K n).τ t * u * ((torus K n).τ t)⁻¹).eval (entry K n i j) - _ = _
  rw [← points_entry,map_mul,map_mul,← map_inv,torus_matrix,torus_matrix]
  change ((diagonal t).val * (points K n K u).val * (diagonal t⁻¹).val) i j - _ = _
  rw [scale_matrix,← character_pair]
  by_cases hij : i = j
  · subst j
    simp
  rw [Matrix.one_apply,ite_eq_right hij,sub_zero,sub_zero]

theorem upper {u : (group K n).Point K} (hu : u ∈ (flag K n).U) (h : j ≤ i) :
    points K n K u i j = (1 : MatrixN n K) i j := by
  apply contracted_entry K ((contracts K).upper _ hu)
  rcases h.eq_or_lt with rfl|hji
  · simp
  have hh := strict_height K hji
  rw [height,sub_pair] at hh
  rw [sub_pair]
  omega

theorem lower {u : (group K n).Point K} (hu : u ∈ (flag K n).Uminus) (h : i ≤ j) :
    points K n K u i j = (1 : MatrixN n K) i j := by
  apply contracted_entry K ((contracts K).lower _ hu)
  rcases h.eq_or_lt with rfl|hij
  · simp
  have hh := strict_height K hij
  rw [height] at hh
  simpa only [Lattice.pair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_nonpos] using hh.le

end
end PhaseTwo.Manuscript.Special
