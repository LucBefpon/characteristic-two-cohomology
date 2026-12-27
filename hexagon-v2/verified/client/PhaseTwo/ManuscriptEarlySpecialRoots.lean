import PhaseTwo.ManuscriptEarlySpecialTriangular
import CharTwo.DegreeTableA

/-! # Positive roots are precisely the increasing coordinate differences -/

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

theorem root_iff (x : Lattice n) :
    x ∈ (data K n).roots ↔ ∃ i j : I n, i < j ∧ x = letter i - letter j := by
  constructor
  · intro hx
    obtain ⟨hx0,v,_,hv,hw⟩ := ((data K n).positive _).mp hx
    obtain ⟨r,s⟩ := root_structure K (group K n) (reductive K n) (flag K n) (data K n)
    let := (reductive K n).domain
    have hp := (r.spaces s).support.positive _ hx
    obtain ⟨i,j,hij⟩ : ∃ i j, tangent K n v i j ≠ 0 := by
      by_contra! hn
      apply hv
      apply tangent_injective
      rw [map_zero]
      ext i j
      exact hn i j
    have he : x = letter i - letter j := by
      by_contra h
      obtain ⟨t,ht⟩ := Lattice.separate (K := K) h
      have hm := congrArg (tangent K n) (hw t)
      rw [lie_conj_inv,map_smul] at hm
      change (points K n K ((torus K n).τ t)).val * _ *
          (points K n K ((torus K n).τ t)⁻¹).val = _ at hm
      rw [← map_inv,torus_matrix,torus_matrix] at hm
      have hm' := congrArg (fun Y : MatrixN n K => Y i j) hm
      rw [scale_matrix,Matrix.smul_apply,smul_eq_mul] at hm'
      exact ht (Units.ext (mul_right_cancel₀ hij hm'.symm))
    refine ⟨i,j,?_,he⟩
    rcases lt_trichotomy i j with h|rfl|h
    · exact h
    · exact (hx0 (by rw [he,sub_self])).elim
    have hn := strict_height K h
    rw [he,height,sub_pair] at hp
    rw [height,sub_pair] at hn
    omega
  rintro ⟨i,j,h,rfl⟩
  exact positive K h

end
end PhaseTwo.Manuscript.Special
