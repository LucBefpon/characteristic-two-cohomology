import PhaseTwo.ManuscriptEarlySpecialOrder

/-! # The moved indices form two equally long end intervals -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

def low (σ : Equiv.Perm (I n)) : Finset (I n) := Finset.univ.filter fun i => i < σ i
def pairs (σ : Equiv.Perm (I n)) := (low σ).card

theorem mem_low {σ : Equiv.Perm (I n)} {i : I n} : i ∈ low σ ↔ i < σ i := by simp [low]

namespace Ordered
variable {σ : Equiv.Perm (I n)} (hs : Ordered σ)
include hs

theorem lower_closed {i j : I n} (h : i < j) (hj : j < σ j) : i < σ i :=
  h.trans (hj.trans (hs.left h hj.ne'))

theorem left_iff (i : I n) : i < σ i ↔ i.val < pairs σ := by
  constructor
  · intro h
    have he : Finset.Iio i ⊂ low σ := by
      refine ⟨fun j hj => mem_low.mpr (hs.lower_closed (Finset.mem_Iio.mp hj) h),?_⟩
      intro he
      exact lt_irrefl i (Finset.mem_Iio.mp (he (mem_low.mpr h)))
    simpa only [pairs,Fin.card_Iio] using Finset.card_lt_card he
  contrapose!
  intro h
  have he : low σ ⊆ Finset.Iio i := by
    intro j hj
    rw [Finset.mem_Iio]
    by_contra! hj'
    rcases hj'.eq_or_lt with rfl|h'
    · exact h.not_gt (mem_low.mp hj)
    exact h.not_gt (hs.lower_closed h' (mem_low.mp hj))
  simpa only [pairs,Fin.card_Iio] using Finset.card_le_card he

theorem involutive (i : I n) : σ (σ i) = i := by
  by_cases hi : σ i = i
  · rw [hi,hi]
  rw [hs.rev (σ.injective.ne hi),hs.rev hi,Fin.rev_rev]

theorem right_iff (i : I n) : σ i < i ↔ i.rev.val < pairs σ := by
  rw [← hs.left_iff]
  constructor
  · intro h
    have he := (hs.rev h.ne).symm
    rw [he,hs.involutive]
    exact h
  intro h
  have he := hs.rev h.ne'
  rw [Fin.rev_rev] at he
  rw [← he,hs.involutive]
  exact h

theorem fixed_iff (i : I n) :
    σ i = i ↔ pairs σ ≤ i.val ∧ pairs σ ≤ i.rev.val := by
  rw [← not_lt,← not_lt,← hs.left_iff,← hs.right_iff]
  exact ⟨fun h => by rw [h];simp,fun h => le_antisymm (le_of_not_gt h.1) (le_of_not_gt h.2)⟩

theorem bound : 2 * pairs σ ≤ n+1 := by
  by_contra! h
  let i : I n := ⟨n/2,by omega⟩
  have hi : i.val = n/2 := rfl
  have hv := Fin.val_rev i
  exact lt_asymm ((hs.left_iff i).mpr (by omega)) ((hs.right_iff i).mpr (by omega))

theorem exists_fixed (h : 2 * pairs σ < n+1) : ∃ i, σ i = i := by
  let i : I n := ⟨n/2,by omega⟩
  have hi : i.val = n/2 := rfl
  have hv := Fin.val_rev i
  exact ⟨i,(hs.fixed_iff i).mpr ⟨by omega,by omega⟩⟩

end Ordered

end
end PhaseTwo.Manuscript.Special
