import PhaseTwo.ManuscriptEarlySpecialNormalizer

/-! # The sign condition forces outer transpositions -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

theorem root_coordinates {a b i j : I n} (h : i ≠ j)
    (he : letter a - letter b = letter i - letter j) : a = i ∧ b = j := by
  have hv := pair_difference h
  rw [← he,sub_pair,pair_letter,pair_letter] at hv
  split_ifs at hv <;> first | omega | exact ⟨by assumption,by assumption⟩

def Ordered (σ : Equiv.Perm (I n)) : Prop :=
  ∀ i j, i < j → (σ i = i ∧ σ j = j) ∨ σ j < σ i

theorem ordered_of_signs (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] [NeZero n]
    {w : Lattice n ≃ₗ[ℤ] Lattice n} {σ : Equiv.Perm (I n)}
    (hp : ∀ j, w (letter j) = letter (σ j))
    (hs : ∀ a ∈ (data K n).roots, w a = a ∨ -w a ∈ (data K n).roots) : Ordered σ := by
  intro i j h
  have he := hs _ (positive K h)
  rw [map_sub,hp,hp,neg_sub] at he
  rcases he with hn|hn
  · exact Or.inl (root_coordinates h.ne hn)
  obtain ⟨a,b,hab,ha⟩ := (root_iff K _).mp hn
  obtain ⟨h1,h2⟩ := root_coordinates hab.ne ha
  exact Or.inr (by rw [h1,h2];exact hab)

namespace Ordered
variable {σ : Equiv.Perm (I n)} (hs : Ordered σ)
include hs

theorem left {i j : I n} (h : i < j) (hj : σ j ≠ j) : σ j < σ i :=
  (hs i j h).resolve_left (fun he => hj he.2)

theorem right {i j : I n} (h : i < j) (hi : σ i ≠ i) : σ j < σ i :=
  (hs i j h).resolve_left (fun he => hi he.1)

theorem rev {i : I n} (hi : σ i ≠ i) : σ i = i.rev := by
  have he : (Finset.Iio i).image σ = Finset.Ioi (σ i) := by
    ext j
    rw [Finset.mem_image,Finset.mem_Ioi]
    refine ⟨?_,fun h => ?_⟩
    · rintro ⟨k,hk,rfl⟩
      exact hs.left (Finset.mem_Iio.mp hk) hi
    obtain ⟨k,rfl⟩ := σ.surjective j
    refine ⟨k,Finset.mem_Iio.mpr ?_,rfl⟩
    rcases lt_trichotomy k i with h'|rfl|h'
    · exact h'
    · exact (lt_irrefl _ h).elim
    exact (lt_asymm h (hs.right h' hi)).elim
  have h := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ σ.injective,Fin.card_Iio,Fin.card_Ioi] at h
  apply Fin.ext
  rw [Fin.val_rev]
  have : (σ i).val < n+1 := (σ i).isLt
  omega

end Ordered

end
end PhaseTwo.Manuscript.Special
