import PhaseTwo.ManuscriptEarlySpecialFundamental

/-! # The standard flag has simply connected root datum of type A -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.DegreeTable CharTwo.AffineGroup.Flag.Data

theorem adjacent_injective : Function.Injective (adjacent (n := n)) := by
  intro i j h
  have he := pair_adjacent i j
  rw [h,pair_adjacent] at he
  by_contra hn
  simp only [cartanA,ite_true,ite_eq_right hn] at he
  split at he <;> omega

variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

def indexSimple : Fin n ≃ simpleRoots (data K n).roots :=
  Equiv.ofBijective (fun i => ⟨adjacent i,(simple_iff K _).mpr ⟨i,rfl⟩⟩) (by
    constructor
    · exact fun _ _ h => adjacent_injective (congrArg Subtype.val h)
    intro x
    obtain ⟨i,hi⟩ := (simple_iff K x.val).mp x.property
    exact ⟨i,Subtype.ext hi.symm⟩)

def type (n : ℕ) [NeZero n] : HasType (data K n) (typeA n) where
  simpleEquiv := indexSimple K
  cartan i j := by
    change Lattice.pair (adjacent i) ((data K n).coroot (letter j.castSucc - letter j.succ)) = _
    rw [coroot_eq K Fin.castSucc_lt_succ,pair_adjacent]
    rfl

def simply (n : ℕ) [NeZero n] : SimplyConnected (type K n) where
  omega := fundamental
  pair_omega i j := by
    change Lattice.pair (first n (i.val+1)) ((data K n).coroot (letter j.castSucc - letter j.succ)) = _
    rw [coroot_eq K Fin.castSucc_lt_succ,pair_first]
    simp only [Fin.val_castSucc,Fin.val_succ,Fin.ext_iff]
    split_ifs <;> omega
  span_omega := fundamental_span

end
end PhaseTwo.Manuscript.Special
