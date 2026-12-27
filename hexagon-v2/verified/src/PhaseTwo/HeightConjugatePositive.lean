import PhaseTwo.HeightConjugateMaximal
import PhaseTwo.HeightConjugateDimension

/-! # Recovery of the same positive root system on the extended torus -/

noncomputable section
namespace PhaseTwo.HeightConjugate
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {F : G.Flag} {d : F.Data}
    {L : Type} [Field L] [Algebra K L]

variable (L) [CharP K 2] [IsAlgClosed K] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A] (red : G.Reductive) (d : F.Data)

/-- Start with any Borel containing the half determined by the original
sum of positive coroots, and take its opposite for the extended torus. -/
def extendedFlag : (G.extendField L).Flag where
  rank := F.rank
  T := scalar_torus L F.T
  maximal := scalar_maximal L red F.maximal
  plus := (scalar_pair L red d).choose
  minus := (scalar_pair L red d).choose_spec.choose
  positive := (scalar_pair L red d).choose_spec.choose_spec.1
  negative := (scalar_pair L red d).choose_spec.choose_spec.2.1
  opposite := (scalar_pair L red d).choose_spec.choose_spec.2.2.1

theorem half_le : (scalar_torus L F.T).half d.twiceRho ≤ (extendedFlag L red d).plus :=
  (scalar_pair L red d).choose_spec.choose_spec.2.2.2

variable (e : (extendedFlag L red d).Data)

theorem roots_subset : e.roots ⊆ d.roots := by
  let h := red.extendField L
  let := h.domain
  have sep := (G.extendField L).separating_of_smooth h.smooth
  obtain ⟨rank,hr⟩ := root_structure L _ h _ e
  intro a ha
  obtain ⟨hn,v,_,hv,hw⟩ := (e.positive a).mp ha
  obtain ⟨p,hp⟩ := slice_ne hv
  have hs : a ∈ d.signedRoots :=
    (d.signed_roots red a).mpr ⟨hn,_,hp,slice_weight (T := F.T) sep hw p⟩
  rcases (d.mem_signedRoots a).mp hs with ht|ht
  · exact ht
  have ht' : 0 < Lattice.pair (-a) d.twiceRho :=
    (d.index_geometry red).1.positive _ ht
  let q := (rank.rootGroups hr).root a ha
  have hm : -a ∈ e.roots := by
    refine (e.positive _).mpr ⟨neg_ne_zero.mpr hn,q.minus.vector,q.minus.vector_in ?_,
      (rank.spaces hr).minus_nonzero ha,q.minus.vector_weight⟩
    intro t
    exact half_le L red d ((scalar_torus L F.T).rising_half _
      (q.minus.contracted _ ht' t).rising)
  exact (rank.support.signed.asymmetric ha hm).elim

theorem roots_eq : e.roots = d.roots := by
  apply Finset.eq_of_subset_of_card_le (roots_subset L red d e)
  obtain ⟨p,_⟩ := root_structure K G red F d
  obtain ⟨q,_⟩ := root_structure L _ (red.extendField L) _ e
  have he := lie_dimension G L
  rw [p.dimension,q.dimension] at he
  change F.rank + 2 * e.roots.card = F.rank + 2 * d.roots.card at he
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel he)).symm.le

end PhaseTwo.HeightConjugate
end
