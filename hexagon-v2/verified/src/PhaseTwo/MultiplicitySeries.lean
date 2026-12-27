import PhaseTwo.MultiplicityGrowth
import CharTwo.LocalChain

/-!
# Constructing prime chains from the order of growth

A maximal ideal among those with growth of degree at least d must
be a prime through the point. When d is positive a further cut at
the point produces a chain of length d starting at that prime.
-/
namespace PhaseTwo.Multiplicity
open CharTwo Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {m I J : Ideal R} {d n : ℕ} {a b : R}

variable [Algebra.FiniteType K R] [hm : m.IsMaximal]

theorem Rational.section_prime (h : Rational K m)
    (hg : ¬ Reaches (sectionLengths K m I) d 0) :
    ∃ p : PrimeSpectrum R, I ≤ p.asIdeal ∧ p.asIdeal ≤ m ∧
      ¬ Reaches (sectionLengths K m p.asIdeal) d 0 := by
  let := Algebra.FiniteType.isNoetherianRing K R
  let : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  let S : Set (Ideal R) := {J | I ≤ J ∧ ¬ Reaches (sectionLengths K m J) d 0}
  obtain ⟨J,⟨hJ,hgJ⟩,hmax⟩ := wellFounded_gt.has_min S ⟨I,le_rfl,hg⟩
  have hjm : J ≤ m := by
    by_contra hn
    exact hgJ (section_disjoint hn K)
  have cut (x : R) (hx : x ∉ J) :
      Reaches (sectionLengths K m (J ⊔ Ideal.span {x})) d 0 := by
    by_contra ht
    refine hmax _ ⟨hJ.trans le_sup_left,ht⟩ (lt_of_le_not_ge le_sup_left ?_)
    exact fun he => hx (he (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))))
  have hp : J.IsPrime := by
    refine ⟨ne_top_of_le_ne_top hm.ne_top hjm,?_⟩
    intro a b hab
    by_contra! he
    exact hgJ (h.section_product hab (cut a he.1) (cut b he.2))
  exact ⟨⟨J,hp⟩,hJ,hjm,hgJ⟩

theorem Rational.section_series (h : Rational K m)
    (hg : ¬ Reaches (sectionLengths K m I) d 0) :
    ∃ p : LTSeries (PrimeSpectrum R), p.length = d ∧
      I ≤ p.head.asIdeal ∧ p.last.asIdeal ≤ m := by
  induction d generalizing I with
  | zero =>
    obtain ⟨p,hi,hp,_⟩ := h.section_prime hg
    exact ⟨RelSeries.singleton _ p,rfl,hi,hp⟩
  | succ d ih =>
    obtain ⟨p,hi,hp,hg'⟩ := h.section_prime hg
    have hne : ¬ m ≤ p.asIdeal := by
      intro hmp
      apply hg'
      rw [le_antisymm hp hmp]
      exact section_at_point K m
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (m : Set R) ⊆ p.asIdeal from hne)
    obtain ⟨q,hq,hpq,hqm⟩ := ih (I := p.asIdeal ⊔ Ideal.span {x})
      (fun he => hg' (h.section_step _ hx he))
    have hlt : p < q.head := by
      refine lt_of_le_not_ge (le_sup_left.trans hpq) ?_
      intro he
      exact hx' (he (hpq (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))))
    refine ⟨q.cons p hlt,?_,?_,?_⟩
    · change 0 + q.length + 1 = d + 1
      rw [zero_add,hq]
    · rw [RelSeries.head_cons]; exact hi
    rw [RelSeries.last_cons]; exact hqm

theorem HasMultiplicity.le_dimension (h : Rational K m) {e : ℕ}
    (hg : HasMultiplicity K m d e) :
    ↑d ≤ ringKrullDim (Localization.AtPrime m) := by
  have he : ¬ Reaches (sectionLengths K m ⊥) d 0 := by
    rw [sectionLengths_bot]
    exact fun hz => (Nat.ne_of_gt hg.1) (Int.ofNat_inj.mp (hg.2.constant hz))
  obtain ⟨p,hp,_,hl⟩ := h.section_series he
  exact (Local.le_at_dim_iff m).mpr ⟨p,hp,hl⟩

end
end PhaseTwo.Multiplicity
