import CharTwo.LocalGradeStep

/-!
# Separation of the full triangular family

The list of factors is obtained recursively. At each step all the
degree-one factors precede the highest-root factor. Every positive root
occurs, and the summands indexed by the cascade give independent unit
coordinates. Separation concerns actual points in the adjoint orbit.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    {d : F.Data} {S C : Finset F.P} (p : d.RootGroups)

namespace RootGroups

theorem partial_separate (hp : ∀ a (ha : a ∈ d.roots), (p.root a ha).plus.vector ≠ 0)
    (hm : ∀ a (ha : a ∈ d.roots), (p.root a ha).minus.vector ≠ 0)
    (hc : Cascade d.coroot S C) (hS : d.Subsystem S) :
    ∃ l : List ↥d.roots, (∀ i ∈ l, i.val ∈ S) ∧
      ∀ (z t : ↥d.roots → K) (s u : F.P → Kˣ),
        localAd (p.factors l z) (p.partialSum C s) =
          localAd (p.factors l t) (p.partialSum C u) →
        (∀ i : ↥d.roots, i.val ∈ S → z i = t i) ∧ ∀ b ∈ C, s b = u b := by
  classical
  induction hc with
  | empty => exact ⟨[],by simp⟩
  | @step S C a ha hc ih =>
    let g : d.Grade S a := ⟨hS,ha⟩
    obtain ⟨q,hq,hq'⟩ := ih (hS.perp a)
    let L := Finset.univ.filter (Grade.One d S a)
    have hL : ∀ i ∈ L.toList, Grade.One d S a i :=
      fun _ hi => (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    refine ⟨L.toList ++ g.idx :: q,?_,?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact (hL i h).1
      rcases List.mem_cons.mp h with rfl | h
      · exact ha.1
      exact (Finset.mem_filter.mp (hq i h)).1
    intro z t s u h
    obtain ⟨h₀,h₁,h₂,h₃⟩ := g.step p hp hm hL L.nodup_toList hq hc.subset h
    obtain ⟨h₄,h₅⟩ := hq' z t s u h₃
    constructor
    · intro i hi
      by_cases he : i.val = a
      · rw [show i = g.idx from Subtype.ext he]
        exact h₂
      by_cases hn : Lattice.pair i.val (d.coroot a) = 0
      · exact h₄ i (Finset.mem_filter.mpr ⟨hi,hn⟩)
      have h₆ := g.nonneg hi
      have h₇ := g.one hi he
      exact h₁ i (Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hi,by omega⟩))
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | h
      · exact h₀
      exact h₅ _ h

theorem separate_of_nonzero (hs : d.RootSupport)
    (hp : ∀ a (ha : a ∈ d.roots), (p.root a ha).plus.vector ≠ 0)
    (hm : ∀ a (ha : a ∈ d.roots), (p.root a ha).minus.vector ≠ 0) :
    ∃ l : List ↥d.roots, p.Separate l p.vectors := by
  classical
  obtain ⟨l,_,h⟩ := p.partial_separate hp hm d.recursion hs.subsystem
  let ext (c : ↥d.cascade → Kˣ) (a : F.P) := if ha : a ∈ d.cascade then c ⟨a,ha⟩ else 1
  have he (c : ↥d.cascade → Kˣ) : d.weighted p.vectors c = p.partialSum d.cascade (ext c) := by
    rw [weighted,partialSum,← Finset.sum_coe_sort d.cascade]
    exact Finset.sum_congr rfl fun i _ => by rw [show ext c i.val = c i from dite_eq_left i.property]
  refine ⟨l,?_⟩
  intro z t s u hh
  rw [he,he] at hh
  obtain ⟨h₁,h₂⟩ := h _ _ _ _ hh
  refine ⟨funext fun i => h₁ i i.property,funext fun i => ?_⟩
  simpa only [ext,dite_eq_left i.property] using h₂ i i.property

theorem separate (hs : d.RootSupport) (hr : d.NoDouble) :
    ∃ l : List ↥d.roots, p.Separate l p.vectors :=
  p.separate_of_nonzero hs (fun _ ha => (p.root _ ha).plus_vector hs hr ha)
    (fun _ ha => (p.root _ ha).minus_vector hs hr ha)

end RootGroups
end
end CharTwo.AffineGroup.Flag.Data
