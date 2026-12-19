import CharTwo.SymbolBiOrderRows
import CharTwo.SymbolBiOrderAction

/-!
# Refining a finite row by its individual labels

This module applies equally to a height quotient and to its inverse
image in the filtered module. Every ordering of the given labels is
allowed. All steps use the usual regular sections of the opposite Borel.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
  (d : F.Data) (V : G.Representation M)

/-- A block in a good filtration whose complete quotient is a prescribed
finite direct sum. Its map is into the full space of labelled sections. -/
structure SectionBlock (L T : Submodule K M) (S : Finset d.Λ) where
  le : L ≤ T
  stable : Symbol.Weights.Stable V.onPoints T
  row : T →ₗ[K] d.SectionSum
  range : row.range = d.sectionSupport S
  kernel : ∀ x : T, row x = 0 ↔ x.val ∈ L
  action : ∀ (g : G.Point K) (x : T) (i : d.Λ),
    row ⟨V.onPoints g x.val,stable g x.val x.property⟩ i = inducedAct d.weights i.val g (row x i)

/-- A single costandard quotient of a rational module. -/
def SectionFactor (i : d.Λ) (L T : Submodule K M) : Prop :=
  L ≤ T ∧ ∃ ht : Symbol.Weights.Stable V.onPoints T,
    ∃ f : T →ₗ[K] d.nabla i.val, Function.Surjective f ∧ (∀ x, f x = 0 ↔ x.val ∈ L) ∧
    ∀ (g : G.Point K) (x : T),
      f ⟨V.onPoints g x.val,ht g x.val x.property⟩ = inducedAct d.weights i.val g (f x)

def SectionStep (P : d.Λ → Prop) (L T : Submodule K M) : Prop :=
  (L = T ∧ Symbol.Weights.Stable V.onPoints T) ∨ ∃ i, P i ∧ d.SectionFactor V i L T

variable {d V} {P : d.Λ → Prop} {L T : Submodule K M} {S : Finset d.Λ}

theorem SectionStep.le (h : d.SectionStep V P L T) : L ≤ T := by
  rcases h with ⟨e,_⟩ | ⟨_,_,h⟩
  · exact e.le
  · exact h.1

theorem SectionStep.stable (h : d.SectionStep V P L T) :
    Symbol.Weights.Stable V.onPoints T := by
  rcases h with ⟨_,h⟩ | ⟨_,_,h⟩
  · exact h
  · exact h.2.choose

namespace SectionBlock
variable (p : d.SectionBlock V L T S)

def part (U : Finset d.Λ) : Submodule K M :=
  ((d.sectionSupport U).comap p.row).map T.subtype

theorem mem_part (U : Finset d.Λ) (x : M) :
    x ∈ p.part U ↔ ∃ hx : x ∈ T, ∀ i ∉ U, p.row ⟨x,hx⟩ i = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,(d.mem_sectionSupport U _).mp hx⟩
  · rintro ⟨hx,h⟩
    exact ⟨⟨x,hx⟩,(d.mem_sectionSupport U _).mpr h,rfl⟩

theorem part_le (U : Finset d.Λ) : p.part U ≤ T :=
  fun x hx => ((p.mem_part U x).mp hx).choose

theorem part_mono {U W : Finset d.Λ} (h : U ⊆ W) : p.part U ≤ p.part W := by
  intro x hx
  obtain ⟨hx,he⟩ := (p.mem_part U _).mp hx
  exact (p.mem_part W _).mpr ⟨hx,fun i hi => he i (fun hm => hi (h hm))⟩

theorem part_stable (U : Finset d.Λ) : Symbol.Weights.Stable V.onPoints (p.part U) := by
  intro g x hx
  obtain ⟨hx,he⟩ := (p.mem_part U _).mp hx
  refine (p.mem_part U _).mpr ⟨p.stable g _ hx,fun i hi => ?_⟩
  rw [p.action g ⟨x,hx⟩,he i hi]
  exact map_zero (inducedAct d.weights i.val g)

theorem part_empty : p.part ∅ = L := by
  ext x
  rw [p.mem_part]
  constructor
  · rintro ⟨hx,he⟩
    exact (p.kernel ⟨x,hx⟩).mp (DirectSum.ext fun i => he i (Finset.notMem_empty _))
  · intro hx
    refine ⟨p.le hx,fun i _ => ?_⟩
    rw [(p.kernel ⟨x,p.le hx⟩).mpr hx]
    rfl

theorem part_full : p.part S = T := by
  apply le_antisymm (p.part_le S)
  intro x hx
  exact (p.mem_part _ _).mpr ⟨hx,(d.mem_sectionSupport _ _).mp
    (p.range ▸ LinearMap.mem_range_self p.row ⟨x,hx⟩)⟩

def entry (U : Finset d.Λ) (i : d.Λ) : p.part U →ₗ[K] d.nabla i.val :=
  (DirectSum.component K _ d.cartanFamily.coefficient i).comp
    (p.row.comp (Submodule.inclusion (p.part_le U)))

theorem entry_val (U : Finset d.Λ) (i : d.Λ) (x : p.part U) :
    p.entry U i x = p.row ⟨x.val,p.part_le U x.property⟩ i := rfl

theorem entry_surjective (U : Finset d.Λ) (i : d.Λ) (hi : i ∈ S) (hu : i ∈ U) :
    Function.Surjective (p.entry U i) := by
  intro y
  have hr : d.sectionEntry i y ∈ p.row.range := p.range.symm ▸ d.support_entry hi y
  obtain ⟨x,hx⟩ := hr
  have hm : x.val ∈ p.part U :=
    (p.mem_part U _).mpr ⟨x.property,(d.mem_sectionSupport U (p.row x)).mp
      (hx.symm ▸ d.support_entry hu y)⟩
  refine ⟨⟨x.val,hm⟩,?_⟩
  change p.row x i = y
  rw [hx,d.sectionEntry_same]

theorem factor (U : Finset d.Λ) (i : d.Λ) (hi : i ∈ S) (hu : i ∉ U) :
    d.SectionFactor V i (p.part U) (p.part (insert i U)) := by
  let W := insert i U
  refine ⟨p.part_mono (Finset.subset_insert i U),p.part_stable W,
    p.entry W i,p.entry_surjective W i hi (Finset.mem_insert_self i U),?_,?_⟩
  · intro x
    rw [p.entry_val,p.mem_part]
    obtain ⟨hx,he⟩ := (p.mem_part W _).mp x.property
    refine ⟨fun hz => ⟨hx,fun j hj => ?_⟩,fun ⟨_,hk⟩ => hk i hu⟩
    by_cases e : j = i
    · subst j
      exact hz
    exact he j (by simp [W,e,hj])
  · intro g x
    exact p.action g ⟨x.val,p.part_le W x.property⟩ i

include p in
theorem chain (h : ∀ i ∈ S, P i) : Chain (d.SectionStep V P) L T := by
  suffices ∀ U ⊆ S, Chain (d.SectionStep V P) (p.part ∅) (p.part U) by
    simpa only [p.part_empty,p.part_full] using this S (Finset.Subset.refl S)
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun _ => Chain.refl _
  | insert i U hi ih =>
    intro hU
    have hm := hU (Finset.mem_insert_self i U)
    exact (ih ((Finset.subset_insert i U).trans hU)).snoc
      (Or.inr ⟨i,h i hm,p.factor U i hm hi⟩)

end SectionBlock
end CharTwo.AffineGroup.Flag.Data
