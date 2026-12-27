import TargetBridgePatch

/-! Assemble the actual supplied-sheaf Cover. Index by points so that
no finiteness or compactness is required for the construction. -/
namespace TargetBridge.Generic
open TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

variable {K Y : Type} [Field K] [TopologicalSpace Y] {P : LRS K Y} (g : Generic P)
    (h : LocallyFT P)

def T (y : Y) : Subalgebra K g.E := (h.nb y).chart.image g ⟨y,(h.nb y).mem⟩

variable [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)]

instance frac (y : Y) : IsFractionRing (g.T h y) g.E := by
  let D := h.nb y
  let := D.chart.domain ⟨y, D.mem⟩
  exact D.chart.image_fraction g ⟨y, D.mem⟩

instance finite (y : Y) : Algebra.FiniteType K (g.T h y) := by
  let D := h.nb y
  let := D.chart.domain ⟨y, D.mem⟩
  exact D.chart.image_ft g ⟨y, D.mem⟩

instance normal [∀ y, IsIntegrallyClosed (P.stalk y)] (y : Y) :
    IsIntegrallyClosed (g.T h y) := by
  let D := h.nb y
  let := D.chart.domain ⟨y, D.mem⟩
  let := D.chart.normal
  exact D.chart.image_normal g ⟨y, D.mem⟩

def chart (i : Y) : Chart P (g.T h i) (h.nb i).dom := by
  let D := h.nb i
  letI := D.chart.domain ⟨i, D.mem⟩
  exact D.chart.change (D.chart.imageIso g ⟨i, D.mem⟩).symm

theorem value (i : Y) (m : ((h.nb i).dom : Set Y).Nonempty) (a : g.T h i) :
    g.sheaf.gen m ((g.chart h i).coord a) = (a : g.E) := by
  let D := h.nb i
  let := D.chart.domain ⟨i, D.mem⟩
  exact D.chart.image_value g ⟨i, D.mem⟩ a

def cover : g.sheaf.Cover (g.T h) where
  dom i := (h.nb i).dom
  patch i := asPatch g (g.chart h i) (g.value h i) h
  onto i := (g.chart h i).spec.surjective
  covers y := ⟨y, (h.nb y).mem⟩

theorem chart_point (i : Y) (p : PrimeSpectrum (g.T h i)) :
    ((g.cover h).charts i).pt p = ((g.chart h i).spec.symm p).val := by
  let e := ((g.cover h).patch i).homeo ((g.cover h).onto i)
  have he : e.symm p = (g.chart h i).spec.symm p := e.injective
    ((e.apply_symm_apply p).trans ((g.chart h i).spec.apply_symm_apply p).symm)
  exact congrArg Subtype.val he

theorem chart_domain (i : Y) : ((g.cover h).charts i).domain = (h.nb i).dom := by
  apply SetLike.ext
  intro y
  constructor
  · rintro ⟨p, rfl⟩
    rw [g.chart_point]
    exact ((g.chart h i).spec.symm p).property
  · intro hy
    refine ⟨(g.chart h i).spec ⟨y,hy⟩, ?_⟩
    rw [g.chart_point, Homeomorph.symm_apply_apply]

theorem finite_subcover [CompactSpace Y] :
    ∃ I : Finset Y, ∀ y, ∃ i ∈ I, y ∈ (g.cover h).dom i := by
  obtain ⟨I, hi⟩ := isCompact_univ.elim_finite_subcover
    (fun i => ((g.cover h).dom i : Set Y)) (fun i => ((g.cover h).dom i).isOpen)
    (fun y _ => Set.mem_iUnion.mpr ((g.cover h).covers y))
  refine ⟨I, fun y => ?_⟩
  obtain ⟨i, m, hy⟩ := Set.mem_iUnion₂.mp (hi (Set.mem_univ y))
  exact ⟨i, m, hy⟩

#print axioms frac
#print axioms finite
#print axioms normal
#print axioms cover
#print axioms chart_point
#print axioms chart_domain
#print axioms finite_subcover

end
end TargetBridge.Generic
