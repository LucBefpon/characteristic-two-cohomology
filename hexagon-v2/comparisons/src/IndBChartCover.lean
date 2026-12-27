import IndBPrincipal
import IndBLineAtlas

/-!
A single finite set of translates gives a Zariski cover on every affine.
Refine the pullback of this cover by finitely many principal opens, with
arbitrary test rings throughout.
-/
noncomputable section
namespace IndB.Cell
open CharTwo CharTwo.AffineGroup Principal
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}
  (i : U.Hom G) {j : D.Hom G} (hj : j.ClosedImmersion)

structure Atlas where
  tags : Finset (G.Point K)
  refine : ∀ {R : Type} [CommRing R] [Algebra K R] (q : FlagSpace hj R),
    ∃ s : Finset R, Ideal.span (Set.range (fun a : s => a.val)) = ⊤ ∧
      ∀ a : s, ∃ (t : tags) (u : U.Point (Localization.Away a.val)),
        q.res (loc K a.val) = chart i hj t.val u

variable {i} [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  [Algebra.FiniteType K C] (h : OpenCell i j)

theorem refinement (L : Finset (G.Point K)) (q : FlagSpace hj R)
    (hc : (⨆ t ∈ L, chartIdeal hj h t q) = ⊤) :
    ∃ s : Finset R, Ideal.span (Set.range (fun a : s => a.val)) = ⊤ ∧
      ∀ a : s, ∃ (t : L) (u : U.Point (Localization.Away a.val)),
        q.res (loc K a.val) = chart i hj t.val u := by
  let W : Set R := {a | ∃ t ∈ L, a ∈ chartIdeal hj h t q}
  have he : Ideal.span W = ⊤ := by
    apply top_unique
    rw [←hc]
    refine iSup_le fun t => iSup_le fun ht => ?_
    exact fun a ha => Ideal.subset_span (show a ∈ W from ⟨t,ht,ha⟩)
  obtain ⟨s,hs,hs'⟩ := (Ideal.span_eq_top_iff_finite W).mp he
  refine ⟨s,?_,?_⟩
  · have e : Set.range (fun a : s => a.val) = (s : Set R) := by
      ext a
      exact ⟨by rintro ⟨a,rfl⟩; exact a.property,fun ha => ⟨⟨a,ha⟩,rfl⟩⟩
    rwa [e]
  intro a
  obtain ⟨t,ht,ha⟩ := hs a.property
  refine ⟨⟨t,ht⟩,((chart_pullback hj t h q (loc K a.val)).mpr ?_).exists⟩
  apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha)
  exact IsLocalization.Away.algebraMap_isUnit a.val

def atlas : Atlas i hj :=
  let L := (cover hj h).choose
  ⟨L,fun q => refinement hj h L q ((cover hj h).choose_spec q)⟩
end IndB.Cell

namespace IndB.Borel
open CharTwo CharTwo.AffineGroup Cell
variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)

def charts : Atlas d.upperInclusion (closed F) := atlas (closed F) (open_cell d red)

#print axioms charts
end IndB.Borel
