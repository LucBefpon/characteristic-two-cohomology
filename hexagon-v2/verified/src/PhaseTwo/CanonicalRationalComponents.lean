import PhaseTwo.CanonicalRationalUnique
import CharTwo.SymbolCanonicalGlobal

/-!
# Rational compatibility of the sections with their components

Projection to any single degree is a surjective intertwiner. It determines
the coaction on that component over arbitrary fields.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {D : ℕ} {p i j : ℤ} {w : Omega U D p}
variable {W : G.Representation (sections U D)} {Z : G.Representation (Omega U D j)}

theorem projection_action (I : Internal U)
    (hs : ∀ i (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i)
    (u : G.Dual) (i : ℤ) (x : R) :
    I.proj i (X.rep.action u x) = X.rep.action u (I.proj i x) := by
  obtain ⟨s,hx⟩ := I.decompose x
  rw [← hx,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [I.on_pure (hs j u ⟨_,I.homogeneous j x⟩),I.on_pure (I.homogeneous j x)]
  split
  · rfl
  exact (map_zero _).symm

theorem decode_component (I : Internal U) (hw : Generates w) (a : i+p = j)
    (x : sections U D) :
    decode hw a (sectionEval U D j x) = I.proj i ((hw.sectionsEquiv I).symm x) := by
  subst j
  obtain ⟨x,rfl⟩ := (hw.sectionsEquiv I).surjective x
  rw [LinearEquiv.symm_apply_apply]
  change decode hw (i := i) rfl ((hw.sectionsEquiv I x).val (i+p)) = _
  rw [hw.sectionsEquiv_component]
  exact decode_apply hw (i := i) rfl (I.projection i x)

theorem component_surjective (I : Internal U) (hw : Generates w) (a : i+p = j) :
    Function.Surjective (sectionEval U D j) := by
  intro x
  refine ⟨hw.sectionsEquiv I (decode hw a x),?_⟩
  apply decode_injective hw a
  rw [decode_component,LinearEquiv.symm_apply_apply]
  exact I.fixed ((hw.equivTo i j a).symm x).property

theorem component_intertwines (I : Internal U) (hw : Generates w) (a : i+p = j)
    (hs : ∀ i (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i)
    (hW : W.Intertwines X.rep (hw.sectionsEquiv I).symm.toLinearMap)
    (hZ : Z.Intertwines X.rep (decode hw a)) :
    W.Intertwines Z (sectionEval U D j) := by
  rw [Bar.FiniteGroup.intertwines_all]
  intro u x
  apply decode_injective hw a
  rw [← (Bar.FiniteGroup.intertwines_all _ _ _).mp hZ,decode_component,decode_component]
  have h := (Bar.FiniteGroup.intertwines_all _ _ _).mp hW u x
  rw [LinearEquiv.coe_coe] at h
  rw [← h,projection_action I hs]

theorem component_unique (I : Internal U) (hw : Generates w) (a : i+p = j)
    (hs : ∀ i (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i)
    (hW : W.Intertwines X.rep (hw.sectionsEquiv I).symm.toLinearMap) :
    ∃! Z : G.Representation (Omega U D j),
      Representation.TestMap W Z (sectionEval U D j) := by
  obtain ⟨Z,hZ,_⟩ := unique_piece hw a (hs i)
  have hc := component_intertwines I hw a hs hW hZ
  refine ⟨Z,(Representation.intertwines_test _ _ _).mp hc,fun Z' hZ' => ?_⟩
  apply Bar.FiniteGroup.Comodule.ext
  intro x
  obtain ⟨x,rfl⟩ := component_surjective I hw a x
  exact ((Representation.intertwines_test _ _ _).mpr hZ' x).trans (hc x).symm


theorem component_iff (I : Internal U) (hw : Generates w) (a : i+p = j)
    (hs : ∀ i (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i)
    (hW : W.Intertwines X.rep (hw.sectionsEquiv I).symm.toLinearMap) :
    Z.Intertwines X.rep (decode hw a) ↔ Representation.TestMap W Z (sectionEval U D j) := by
  refine ⟨fun hZ =>
    (Representation.intertwines_test _ _ _).mp (component_intertwines I hw a hs hW hZ),?_⟩
  intro hZ
  obtain ⟨Z',hZ',_⟩ := unique_piece hw a (hs i)
  have hZ'' := (Representation.intertwines_test _ _ _).mp
    (component_intertwines I hw a hs hW hZ')
  rw [(component_unique I hw a hs hW).unique hZ hZ'']
  exact hZ'

end PhaseTwo.CanonicalField
