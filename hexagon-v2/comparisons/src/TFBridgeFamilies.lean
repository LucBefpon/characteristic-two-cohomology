import TFBridgeSigned
import TFBridgeReference
import SpinFinal

/-!
# Named comparisons for the direct and released spin presentations
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep _root_.PhaseTwo.DerivedCover
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 190000
attribute [local instance] special_finite Direct.finite Sp.finite tensor_finiteType

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {n r : ℕ} {alt : Bool}

theorem direct_reference (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (hn : 0 < n) (h₂ : alt = true → 2 ≤ n)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    ReferenceImage (Direct.comparison K hn h₂) (Direct.isogeny K hn h₂).2 r := by
  obtain ⟨hs,hc⟩ := Direct.all_source K hn h₂
  exact reference_image (Direct.comparison K hn h₂) hs hc (Direct.isogeny K hn h₂).1 hl hr he

/-- Use both comparisons with one Clifford identification and the supplied
family's actual projection. The last clause uses the released preimage ideal. -/
theorem released {red : G.Reductive} {V : Small.Family G n alt}
    {a : Axis (projection red V)} (m : Matched red V a)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    ∃ e : Identification a, SignedImage e r ∧ ReferenceImage e red r ∧
      ∀ (y : Null G), Small.preimageIdeal red V r = RingHom.ker (pull red y).toRingHom →
        ∀ (F : G.Flag) (_ : F.Data) (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
          F.Implements g w.toLinearMap → OpenCell F (expPoint red y).val g →
          RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
            (SchemeKernel.equations (projection red V)).ideal := by
  obtain ⟨e,_⟩ := m.clifford
  have hp := m.vector.cover.isogeny
  refine ⟨e,signed_image e red hp hl hr he,
    reference_image e m.vector.source m.vector.cover.simply hp hl hr he,?_⟩
  intro y hy F d g w hw ho
  exact open_image a m.vector.source m.vector.cover.simply m.vector.target hp d y
    (rankIdeal K n r alt) ((m.exact_ideal r).trans hy) hw ho

theorem vector_reference {F : G.Flag} {d : F.Data} (M : Orthogonal.Vector d n alt)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    ∃ e : Identification (vectorAxis M), SignedImage e r ∧ ReferenceImage e M.red r := by
  obtain ⟨e,h,h',_⟩ := released (complete_vector M) hl hr he
  exact ⟨e,h,h'⟩

variable (K)

theorem three :
    ∃ e : Identification (axis_three K),
      SignedImage e 1 ∧ ReferenceImage e (Sp.reductive K 1) 1 := by
  obtain ⟨e,h,h',_⟩ := released (complete_three K) (by decide : 1 ≤ 1) (by decide) (by simp)
  exact ⟨e,h,h'⟩

theorem four :
    ∃ e : Identification (axis_four K), SignedImage e 2 ∧ ReferenceImage e (redFour K) 2 := by
  obtain ⟨e,h,h',_⟩ := released (complete_four K) (by decide : 1 ≤ 2) (by decide)
    (fun _ => ⟨1,rfl⟩)
  exact ⟨e,h,h'⟩

theorem five :
    ∃ e : Identification (axis_five K), ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
      SignedImage e r ∧ ReferenceImage e (Sp.reductive K 2) r := by
  have m := complete_five K
  obtain ⟨e,_⟩ := m.clifford
  have hp := m.vector.cover.isogeny
  refine ⟨e,fun r hl hr =>
    ⟨signed_image e (Sp.reductive K 2) hp hl hr (by simp),
      reference_image e m.vector.source m.vector.cover.simply hp hl hr (by simp)⟩⟩

#print axioms direct_reference
#print axioms released
#print axioms vector_reference
#print axioms three
#print axioms four
#print axioms five
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
