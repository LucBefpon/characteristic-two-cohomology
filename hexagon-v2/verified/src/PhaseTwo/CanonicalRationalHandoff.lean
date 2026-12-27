import PhaseTwo.CanonicalRationalData
import PhaseTwo.CanonicalRationalModule

/-!
# Multiplication in the simultaneous representation

The full-module isomorphism built from the generator carries the actual
section multiplication, with both directions equivariant on every test ring.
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
variable {W : G.Representation (sections U D)}
    {Z : ∀ j, G.Representation (Omega U D j)} {hX : Graded U X} {I : Internal U}

theorem canonical_actions_with (hX : Graded U X) (I : Internal U) (hw : Generates w)
    (hg : ∀ g, hX.omegaAction D p g w = w)
    (hs : ∀ i (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i)
    (P : G.Representation (sections U D) → (∀ j, G.Representation (Omega U D j)) → Prop)
    (hp : ∀ W Z, CanonicalActions hX I hw W Z → P W Z) :
    ∃ W Z, P W Z := by
  obtain ⟨W,Z,a⟩ := canonical_actions hX I hw hg hs
  exact ⟨W,Z,hp W Z a⟩

theorem generator_with (hX : Graded U X) (h : hX.FixedGenerator D p)
    (P : ∀ w : Omega U D p, Generates w → Prop) (hp : ∀ w hw, P w hw) :
    ∃ w hw, P w hw := by
  obtain ⟨w,hw,_⟩ := h
  exact ⟨w,hw,hp w hw⟩

theorem CanonicalActions.module_data {hw : Generates w} (a : CanonicalActions hX I hw W Z) :
    letI := hw.sectionModule I
    letI := hw.section_tower I
    let d := hw.moduleEquiv I
    SectionMultiplication (hw.sectionModule I) ∧
    (∀ x i, (d x).val (i+p) = omegaMul (I.projection i x) w) ∧
    (d 1).val p = w ∧ (∀ j, j ≠ p → (d 1).val j = 0) ∧
    W.coact (d 1) = d 1 ⊗ₜ[K] (1 : A) ∧
    Representation.TestMap X.rep W (d.restrictScalars K).toLinearMap ∧
    Representation.TestMap W X.rep (d.restrictScalars K).symm.toLinearMap :=
  ⟨hw.section_multiplication I,hw.moduleEquiv_component I,
    (hw.section_generator I).1,(hw.section_generator I).2,a.unit,
    (Representation.intertwines_test _ _ _).mp a.forward,
    (Representation.intertwines_test _ _ _).mp a.backward⟩

end PhaseTwo.CanonicalField
