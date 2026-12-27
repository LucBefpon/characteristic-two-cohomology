import PhaseTwo.CanonicalRationalComponents

/-!
# One generator and one simultaneous action

Both the rational representation on the full graded module and its
representations on individual homogeneous components are specified by the
same generator. Multiplication and component projections are intertwiners.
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

structure CanonicalActions (hX : Graded U X) (I : Internal U) (hw : Generates w)
    (W : G.Representation (sections U D)) (Z : ∀ j, G.Representation (Omega U D j)) : Prop where
  fixed : ∀ g, hX.omegaAction D p g w = w
  onSections : ∀ g x j, (W.onPoints g x).val j = hX.omegaAction D j g (x.val j)
  components : ∀ j g x, (Z j).onPoints g x = hX.omegaAction D j g x
  unit : W.coact (hw.sectionsEquiv I 1) = hw.sectionsEquiv I (1 : R) ⊗ₜ[K] (1 : A)
  generator : (Z p).coact w = w ⊗ₜ[K] (1 : A)
  forward : X.rep.Intertwines W (hw.sectionsEquiv I).toLinearMap
  backward : W.Intertwines X.rep (hw.sectionsEquiv I).symm.toLinearMap
  piece : ∀ {i j : ℤ} (a : i+p = j), (Z j).Intertwines X.rep (decode hw a)
  projection : ∀ j, W.Intertwines (Z j) (sectionEval U D j)

theorem canonical_actions (hX : Graded U X) (I : Internal U) (hw : Generates w)
    (hg : ∀ g, hX.omegaAction D p g w = w)
    (hs : ∀ i (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i) :
    ∃ (W : G.Representation (sections U D)) (Z : ∀ j, G.Representation (Omega U D j)),
      CanonicalActions hX I hw W Z := by
  obtain ⟨W,hW,hc,hf,hb⟩ := hw.section_representation I hX hg
  have hB := (Representation.intertwines_test _ _ _).mpr hb
  have h (j : ℤ) := (rational_piece hX hw hg (sub_add_cancel j p) (hs _)).exists
  choose Z hp using h
  have hZ {i j : ℤ} (a : i+p = j) : (Z j).Intertwines X.rep (decode hw a) := by
    obtain rfl : i = j-p := by omega
    exact (hp j).2
  exact ⟨W,Z,hg,hW,fun j => (hp j).1,hc,coact_generator hw (hZ (zero_add p)),
    (Representation.intertwines_test _ _ _).mpr hf,hB,hZ,
    fun j => component_intertwines I hw (sub_add_cancel j p) hs hB (hp j).2⟩

theorem CanonicalActions.unique {hw : Generates w}
    {W' : G.Representation (sections U D)} {Z' : ∀ j, G.Representation (Omega U D j)}
    (a : CanonicalActions hX I hw W Z) (b : CanonicalActions hX I hw W' Z') :
    W = W' ∧ Z = Z' := by
  constructor
  · apply Bar.FiniteGroup.Comodule.ext
    intro x
    apply tensor_injective (A := A) (M := ↥(sections U D)) (N := R)
      (hw.sectionsEquiv I).symm.toLinearMap (hw.sectionsEquiv I).symm.injective
    exact (a.backward x).symm.trans (b.backward x)
  funext j
  apply Bar.FiniteGroup.Comodule.ext
  intro x
  apply tensor_injective (decode hw (sub_add_cancel j p)) (decode_injective hw _)
  exact (a.piece (sub_add_cancel j p) x).symm.trans (b.piece (sub_add_cancel j p) x)

theorem CanonicalActions.fixed_tests {hw : Generates w}
    (a : CanonicalActions hX I hw W Z) (S : Type) [CommRing S] [Algebra K S]
    (g : G.Point S) :
    (Z p).onTest S g ((1 : S) ⊗ₜ[K] w) = (1 : S) ⊗ₜ[K] w ∧
    W.onTest S g ((1 : S) ⊗ₜ[K] hw.sectionsEquiv I 1) = (1 : S) ⊗ₜ[K] hw.sectionsEquiv I 1 := by
  rw [Representation.onTest_tmul,Representation.onTest_tmul,a.generator,a.unit,
    Representation.specialize_tmul,Representation.specialize_tmul,
    one_smul,one_smul,show g.eval.toLinearMap 1 = 1 from map_one g.eval]
  exact ⟨rfl,rfl⟩

end PhaseTwo.CanonicalField
