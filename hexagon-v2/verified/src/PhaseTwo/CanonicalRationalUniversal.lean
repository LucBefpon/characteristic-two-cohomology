import PhaseTwo.CanonicalRationalExt
import PhaseTwo.CanonicalRationalExtension
import PhaseTwo.CanonicalRationalHandoff
import PhaseTwo.CanonicalExtScalar

/-!
# One invariant generator of the derived canonical module over every field

For any chosen generator, the full module and all homogeneous pieces admit
simultaneous rational actions over K. Over each extension these compare with
the actual duals of local cohomology, both by coaction tensors and on points.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.Canonical CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {D : ℕ} {j : ℤ}
    {L : Type} [Field L] [Algebra K L]

structure UniversalActions (red : G.Reductive) {w : Omega G.extGrading D D}
    (hw : Generates w) (W : G.Representation (sections G.extGrading D))
    (Z : ∀ j, G.Representation (Omega G.extGrading D j)) : Prop where
  source : CanonicalActions G.extAction_graded G.extInternal hw W Z
  extension : ∀ (M : Type) [Field M] [Algebra K M],
    letI := charP_of_injective_algebraMap (algebraMap K M).injective 2
    letI := ext_noetherian red
    ActionExtension (compatible_ext G M) G.extInternal (G.extendField M).extInternal
      (G.extendField M).extAction_graded hw W Z

theorem UniversalActions.total {red : G.Reductive} {w : Omega G.extGrading D D}
    {hw : Generates w} {W : G.Representation (sections G.extGrading D)}
    {Z : ∀ j, G.Representation (Omega G.extGrading D j)}
    (a : UniversalActions red hw W Z) (M : Type) [Field M] [Algebra K M] :
    ExtMatches red M W := by
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  let := ext_noetherian red
  exact (a.extension M).total

theorem UniversalActions.degree {red : G.Reductive} {w : Omega G.extGrading D D}
    {hw : Generates w} {W : G.Representation (sections G.extGrading D)}
    {Z : ∀ j, G.Representation (Omega G.extGrading D j)}
    (a : UniversalActions red hw W Z) (M : Type) [Field M] [Algebra K M] (j : ℤ) :
    ExtPieceMatches red M (Z j) := by
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  let := ext_noetherian red
  exact (a.extension M).degree j

variable [IsAlgClosed L] {F : (G.extendField L).Flag}

theorem ext_universal_of_generator (red : G.Reductive) (d : F.Data)
    {w : Omega G.extGrading d.D d.D} (hw : Generates w) :
    ∃ (W : G.Representation (sections G.extGrading d.D))
      (Z : ∀ j, G.Representation (Omega G.extGrading d.D j)), UniversalActions red hw W Z := by
  let := ext_noetherian red
  have hg := (ext_generators red d d.D w).2 rfl
  refine canonical_actions_with G.extAction_graded G.extInternal hw hg
    (G.ext_part_stable red.smooth) (UniversalActions red hw) ?_
  intro W Z a
  refine ⟨a,?_⟩
  intro M _ _
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  exact a.extension (compatible_ext G M) (G.extendField M).extInternal
    (G.extendField M).extAction_graded (ext_generator_scalar red d M hw)
    ((G.extendField M).ext_part_stable (red.extendField M).smooth) (G.scalarExt_coaction M)

theorem ext_universal_actions (red : G.Reductive) (d : F.Data) :
    ∃ (w : Omega G.extGrading d.D d.D) (hw : Generates w)
      (W : G.Representation (sections G.extGrading d.D))
      (Z : ∀ j, G.Representation (Omega G.extGrading d.D j)), UniversalActions red hw W Z := by
  exact generator_with G.extAction_graded (D := d.D) (p := d.D)
    (ext_shift red d) (fun _ hw => ∃ W Z, UniversalActions red hw W Z)
    (fun _ hw => ext_universal_of_generator red d hw)

/-- Even the choice of homogeneous generator has no effect on the actions. -/
theorem ext_actions_unique (red : G.Reductive) (d : F.Data)
    {w w' : Omega G.extGrading d.D d.D} {hw : Generates w} {hw' : Generates w'}
    {W W' : G.Representation (sections G.extGrading d.D)}
    {Z Z' : ∀ j, G.Representation (Omega G.extGrading d.D j)}
    (a : UniversalActions red hw W Z) (b : UniversalActions red hw' W' Z') :
    W = W' ∧ Z = Z' := by
  obtain ⟨ht,hp⟩ := ext_geometric_actions red d
  exact ⟨ht.unique (a.total L) (b.total L),
    funext fun j => (hp j).unique (a.degree L j) (b.degree L j)⟩

end PhaseTwo.CanonicalField
