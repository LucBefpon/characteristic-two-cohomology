import PhaseTwo.CanonicalExtDegrees
import PhaseTwo.CanonicalFixed
import PhaseTwo.ABCanonicalDerived
import PhaseTwo.CanonicalRational

/-!
# The invariant canonical generator over the original field

Take the dimension from any geometric based datum. All actions on
the ground-field algebra and its canonical module are defined over K.
In particular the formula for the full direct sum of the canonical
module is the same one as over an algebraically closed field.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]

variable [IsAlgClosed L] {F : (G.extendField L).Flag}

/-- Descent from any algebraically closed overfield, with the original
cohomological grading and its action on homogeneous local cohomology. -/
theorem ext_shift (red : G.Reductive) (d : F.Data) : G.ExtCanonicalShift d.D := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := ext_noetherian red
  have redL := red.extendField L
  let := (FamilyFields.firstExt_splittingDomain _ redL).domain
  exact (compatible_ext G L).fixed_generator G.extAction_graded
    (G.extendField L).extAction_graded (G.scalarExt_coaction L)
    (G.extendField L).extInternal (d.derived_shift redL) (ABCanonical.connected _)

theorem ext_canonical (red : G.Reductive) (d : F.Data) :
    Rev59.Release.CanonicalPackage G d.D ∧ G.extAction_graded.RationalShift d.D d.D ∧
      G.CanonicalShift d.D ∧ G.cupAction_graded.ModuleShift G.cupInternal d.D d.D := by
  have he := ext_shift red d
  have hf : G.extAction_graded.FixedGenerator d.D d.D := he
  have hb := (G.extCanonicalShift_iff d.D).mp he
  exact ⟨(G.ext_module_shift_iff d.D).mpr he,
    rational_shift hf G.ext_part_finite (G.ext_part_stable red.smooth),
    hb,(G.cup_module_shift_iff d.D).mpr hb⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem generators_of_fixed {R : Type} [CommRing R] [Algebra K R] [Nontrivial R]
    {X : G.AlgebraAction R} {U : IndexedAlgebra K R ℤ} (hX : Graded U X) {n : ℕ} {p : ℤ}
    (hf : hX.FixedGenerator n p)
    (hc : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R))
    (hp : ∀ j : ℤ, j < 0 → U.space j = ⊥) (j : ℤ) (w : Omega U n j) :
    (Generates w ↔ j = p ∧ w ≠ 0) ∧
      (j = p → ∀ g, hX.omegaAction n j g w = w) := by
  obtain ⟨z,hz,hg⟩ := hf
  refine ⟨ABCanonical.generates_iff hz hc hp j w,?_⟩
  intro hj g
  subst j
  obtain ⟨c,rfl,_⟩ := ABCanonical.unique_scalar hz hc w
  rw [map_smul,hg]

theorem ext_generators (red : G.Reductive) (d : F.Data) :
    ∀ (j : ℤ) (w : Omega G.extGrading d.D j),
      (Generates w ↔ j = d.D ∧ w ≠ 0) ∧
      (j = d.D → ∀ g, G.extAction_graded.omegaAction d.D j g w = w) := by
  let := (FamilyFields.firstExt_splittingDomain G red).domain
  exact generators_of_fixed G.extAction_graded (ext_shift red d)
    (ABCanonical.connected G) (fun _ hi => G.extDegree_neg hi)

end
end PhaseTwo.CanonicalField
