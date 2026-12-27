import CharTwo.SymbolCanonicalScheme

/-!
# Derived Ext has a rational equivariant canonical shift

The fixed generator is fixed over every test algebra, and the inverse
to multiplication intertwines the associated coactions. The comparison
also holds with arbitrary graded injective resolutions of the Ext ring
and independently chosen lifts of its automorphisms.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Canonical
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {D : ℕ}

theorem ExtCanonicalShift.rational (h : G.ExtCanonicalShift D) (s : G.Smooth) :
    ∃ (w : Omega G.extGrading D D) (hw : Generates w),
      (∀ g, G.extAction_graded.omegaAction D D g w = w) ∧
      ∀ i : ℤ, Module.Finite K (Omega G.extGrading D (i+D)) ∧
        ∃ Y : G.Representation (Omega G.extGrading D (i+D)),
        (∀ g x, Representation.onPoints Y g x = G.extAction_graded.omegaAction D (i+D) g x) ∧
        Y.Intertwines G.extAction.rep
          ((G.extGrading.space i).subtype.comp (hw.equiv i).symm.toLinearMap) :=
  Graded.FixedGenerator.rational (show G.extAction_graded.FixedGenerator D D from h)
    G.ext_part_finite (G.ext_part_stable s)

theorem ExtCanonicalShift.unique_rational [IsAlgClosed K] (h : G.ExtCanonicalShift D)
    (s : G.Smooth) (j : ℤ) : Module.Finite K (Omega G.extGrading D j) ∧
    ∃! Y : G.Representation (Omega G.extGrading D j),
      ∀ g x, Representation.onPoints Y g x = G.extAction_graded.omegaAction D j g x :=
  Graded.FixedGenerator.unique_rational (show G.extAction_graded.FixedGenerator D D from h)
    G.ext_part_finite (G.ext_part_stable s) (G.separating_of_smooth s) j

theorem ExtCanonicalShift.scheme [IsAlgClosed K] (h : G.ExtCanonicalShift D) (s : G.Smooth) :
    G.extAction_graded.RationalShift D D :=
  Graded.FixedGenerator.scheme (show G.extAction_graded.FixedGenerator D D from h)
    G.ext_part_finite (G.ext_part_stable s) (G.separating_of_smooth s)

theorem CanonicalShift.ext_comparison [IsAlgClosed K] (h : G.CanonicalShift D) (s : G.Smooth)
    (j : ℤ) :
    G.extCanonicalEquiv.RationalComparison G.cupAction_graded G.extAction_graded D j :=
  G.extCanonicalEquiv.rational_comparison G.cupAction_graded G.extAction_graded G.bar_to_ext
    (show G.cupAction_graded.FixedGenerator D D from h)
    G.cup_part_finite (G.cup_part_stable s) (G.separating_of_smooth s) j

variable (B : Resolution G.extGrading) (e : (B.obj 0).Iso (cochains G.extGrading 0))
  (u : ∀ g : G.Point K, B.ActionLift e G.extAction_graded g)

theorem extCanonicalShift_arbitrary_iff (D : ℕ) :
    G.ExtCanonicalShift D ↔ ∃ z : B.Omega D D, B.Generates z ∧ ∀ g,
      Resolution.dualAction G.extInternal u D D g z = z :=
  (Resolution.fixed_generator_iff G.extInternal u D D).symm

theorem ExtCanonicalShift.arbitrary (h : G.ExtCanonicalShift D) (s : G.Smooth) :
    ∃ z : B.Omega D D, B.Generates z ∧
      (∀ g, Resolution.dualAction G.extInternal u D D g z = z) ∧
      ∀ i : ℤ, Module.Finite K (B.Omega D (i+D)) ∧
        ∃ f : G.extGrading.space i ≃ₗ[K] B.Omega D (i+D),
        (∀ a, f a = B.omegaMul a z) ∧ ∃ Y : G.Representation (B.Omega D (i+D)),
        (∀ g x, Representation.onPoints Y g x = Resolution.dualAction G.extInternal u D (i+D) g x) ∧
        Y.Intertwines G.extAction.rep
          ((G.extGrading.space i).subtype.comp f.symm.toLinearMap) :=
  Graded.FixedGenerator.arbitrary (show G.extAction_graded.FixedGenerator D D from h)
    G.ext_part_finite (G.ext_part_stable s) G.extInternal B e u

end
end CharTwo.AffineGroup
