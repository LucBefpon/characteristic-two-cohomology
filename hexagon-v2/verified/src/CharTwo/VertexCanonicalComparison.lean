import CharTwo.VertexGradedRational

/-!
# The canonical shift in arbitrary graded injective resolutions

The comparison intertwines multiplication and the action on the
graded dual of local cohomology. Every graded component is finite and
has a rational representation with the given point action. The
identification by an invariant generator is an identification of
rational representations degree by degree.
-/

noncomputable section
namespace CharTwo
set_option autoImplicit false
open Canonical

namespace Canonical

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {n : ℕ} {i j p q : ℤ}

def omegaMulTo (a : U.space i) (he : i+p = q) (z : Omega U n p) : Omega U n q :=
  z.comp (localMul n a (by omega : i + -q = -p))

theorem omegaMulTo_eq (a : U.space i) (z : Omega U n p) :
    omegaMulTo a rfl z = omegaMul a z := rfl

theorem omegaMul_unit (z : Omega U n p) :
    omegaMulTo (⟨1,U.one⟩ : U.space 0) (zero_add p) z = z := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := cls_surjective U _ _ x
  exact congrArg (fun y => z (cls U n (-p) y)) (Subtype.ext (one_smul R x.val))

/-- The degreewise equivalences defined by a generator respect module
multiplication, including the reindexing by its degree. -/
theorem Generates.equiv_mul {w : Omega U n p} (hw : Generates w) (a : U.space i) (b : U.space j) :
    hw.equiv (i+j) ⟨a.val*b.val,U.mul a.property b.property⟩ =
      omegaMulTo a (add_assoc i j p).symm (hw.equiv j b) := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := cls_surjective U _ _ x
  let ab : U.space (i+j) := ⟨a.val*b.val,U.mul a.property b.property⟩
  have e₁ : i+j + -(i+j+p) = -p := by omega
  have e₂ : i + -(i+j+p) = -(j+p) := by omega
  have e₃ : j + -(j+p) = -p := by omega
  change w (cls U n (-p) (cycleMul n ab e₁ x)) =
    w (cls U n (-p) (cycleMul n b e₃ (cycleMul n a e₂ x)))
  apply congrArg (fun y => w (cls U n (-p) y))
  exact Subtype.ext ((mul_smul _ _ _).trans (smul_comm a.val b.val x.val))

end Canonical

namespace AffineGroup

variable {K C : Type} [Field K] [CharP K 2] [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] {G : AffineGroup K C} {D : ℕ}

theorem cup_part_finite (G : AffineGroup K C) (j : ℤ) :
    Module.Finite K (G.cupGrading.space j) := by
  change Module.Finite K (G.cupDegree j)
  rw [cupDegree]
  by_cases h : 0 ≤ j
  · rw [ite_eq_left h]
    exact Vertex.cup_finite G _
  rw [ite_eq_right h]
  exact Module.Finite.bot _ _

theorem cup_part_stable (G : AffineGroup K C) (s : G.Smooth) (j : ℤ) (u : G.Dual)
    (a : G.cupGrading.space j) : G.cupAction.rep.action u a.val ∈ G.cupGrading.space j := by
  have ha : a.val ∈ G.cupDegree j := a.property
  change _ ∈ G.cupDegree j
  rw [cupDegree] at ha ⊢
  split at ha
  · next h => rw [ite_eq_left h];exact G.cup_graded s ha u
  rw [Submodule.mem_bot] at ha
  rw [ha,map_zero]
  exact Submodule.zero_mem _

/-- The linear comparison in the theorem statement is rational and
identifies the dual in degree i+D with cohomology in degree i. -/
theorem CanonicalShift.rational (h : G.CanonicalShift D) (s : G.Smooth) :
    ∃ (w : Omega G.cupGrading D D) (hw : Generates w),
      (∀ g, G.cupAction_graded.omegaAction D D g w = w) ∧
      ∀ i : ℤ, Module.Finite K (Omega G.cupGrading D (i+D)) ∧
        ∃ Y : G.Representation (Omega G.cupGrading D (i+D)),
        (∀ g x, Representation.onPoints Y g x = G.cupAction_graded.omegaAction D (i+D) g x) ∧
        Y.Intertwines G.cupAction.rep
          ((G.cupGrading.space i).subtype.comp (hw.equiv i).symm.toLinearMap) := by
  obtain ⟨w,hw,hg⟩ := h
  refine ⟨w,hw,hg,fun i => ?_⟩
  let := G.cup_part_finite i
  refine ⟨Module.Finite.equiv (hw.equiv i),G.cupAction_graded.realize _ (hw.equiv i)
    (fun g a => ?_) (G.cup_part_stable s i)⟩
  change G.cupAction_graded.omegaAction D (i+D) g (omegaMul a w) = omegaMul _ w
  rw [Graded.omegaAction_scale,hg]

theorem CanonicalShift.unique_rational [IsAlgClosed K] (h : G.CanonicalShift D) (s : G.Smooth)
    (j : ℤ) : Module.Finite K (Omega G.cupGrading D j) ∧
    ∃! Y : G.Representation (Omega G.cupGrading D j),
      ∀ g x, Representation.onPoints Y g x = G.cupAction_graded.omegaAction D j g x := by
  let P (k : ℤ) : Prop := Module.Finite K (Omega G.cupGrading D k) ∧
    ∃! Y : G.Representation (Omega G.cupGrading D k),
      ∀ g x, Representation.onPoints Y g x = G.cupAction_graded.omegaAction D k g x
  suffices aux : ∀ i : ℤ, P (i+D) from
    Eq.mp (congrArg P (sub_add_cancel j (D : ℤ))) (aux (j-D))
  intro i
  have r := ((CanonicalShift.rational h s).choose_spec.choose_spec.2 i)
  let Y := r.2.choose
  have hY := r.2.choose_spec.1
  exact ⟨r.1,Y,hY,fun Z hZ => Representation.equals_on_points (G.separating_of_smooth s)
    fun g x => (hZ g x).trans (hY g x).symm⟩

variable (A : Resolution G.cupGrading) (e : (A.obj 0).Iso (cochains G.cupGrading 0))
    (u : ∀ g : G.Point K, A.ActionLift e G.cupAction_graded g)

abbrev cupInternal (G : AffineGroup K C) : Internal G.cupGrading := G.internalGrading

/-- The canonical shift predicate can be tested on any graded injective
resolution and with arbitrary semilinear lifts. -/
theorem canonicalShift_iff (D : ℕ) :
    G.CanonicalShift D ↔ ∃ z : A.Omega D D, A.Generates z ∧ ∀ g,
      Resolution.dualAction G.cupInternal u D D g z = z :=
  (Resolution.fixed_generator_iff G.cupInternal u D D).symm

/-- The same rational shift in any resolution. The explicit equivalence
in each degree is multiplication by the chosen invariant generator. -/
theorem CanonicalShift.arbitrary (h : G.CanonicalShift D) (s : G.Smooth) :
    ∃ z : A.Omega D D, A.Generates z ∧
      (∀ g, Resolution.dualAction G.cupInternal u D D g z = z) ∧
      ∀ i : ℤ, Module.Finite K (A.Omega D (i+D)) ∧
        ∃ f : G.cupGrading.space i ≃ₗ[K] A.Omega D (i+D),
        (∀ a, f a = A.omegaMul a z) ∧ ∃ Y : G.Representation (A.Omega D (i+D)),
        (∀ g x, Representation.onPoints Y g x = Resolution.dualAction G.cupInternal u D (i+D) g x) ∧
        Y.Intertwines G.cupAction.rep
          ((G.cupGrading.space i).subtype.comp f.symm.toLinearMap) := by
  obtain ⟨w,hw,hg⟩ := h
  let L := G.cupInternal
  refine ⟨_,(A.generates_iff L e w).mpr hw,fun g => ?_,fun i => ?_⟩
  · exact (Resolution.omegaEquiv_action L u g D D w).symm.trans (congrArg
      (A.omegaEquiv L e D D) (hg g))
  let f := (hw.equiv i).trans (A.omegaEquiv L e D (i+D))
  let := G.cup_part_finite i
  refine ⟨Module.Finite.equiv f,f,fun a => A.omegaEquiv_mul L e a w,
    G.cupAction_graded.realize _ f (fun g a => ?_) (G.cup_part_stable s i)⟩
  change Resolution.dualAction L u D (i+D) g
    (A.omegaEquiv L e D _ (omegaMul a w)) = A.omegaEquiv L e D _ (omegaMul _ w)
  exact (Resolution.omegaEquiv_action L u g D (i+D) (omegaMul a w)).symm.trans
    (congrArg (A.omegaEquiv L e D (i+D))
      ((G.cupAction_graded.omegaAction_scale g a w).trans
        (congrArg (omegaMul (G.cupAction_graded.scalar g i a)) (hg g))))

end AffineGroup
end CharTwo
