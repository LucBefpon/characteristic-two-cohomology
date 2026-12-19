import CharTwo.BarNerveDerived
import CharTwo.BarNerveDiagonal

/-!
# The regular-function interpretation of the geometric maps
For a homogeneous regular cocycle the nullcone function is the unique
coefficient read by independent square-zero arguments. The formula
gives the same maps as the injective-resolution theorem.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

open Symbol Frontier.Tate
namespace Reductive
variable {G} (h : G.Reductive)

def regularEvaluation : G.FirstRegularH ≃ₐ[K] (G.coneAction h.smooth).firstInvariants :=
  G.regularExt.trans h.extEvaluation

def regularSymbol : G.GrT ≃ₐ[K] G.FirstRegularH :=
  h.extSymbol.trans G.regularExt.symm

theorem regularEvaluation_class (z : G.FirstCocycles) :
    (h.regularEvaluation (G.firstClass z)).val = G.polyD.restrict (G.nerveDiagonal z.val) := by
  rw [regularEvaluation, AlgEquiv.trans_apply, regularExt_class, h.extEvaluation_bar]
  exact G.evalH_cls (G.nerveRestrict z)

/-- Every point of the reduced restricted nullcone gives an additive
family of first-kernel arguments over its test ring. -/
theorem regularParameter_add (G : AffineGroup K A) (p : G.Cone →ₐ[K] R) (s t : SquareParam R) :
    G.nerveTangent (p.comp G.polyD.restrict) s * G.nerveTangent (p.comp G.polyD.restrict) t =
      G.nerveTangent (p.comp G.polyD.restrict) (s.plus K t) := by
  apply G.nerveTangent_add
  intro a ha
  change p (G.polyD.restrict a) = 0
  rw [G.polyD.restrict_eq_zero.mpr (Ideal.le_radical ha), map_zero]

/-- At all infinitesimal tuples the normalized representative is the
product of the parameters times the actual nullcone value. -/
theorem regularEvaluation_points (p : G.Cone →ₐ[K] R) (l : List (SquareParam R))
    {z : G.FirstCocycles} (hz : z.val.Homogeneous l.length) :
    (G.nerveNormalize z.val).eval (l.map (G.nerveTangent (p.comp G.polyD.restrict))) =
      (l.map Subtype.val).prod * p (h.regularEvaluation (G.firstClass z)).val := by
  rw [h.regularEvaluation_class, G.nerveDiagonal_points _ _ hz, AlgHom.comp_apply]

theorem regularEvaluation_normalized (p : G.Cone →ₐ[K] R) (l : List (SquareParam R))
    {z : G.FirstCocycles} (hz : z.val.Homogeneous l.length) (hn : z.val.Normalized) :
    z.val.eval (l.map (G.nerveTangent (p.comp G.polyD.restrict))) =
      (l.map Subtype.val).prod * p (h.regularEvaluation (G.firstClass z)).val := by
  exact ((congrArg (fun f : G.FirstCochains => f.eval _) (G.nerveNormalize_eq.mpr hn)).symm).trans
    (h.regularEvaluation_points p l hz)

/-- A test on ordinary regular functions determining the geometric
map uniquely. The quantifier over test rings includes dual numbers
and their iterates. -/
theorem regularEvaluation_iff {n : ℕ} {z : G.FirstCocycles} (hz : z.val.Homogeneous n)
    (a : G.Cone) : (h.regularEvaluation (G.firstClass z)).val = a ↔
      ∀ {R : Type} [CommRing R] [Algebra K R] (p : G.Cone →ₐ[K] R) (l : List (SquareParam R)),
        l.length = n →
          (G.nerveNormalize z.val).eval (l.map (G.nerveTangent (p.comp G.polyD.restrict))) =
            (l.map Subtype.val).prod * p a := by
  constructor
  · intro e R _ _ p l hl
    subst n
    rw [h.regularEvaluation_points p l hz, e]
  · intro e
    apply SquareParam.detect (K := K) n
    intro R _ _ p l hl
    subst n
    exact (h.regularEvaluation_points p l hz).symm.trans (e p l rfl)

theorem regularEvaluation_degree (q : ℕ) (x : G.FirstRegularH) :
    (h.regularEvaluation x).val ∈ G.coneDegree q ↔ x ∈ G.firstDegree q :=
  (h.extEvaluation_degree _ _).trans G.regularExt_grade

theorem regularSymbol_apply (x : G.GrT) :
    G.regularExt (h.regularSymbol x) = h.extSymbol x := G.regularExt.apply_symm_apply _

theorem regularSymbol_degree (q : ℕ) (x : G.GrT) :
    h.regularSymbol x ∈ G.firstDegree q ↔ x ∈ grade K G.F q := by
  rw [← G.regularExt_grade, h.regularSymbol_apply, h.extSymbol_degree]

theorem regularSymbol_formula (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.regularPoly (h.regularSymbol (term G.F q (Symbol.cls G.σ.toRingHom a) (cls_mem_F ha))) =
      G.polyD.cls (G.initialCycle h.smooth a ha) := by
  rw [← G.regularPoly_ext, h.regularSymbol_apply, h.extSymbol_formula]

theorem regularEvaluation_rational :
    ∃ Y : G.AlgebraAction (G.coneAction h.smooth).firstInvariants,
      Y.Equivariant (G.coneAction h.smooth) (G.coneAction h.smooth).firstInvariants.val ∧
        RationalIso G.regularAction Y h.regularEvaluation := by
  obtain ⟨Y,hY,e⟩ := h.extEvaluation_rational
  refine ⟨Y,hY,rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_)⟩
  intro u x
  exact (AlgebraAction.Equivariant.on_rep e.forward u (G.regularExt x)).trans
    (congrArg h.extEvaluation (G.regularExt_action u x).symm)

theorem regularSymbol_rational :
    ∃ X : G.AlgebraAction G.GrT, G.InducedGrAction X ∧ RationalIso X G.regularAction h.regularSymbol := by
  obtain ⟨X,hX,e⟩ := h.extSymbol_rational
  refine ⟨X,hX,rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_)⟩
  intro u x
  exact (AlgebraAction.Equivariant.on_rep G.regularExt_rational.backward u (h.extSymbol x)).trans
    (congrArg G.regularExt.symm (AlgebraAction.Equivariant.on_rep e.forward u x))

include h in
theorem regular_ring : RingConclusion K G.FirstRegularH := h.ext_ring.transfer G.regularExt.symm

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {J : AffineGroup K B} (k : J.Reductive) (φ : G.Hom J)

theorem regularEvaluation_natural (x : J.FirstRegularH) :
    h.regularEvaluation (φ.pullRegularH x) =
      φ.pullNFirst h.smooth k.smooth (k.regularEvaluation x) := by
  rw [regularEvaluation, regularEvaluation, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    φ.regularExt_pull, h.extEvaluation_natural k]

theorem regularSymbol_natural (x : J.GrT) :
    h.regularSymbol (φ.pullGrT x) = φ.pullRegularH (k.regularSymbol x) := by
  apply G.regularExt.injective
  rw [h.regularSymbol_apply, φ.regularExt_pull, k.regularSymbol_apply, h.extSymbol_natural k]

end Reductive

end
end CharTwo.AffineGroup
