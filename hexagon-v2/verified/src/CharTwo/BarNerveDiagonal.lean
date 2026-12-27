import CharTwo.BarNerveAction
import CharTwo.BarNerveParameterGroup

/-!
# From regular cochains to polynomials via infinitesimal points
The complete cochain map is characterized on every degree by an
independent square-zero parameter in each input slot. The formula
is intrinsic over arbitrary fields and is compatible with conjugation.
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

def nerveNormalize : G.FirstCochains →ₐ[K] G.FirstCochains :=
  (realizeBar G.firstGroup).comp (distributions G.firstGroup)

theorem nerveNormalize_eq {f : G.FirstCochains} :
    G.nerveNormalize f = f ↔ f.Normalized := realize_distributions_iff _

theorem distributions_degree {f : G.FirstCochains} {n : ℕ} (h : f.Homogeneous n) :
    distributions G.firstGroup f ∈ Bar.piece K G.Aug n := by
  obtain ⟨z,rfl⟩ := (functions G.firstGroup).surjective f
  rw [distributions_eq, AlgEquiv.symm_apply_apply]
  exact res_mem _ ((functions_homogeneous z n).mp h)

def nerveDiagonal : G.FirstCochains →ₐ[K] G.Q :=
  (Bar.diagonal G.model.v).comp (distributions G.firstGroup)

theorem nerveDiagonal_eq (f : G.FirstCochains) :
    G.nerveDiagonal f = Bar.diagonal G.model.v (distributions G.firstGroup f) := rfl

theorem nerveDiagonal_d (f : G.FirstCochains) :
    G.nerveDiagonal (G.firstD f) = G.polyD.d (G.nerveDiagonal f) := by
  rw [nerveDiagonal_eq, firstD, distributions_d, nerveDiagonal_eq,
    Bar.diagonal_chain G.model.v G.polyD G.model.squareCompatible]

theorem nerveDiagonal_degree {f : G.FirstCochains} {n : ℕ} (h : f.Homogeneous n) :
    (G.nerveDiagonal f).IsHomogeneous n :=
  Bar.diagonal_homogeneous _ (G.distributions_degree h)

theorem nerveDiagonal_points (p : G.Q →ₐ[K] R) (l : List (SquareParam R))
    {f : G.FirstCochains} (h : f.Homogeneous l.length) :
    (G.nerveNormalize f).eval (l.map (G.nerveTangent p)) =
      (l.map Subtype.val).prod * p (G.nerveDiagonal f) :=
  G.nerveTangent_diagonal p l (G.distributions_degree h)

/-- The infinitesimal formula characterizes the polynomial, including
over a finite field and in degree zero. -/
theorem nerveDiagonal_iff {n : ℕ} {f : G.FirstCochains} (hf : f.Homogeneous n) (a : G.Q) :
    G.nerveDiagonal f = a ↔
      ∀ {R : Type} [CommRing R] [Algebra K R] (p : G.Q →ₐ[K] R) (l : List (SquareParam R)),
        l.length = n → (G.nerveNormalize f).eval (l.map (G.nerveTangent p)) =
          (l.map Subtype.val).prod * p a := by
  constructor
  · intro h R _ _ p l hl
    subst n
    rw [G.nerveDiagonal_points p l hf, h]
  · intro h
    apply SquareParam.detect (K := K) n
    intro R _ _ p l hl
    subst n
    exact (G.nerveDiagonal_points p l hf).symm.trans (h p l rfl)

theorem nerveDiagonal_intertwines :
    G.nerveRepresentation.Intertwines G.adjoint.rep G.nerveDiagonal.toLinearMap := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u f
  let := G.finite_dist
  let : Module.Finite K G.Aug :=
    Module.Finite.of_injective (show G.Aug →ₗ[K] G.Dist from
      ⟨⟨Subtype.val, fun _ _ => rfl⟩,fun _ _ => rfl⟩) Subtype.val_injective
  let b := Module.finBasis K G.Aug
  change G.adjoint.rep.action u (G.nerveDiagonal f) =
    G.nerveDiagonal (G.nerveRepresentation.action (Dual.ofLin G (u.lin.comp G.generic.eval.toLinearMap)) f)
  rw [nerveDiagonal_eq, nerveDiagonal_eq, G.distributions_conjugate b]
  exact (Bar.Relative.diagonal_pull b _ _ _ (G.barMatrix_diagonal b) u.lin _).symm

def regularPoly : G.FirstRegularH ≃ₐ[K] G.polyD.H := G.regularBar.trans G.comparison

theorem regularPoly_class (z : G.FirstCocycles) :
    G.regularPoly (G.firstClass z) = G.polyD.cls
      ⟨G.nerveDiagonal z.val, by
        change G.polyD.d _ = 0
        rw [← nerveDiagonal_d, show G.firstD z.val = 0 from z.prop, map_zero]⟩ := rfl

theorem regularPoly_grade {n : ℕ} {x : G.FirstRegularH} :
    G.regularPoly x ∈ G.polyD.piece (MvPolynomial.homogeneousSubmodule G.Index K n) ↔
      x ∈ G.firstDegree n := by
  rw [regularPoly, AlgEquiv.trans_apply, G.comparison_mem_iff, G.regularBar_grade]

theorem regularPoly_ext (x : G.FirstRegularH) :
    G.extComparison (G.regularExt x) = G.regularPoly x := by
  rw [extComparison, regularExt, regularPoly, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply]

namespace Hom
variable {G} {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {J : AffineGroup K B} (φ : G.Hom J)

theorem nerveDiagonal_pull (f : J.FirstCochains) :
    G.nerveDiagonal (φ.pullNerve f) = φ.pullQ (J.nerveDiagonal f) := by
  rw [nerveDiagonal_eq, pullNerve, Bar.Nerve.Regular.distributions_pullback, nerveDiagonal_eq]
  exact Bar.diagonal_natural G.model.v J.model.v φ.augMap φ.matrix φ.augMap_basis _

theorem regularPoly_pull (x : J.FirstRegularH) :
    G.regularPoly (φ.pullRegularH x) =
      J.polyD.map G.polyD φ.pullQ φ.pullQ_d (J.regularPoly x) := by
  rw [regularPoly, regularPoly, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    regularBar_pull, comparison_natural]

end Hom

end
end CharTwo.AffineGroup
