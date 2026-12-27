import CharTwo.BarNerveAlgebra

/-!
# Restriction of regular cochains and rational actions
Scheme-theoretic restriction commutes with the full coactions. This
uses conjugation of the first kernel on arbitrary test rings.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  {G : AffineGroup K A}

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {J : AffineGroup K B}

namespace Hom
variable (φ : G.Hom J)

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem nerve_first_point (x : G.firstGroup.Point R) :
    J.firstInclusion.point (φ.first.point x) = φ.point (G.firstInclusion.point x) := rfl

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem nerve_conjugate (g : G.Point R) (x : G.firstGroup.Point R) :
    φ.first.point (G.nerveConjugate g x) = J.nerveConjugate (φ.point g) (φ.first.point x) := by
  apply J.nerveInclusion_injective R
  rw [nerve_first_point, nerveConjugate_inclusion, nerveConjugate_inclusion,
    map_mul, map_mul, map_inv, nerve_first_point]

/-- Precomposition on every first-kernel power. -/
abbrev pullNerve : J.FirstCochains →ₐ[K] G.FirstCochains :=
  Bar.Nerve.Regular.pullback φ.first

theorem pullNerve_eval (f : J.FirstCochains) (l : List (G.firstGroup.Point R)) :
    (φ.pullNerve f).eval l = f.eval (l.map φ.first.point) :=
  Bar.Nerve.Regular.eval_pullback φ.first f l

theorem pullNerve_d (f : J.FirstCochains) : φ.pullNerve (J.firstD f) = G.firstD (φ.pullNerve f) :=
  Bar.Nerve.Regular.pullback_d φ.first f

theorem nerveEval_pull (g : G.Point R) (l : List (G.firstGroup.Point R))
    (t : J.FirstCochains ⊗[K] B) :
    G.nerveEval g l (TensorProduct.map φ.pullNerve.toLinearMap φ.pull.toLinearMap t) =
      J.nerveEval (φ.point g) (l.map φ.first.point) t := by
  induction t using TensorProduct.inductionOn with
  | tmul f a =>
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      nerveEval_tmul, pullNerve_eval, nerveEval_tmul, point_eval]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem pullNerve_coact (f : J.FirstCochains) :
    G.nerveRepresentation.coact (φ.pullNerve f) =
      TensorProduct.map φ.pullNerve.toLinearMap φ.pull.toLinearMap (J.nerveRepresentation.coact f) := by
  apply G.nerveEval_ext
  intro R _ _ g l
  rw [nerveEval_coact, pullNerve_eval, nerveEval_pull, nerveEval_coact, List.map_map, List.map_map]
  exact congrArg (fun t => f.eval t) (List.map_congr_left fun _ _ => φ.nerve_conjugate g _)

theorem pullNerve_operator (u : G.Dual) (f : J.FirstCochains) :
    G.nerveRepresentation.action u (φ.pullNerve f) =
      φ.pullNerve (J.nerveRepresentation.action (φ.dual u) f) := by
  rw [Bar.FiniteGroup.Comodule.action_apply, pullNerve_coact, Bar.FiniteGroup.Comodule.action_apply]
  generalize J.nerveRepresentation.coact f = t
  induction t using TensorProduct.inductionOn with
  | tmul z a =>
    rw [TensorProduct.map_tmul, Bar.FiniteGroup.slice_simple, Bar.FiniteGroup.slice_simple,
      dual_lin, map_smul]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Restrict full regular cohomology classes. -/
abbrev pullRegularH : J.FirstRegularH →ₐ[K] G.FirstRegularH :=
  Bar.Nerve.Regular.restriction φ.first

theorem pullRegularH_grade {p : ℕ} {x : J.FirstRegularH} (h : x ∈ J.firstDegree p) :
    φ.pullRegularH x ∈ G.firstDegree p := Bar.Nerve.Regular.restriction_degree _ h

theorem pullRegularH_class (z : J.FirstCocycles) :
    φ.pullRegularH (J.firstClass z) = G.firstClass
      ⟨φ.pullNerve z.val, (Bar.Nerve.pullCycles φ.first.dual φ.first.dual_aug
        (functions G.firstGroup) (functions J.firstGroup) z).prop⟩ :=
  Bar.Nerve.Regular.restriction_class _ _

end Hom

end
end CharTwo.AffineGroup
