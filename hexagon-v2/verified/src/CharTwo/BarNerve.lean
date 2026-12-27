import CharTwo.BarNerveDegreeExt
import CharTwo.BarNerveDegreeScalar
import CharTwo.BarNerveScalarGeometry

/-!
# The rational first-kernel complex on powers

`Degree.normalEquiv` and `normalizedFunctions` give the comparison on
cochains. The full unnormalized quotient in one degree is `G.NerveH n`.
Its equivalence `G.nerveExt n` with derived self-Ext preserves products,
actions and restriction. The total algebra is `G.FirstRegularH`.
Here the individual comparison is related directly to field change
and to the geometric evaluation formula.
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
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_dist finiteAug

open Bar.Nerve.Degree
variable {n : ℕ}
set_option maxHeartbeats 850000

theorem nerveExt_tensor (x : L ⊗[K] G.NerveH n) :
    ((G.extendField L).nerveExt n (G.extendNerveH L n x)).val =
      G.extendExt L (((G.FirstExtq n).subtype.comp (G.nerveExt n).toLinearMap).baseChange L x) := by
  rw [nerveExt_val, extendNerveH_total, extendRegularH_ext]
  apply congrArg (G.extendExt L)
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Algebra.TensorProduct.map_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

namespace Reductive
variable {G} (h : G.Reductive)

/-- A direct test of the geometric value of a cocycle on one power.
The projection inserts the normalization correction for full cochains. -/
theorem nerveExt_value (z : closed G.firstGroup n) (a : G.Cone) :
    (h.extEvaluation (G.nerveExt n (classMap G.firstGroup n z)).val).val = a ↔
      ∀ {R : Type} [CommRing R] [Algebra K R] (p : G.Cone →ₐ[K] R) (l : List (SquareParam R))
        (hl : l.length = n),
        atTuple (l.map (G.nerveTangent (p.comp G.polyD.restrict))) ((List.length_map _).trans hl)
          (projection G.firstGroup n z.val) = (l.map Subtype.val).prod * p a := by
  rw [nerveExt_val, total_class]
  have e := h.regularEvaluation_iff (z := cycle G.firstGroup n z) (incl_degree z.val) a
  refine e.trans ?_
  simp only [← eval_incl, incl_projection]
  rfl

/-- On normalized cocycles one simply evaluates the coordinate
function itself on the infinitesimal tuple. -/
theorem nerveExt_normal_value (z : closed G.firstGroup n) (hz : z.val ∈ normalized G.firstGroup n)
    (a : G.Cone) :
    (h.extEvaluation (G.nerveExt n (classMap G.firstGroup n z)).val).val = a ↔
      ∀ {R : Type} [CommRing R] [Algebra K R] (p : G.Cone →ₐ[K] R) (l : List (SquareParam R))
        (hl : l.length = n),
        atTuple (l.map (G.nerveTangent (p.comp G.polyD.restrict))) ((List.length_map _).trans hl)
          z.val = (l.map Subtype.val).prod * p a := by
  rw [h.nerveExt_value, (projection_fixed _).mpr hz]

end Reductive


end
end CharTwo.AffineGroup
