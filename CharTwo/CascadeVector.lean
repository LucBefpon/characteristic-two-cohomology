import CharTwo.CascadeTangent
import CharTwo.LocalBorelFamily

/-!
# The first coefficient of the ordered cascade product

The jet multiplication identity computes the differential in the
ambient group, so the vectors used in the local comparison are exactly
the terms in the velocity of the family defining the symbol map.
-/
namespace CharTwo.AffineGroup
open Polynomial CharTwo.Local.Jet CharTwo.Symbol.Jets
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag}

namespace Point

def pathTerm (x : G.Point K[X]) (n : Fin 3) : G.Dual :=
  term G n (extend (cut K 3) x).eval.toLinearMap

theorem pathTerm_apply (x : G.Point K[X]) (n : Fin 3) (a : A) :
    (x.pathTerm n).lin a = (x.eval a).coeff n := component_cut _ n

theorem pathTerm_one : (1 : G.Point K[X]).pathTerm 1 = 0 := by
  ext a
  rw [pathTerm_apply,one_eval,Polynomial.algebraMap_eq,coeff_C,ite_eq_right (by decide)]
  rfl

theorem pathTerm_zero {x : G.Point K[X]} (h : specializeAt 0 x = 1) :
    x.pathTerm 0 = 1 := by
  ext a
  rw [pathTerm_apply,Fin.val_zero,coeff_zero_eq_eval_zero,← specializeAt_eval,h,one_eval,
    Algebra.algebraMap_self_apply]
  rfl

theorem pathTerm_mul {x y : G.Point K[X]} (hx : specializeAt 0 x = 1)
    (hy : specializeAt 0 y = 1) :
    (x*y).pathTerm 1 = x.pathTerm 1 + y.pathTerm 1 := by
  rw [pathTerm,map_mul,Point.mul_lin,conv_first]
  change x.pathTerm 0 * y.pathTerm 1 + x.pathTerm 1 * y.pathTerm 0 = _
  rw [pathTerm_zero hx,pathTerm_zero hy,one_mul,mul_one,add_comm]

end Point

namespace Flag.Data.RootGroups
variable [CharP K 2] [Infinite K] {d : F.Data} (p : d.RootGroups)

theorem list_term (l : List d.cascade) :
    let b := (l.map fun i => (p.member i).minus.path).prod
    Point.specializeAt 0 b = 1 ∧ b.pathTerm 1 =
      (l.map fun i => p.vectors i.val).sum.val := by
  induction l with
  | nil => exact ⟨map_one _,Point.pathTerm_one⟩
  | cons i l ih =>
    obtain ⟨hz,he⟩ := ih
    have h : Point.specializeAt 0 (p.member i).minus.path = 1 := by
      rw [Parameter.path_at,Parameter.zero]
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    refine ⟨by rw [map_mul,h,hz,mul_one],?_⟩
    rw [Point.pathTerm_mul h hz,he,p.vectors_eq (d.recursion.subset i.property)]
    have hi : (p.member i).minus.path.pathTerm 1 = (p.member i).minus.vector.val := by
      ext a
      rw [Point.pathTerm_apply,Parameter.vector_apply]
      rfl
    rw [hi]
    rfl

theorem tangent_sum (h : p.Strong) : ∑ i ∈ d.cascade, p.vectors i = (p.curve h).tangent := by
  have he := (p.list_term d.order).2
  rw [← List.sum_toFinset _ (d.ordered_nodup d.ordered),d.order_finset,
    Finset.sum_attach _ p.vectors] at he
  apply Subtype.ext
  rw [← he]
  ext a
  rw [Point.pathTerm_apply,Arc.tangent_apply]
  rfl

theorem cascadeVector [IsAlgClosed K] (h : p.Strong) :
    d.CascadeVector (p.curve h).tangent p.vectors := by
  refine ⟨fun i hi => ?_,p.tangent_sum h⟩
  rw [p.vectors_eq (d.recursion.subset hi)]
  exact Parameter.vector_weight _

end Flag.Data.RootGroups
end
end CharTwo.AffineGroup
