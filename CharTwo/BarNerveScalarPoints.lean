import CharTwo.BarNerveScalar

/-!
# Field change on regular functions really is change of coordinates
Over any algebra over the larger field, evaluate the original
cochain on the corresponding points over the smaller field.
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

section Points
variable (R : Type) [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]

omit [Algebra.FiniteType K A] [CharP K 2] [Algebra K R] [IsScalarTower K L R] in
theorem firstScalar_point_ext {x y : (G.extendField L).firstGroup.Point R}
    (h : ∀ a, x.eval (G.scalarFirst L a) = y.eval (G.scalarFirst L a)) : x = y := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨t,rfl⟩ := (G.extendFirst L).surjective a
  induction t using TensorProduct.inductionOn with
  | tmul c a =>
    rw [← Scalar.smul_one L, map_smul, G.extendFirst_one, map_smul, map_smul, h]
  | add u v hu hv => simp only [map_add,hu,hv]

def firstRestrictPoint :
    (G.extendField L).firstGroup.Point R ≃* G.firstGroup.Point R where
  toFun x := ⟨(G.scalarFirst_extends L).point x.eval⟩
  invFun x := ⟨(Scalar.extend L x.eval).comp (G.extendFirst L).symm.toAlgHom⟩
  left_inv x := by
    apply G.firstScalar_point_ext L R
    intro a
    change Scalar.extend L ((G.scalarFirst_extends L).point x.eval)
      ((G.extendFirst L).symm (G.scalarFirst L a)) = _
    rw [← G.extendFirst_one, AlgEquiv.symm_apply_apply, Scalar.extend_one,
      Scalar.Extends.point_apply, G.extendFirst_one]
  right_inv x := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change Scalar.extend L x.eval ((G.extendFirst L).symm (G.scalarFirst L a)) = _
    rw [← G.extendFirst_one, AlgEquiv.symm_apply_apply, Scalar.extend_one]
  map_mul' x y := by
    apply G.nerveInclusion_injective R
    rw [map_mul]
    change G.restrictPoint L R ((G.extendField L).firstInclusion.point (x*y)) =
      G.restrictPoint L R ((G.extendField L).firstInclusion.point x) *
        G.restrictPoint L R ((G.extendField L).firstInclusion.point y)
    rw [map_mul, map_mul]

omit [Algebra.FiniteType K A] in
theorem firstRestrictPoint_eval (x : (G.extendField L).firstGroup.Point R) (a : G.First) :
    (G.firstRestrictPoint L R x).eval a = x.eval (G.scalarFirst L a) := rfl

omit [Algebra.FiniteType K A] in
theorem firstRestrictPoint_inclusion (x : (G.extendField L).firstGroup.Point R) :
    G.firstInclusion.point (G.firstRestrictPoint L R x) =
      G.restrictPoint L R ((G.extendField L).firstInclusion.point x) := rfl

omit [Algebra.FiniteType K A] in
theorem firstRestrictPoint_conjugate (g : (G.extendField L).Point R)
    (x : (G.extendField L).firstGroup.Point R) :
    G.firstRestrictPoint L R ((G.extendField L).nerveConjugate g x) =
      G.nerveConjugate (G.restrictPoint L R g) (G.firstRestrictPoint L R x) := by
  apply G.nerveInclusion_injective R
  rw [firstRestrictPoint_inclusion, nerveConjugate_inclusion, nerveConjugate_inclusion,
    firstRestrictPoint_inclusion, map_mul, map_mul, map_inv]

theorem scalar_point_expand (x : (G.extendField L).firstGroup.Point R)
    (a : (G.extendField L).First) :
    x.eval a = ∑ i, (G.firstRestrictPoint L R x).eval (bvec K G.First i) *
      algebraMap L R ((G.scalarDist L (functional G.firstGroup i)).lin a) := by
  obtain ⟨t,rfl⟩ := (G.extendFirst L).surjective a
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht, mul_add, Finset.sum_add_distrib]
  | tmul c a =>
    rw [← Scalar.smul_one L, map_smul, G.extendFirst_one, map_smul, Algebra.smul_def,
      ← G.firstRestrictPoint_eval L R, point_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul, G.scalarDist_apply, ← IsScalarTower.algebraMap_apply,
      mul_left_comm]

theorem scalarNerve_value (l : List ((G.extendField L).firstGroup.Point R))
    (f : Bar.Cochain K G.Dist) :
    value l ((G.nerveChange L).cochain f) = value (l.map (G.firstRestrictPoint L R)) f := by
  induction l generalizing f with
  | nil =>
    rw [List.map_nil, value_nil, value_nil]
    exact (congrArg (algebraMap L R) ((G.nerveChange L).cochain_apply f [])).trans
      (IsScalarTower.algebraMap_apply K L R _).symm
  | cons x l ih =>
    rw [value_split _ _ _ (G.scalar_point_expand L R x), List.map_cons, value_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (_ * ·)
      ((congrArg (value l) ((G.nerveChange L).cochain_shift _ f)).trans (ih _))

theorem scalarNerve_eval (l : List ((G.extendField L).firstGroup.Point R))
    (f : G.FirstCochains) :
    (G.scalarNerve L f).eval l = f.eval (l.map (G.firstRestrictPoint L R)) := by
  obtain ⟨f,rfl⟩ := (functions G.firstGroup).surjective f
  rw [scalarNerve_functions, eval_functions, eval_functions]
  exact G.scalarNerve_value L R l f

theorem extendNerve_eval (l : List ((G.extendField L).firstGroup.Point R))
    (c : L) (f : G.FirstCochains) :
    (G.extendNerve L (c ⊗ₜ[K] f)).eval l =
      algebraMap L R c * f.eval (l.map (G.firstRestrictPoint L R)) := by
  rw [extendNerve_tmul, ← evalLinear_apply, map_smul, evalLinear_apply, Algebra.smul_def,
    scalarNerve_eval]

end Points

end
end CharTwo.AffineGroup
