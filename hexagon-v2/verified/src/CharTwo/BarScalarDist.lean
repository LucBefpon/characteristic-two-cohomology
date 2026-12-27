import CharTwo.BarScalarFirst

/-!
# Extension of first-kernel distributions

The canonical map on the first kernel is a group-scheme isomorphism
in coordinates. Extending linear forms along it preserves convolution
and augmentation.
-/

namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem scalarFirst_Δ (x : G.First) :
    (G.extendField L).firstGroup.Δ (G.scalarFirst L x) =
      Algebra.TensorProduct.map (G.extendFirst L).toAlgHom (G.extendFirst L).toAlgHom
        (Scalar.tensor K L G.First G.First (G.firstGroup.Δ x)) := by
  obtain ⟨a,rfl⟩ := G.π_surjective x
  rw [G.scalarFirst_π, firstGroup_Δ, Scalar.incl_apply, G.extendField_Δ, G.firstGroup_Δ]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add,ht,hu]
  | tmul a b =>
    simp only [Scalar.tensor_tmul, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
      G.extendFirst_one, G.scalarFirst_π, Scalar.incl_apply]

theorem extendFirst_Δ (x : L ⊗[K] G.First) :
    (G.extendField L).firstGroup.Δ (G.extendFirst L x) =
      Algebra.TensorProduct.map (G.extendFirst L).toAlgHom (G.extendFirst L).toAlgHom
        ((G.firstGroup.extendField L).Δ x) := by
  induction x using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add,ht,hu]
  | tmul c x =>
    rw [← Scalar.smul_one, map_smul, map_smul, map_smul, map_smul,
      G.extendFirst_one, extendField_Δ, G.scalarFirst_Δ]

def extendFirstHom : (G.extendField L).firstGroup.Hom (G.firstGroup.extendField L) :=
  Hom.ofComul (G.extendFirst L).toAlgHom (G.extendFirst_Δ L)

omit [CharP K 2] in
theorem scalarDist_ext {u v : (G.extendField L).Dist}
    (h : ∀ x, u.lin (G.scalarFirst L x) = v.lin (G.scalarFirst L x)) : u = v := by
  apply Dual.ext
  intro y
  obtain ⟨s, hs⟩ := (G.scalarFirst_extends L).expand y
  rw [← hs,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

private def liftDist (u : G.Dist) : (G.extendField L).Dist :=
  Dual.ofLin _ <| (Algebra.TensorProduct.rid K L L).toLinearMap.comp
    ((u.lin.baseChange L).comp (G.extendFirst L).symm.toLinearMap)

private theorem liftDist_apply (u : G.Dist) (x : G.First) :
    (G.liftDist L u).lin (G.scalarFirst L x) = algebraMap K L (u.lin x) := by
  change Algebra.TensorProduct.rid K L L
    (u.lin.baseChange L ((G.extendFirst L).symm (G.scalarFirst L x))) = _
  rw [← G.extendFirst_one,AlgEquiv.symm_apply_apply,LinearMap.baseChange_tmul,
    Algebra.TensorProduct.rid_tmul,Algebra.algebraMap_eq_smul_one]

def scalarDist : G.Dist →+* (G.extendField L).Dist where
  toFun := G.liftDist L
  map_zero' := G.scalarDist_ext L fun x => by
    rw [G.liftDist_apply,Dual.lin_zero,LinearMap.zero_apply,map_zero]; rfl
  map_add' u v := G.scalarDist_ext L fun x => by
    rw [G.liftDist_apply,Dual.lin_add,Dual.lin_add,LinearMap.add_apply,LinearMap.add_apply,
      G.liftDist_apply,G.liftDist_apply,map_add]
  map_one' := G.scalarDist_ext L fun x => by
    obtain ⟨a,rfl⟩ := G.π_surjective x
    rw [G.liftDist_apply,Dual.lin_one,Dual.lin_one,G.scalarFirst_π,AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply,firstGroup_ε,firstGroup_ε,Scalar.incl_apply,G.extendField_ε]
  map_mul' u v := G.scalarDist_ext L fun x => by
    rw [G.liftDist_apply,Dual.mul_apply,Dual.mul_apply,G.scalarFirst_Δ]
    generalize G.firstGroup.Δ x = t
    induction t using TensorProduct.inductionOn with
    | add t w ht hw => simp only [map_add,ht,hw]
    | tmul a b =>
      simp only [Scalar.tensor_tmul,Algebra.TensorProduct.map_tmul,AlgEquiv.coe_toAlgHom,
        G.extendFirst_one,pair_tmul,G.liftDist_apply,map_mul]

theorem scalarDist_apply (u : G.Dist) (x : G.First) :
    (G.scalarDist L u).lin (G.scalarFirst L x) = algebraMap K L (u.lin x) :=
  G.liftDist_apply L u x

theorem scalarDist_aug (u : G.Dist) :
    (G.extendField L).aug (G.scalarDist L u) = algebraMap K L (G.aug u) := by
  have h := G.scalarDist_apply L u 1
  rw [map_one] at h
  exact h

theorem scalarDist_smul (c : K) (u : G.Dist) :
    G.scalarDist L (c • u) = algebraMap K L c • G.scalarDist L u := by
  apply G.scalarDist_ext L
  intro x
  rw [G.scalarDist_apply, Dual.lin_smul,Dual.lin_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,G.scalarDist_apply,map_mul]

def scalarAug (u : G.Aug) : (G.extendField L).Aug :=
  ⟨G.scalarDist L u.val, by
    change (G.extendField L).aug (G.scalarDist L u.val) = 0
    rw [G.scalarDist_aug, show G.aug u.val = 0 from u.property,map_zero]⟩

theorem scalarAug_mul (x y : G.Aug) :
    G.scalarAug L (x*y) = G.scalarAug L x * G.scalarAug L y :=
  Subtype.ext (map_mul (G.scalarDist L) x.val y.val)

theorem scalarAug_add (x y : G.Aug) :
    G.scalarAug L (x+y) = G.scalarAug L x + G.scalarAug L y :=
  Subtype.ext (map_add (G.scalarDist L) x.val y.val)

theorem scalarAug_smul (c : K) (x : G.Aug) :
    G.scalarAug L (c • x) = algebraMap K L c • G.scalarAug L x :=
  Subtype.ext (G.scalarDist_smul L c x.val)

theorem scalarAug_eval (a : A) (x : G.Aug) :
    (G.extendField L).evalAug (Scalar.incl K L A a) (G.scalarAug L x) =
      algebraMap K L (G.evalAug a x) := G.scalarDist_apply L x.val (G.π a)

end
end CharTwo.AffineGroup
