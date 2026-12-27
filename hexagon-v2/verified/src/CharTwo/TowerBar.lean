import CharTwo.TowerGroup
import CharTwo.DerivedScalar

/-!
# Field towers on distributions and normalized cochains

An independent proof of the tower identity on self-Ext. Evaluation
on words of arbitrary lengths proves the equality before passing to
cohomology. This works even for a nonsmooth affine group.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
  (L M : Type) [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem tower_natural {B : Type} [CommRing B] [Algebra K B] {J : AffineGroup K B}
    (f : G.Hom J) :
    ((f.scalarExtension L).scalarExtension M).comp (G.towerIso L M).hom =
      (J.towerIso L M).hom.comp (f.scalarExtension M) := by
  apply Hom.ext
  apply Algebra.TensorProduct.ext'
  intro c z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [TensorProduct.tmul_add,map_add,map_add,ha,hb]
  | tmul d b =>
    rw [Hom.comp_pull,Hom.comp_pull,Hom.scalarExtension_pull,Hom.scalarExtension_pull,
      towerIso_pull,towerIso_pull,Hom.scalarExtension_pull]

variable [CharP K 2] [CharP L 2] [CharP M 2]

omit [CharP K 2] in
theorem tower_first (x : G.First) :
    (G.towerIso L M).hom.first.pull
      ((G.extendField L).scalarFirst M (G.scalarFirst L x)) = G.scalarFirst M x := by
  obtain ⟨a,rfl⟩ := G.π_surjective x
  let f := (G.towerIso L M).hom
  change f.onFirst _ = _
  rw [scalarFirst_π,scalarFirst_π,scalarFirst_π,Hom.onFirst_π,Scalar.incl_apply,
    Scalar.incl_apply,Scalar.incl_apply]
  rw [show f.pull ((1 : M) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] a)) = (1 : M) ⊗ₜ[K] a from
    (G.towerIso_pull L M _ _ _).trans (by rw [one_smul])]

theorem tower_dist (x : G.Dist) :
    (G.towerIso L M).hom.first.dual (G.scalarDist M x) =
      (G.extendField L).scalarDist M (G.scalarDist L x) := by
  apply (G.extendField L).scalarDist_ext M
  intro u
  obtain ⟨s,hs⟩ := (G.scalarFirst_extends L).expand u
  rw [← hs,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def,map_mul,((G.extendField L).scalarFirst_extends M).scalar,
    ← Algebra.smul_def,map_smul,map_smul,Hom.dual_lin,G.tower_first,
    scalarDist_apply,scalarDist_apply,scalarDist_apply,IsScalarTower.algebraMap_apply K L M]

theorem tower_aug (x : G.Aug) :
    (G.towerIso L M).hom.augMap (G.scalarAug M x) =
      (G.extendField L).scalarAug M (G.scalarAug L x) :=
  Subtype.ext (G.tower_dist L M x.val)

variable [Algebra.FiniteType K A]

theorem tower_bar (z : Bar.Cochain K G.Aug) :
    Bar.cochainMap (G.towerIso L M).hom.augMap
      ((G.extendField L).scalarBar M (G.scalarBar L z)) = G.scalarBar M z := by
  apply G.scalarBar_unique M
  intro w
  rw [Bar.cochainMap_apply,List.map_map,
    show (G.towerIso L M).hom.augMap ∘ G.scalarAug M =
      (G.extendField L).scalarAug M ∘ G.scalarAug L from funext (G.tower_aug L M),
    ← List.map_map,scalarBar_apply,scalarBar_apply,IsScalarTower.algebraMap_apply K L M]

theorem tower_barH (x : G.H) :
    (G.towerIso L M).hom.pullH ((G.extendField L).scalarBarH M (G.scalarBarH L x)) =
      G.scalarBarH M x := by
  obtain ⟨z,rfl⟩ := Bar.cls_surjective K G.Aug x
  exact congrArg (Bar.cls M (G.extendField M).Aug) (Subtype.ext (G.tower_bar L M z.val))

private theorem map_through {R S T U R' S' T' U' : Type}
    (a : R → S) (b : S → T) (c : T → U) (d : R → U)
    (i : R → R') (j : S → S') (k : T → T') (l : U → U')
    (a' : R' → S') (b' : S' → T') (c' : T' → U') (d' : R' → U')
    (hi : Function.Surjective i)
    (ha : ∀ x, a' (i x) = j (a x)) (hb : ∀ x, b' (j x) = k (b x))
    (hc : ∀ x, c' (k x) = l (c x)) (hd : ∀ x, d' (i x) = l (d x))
    (h : ∀ x, c (b (a x)) = d x) (x : R') : c' (b' (a' x)) = d' x := by
  obtain ⟨y,rfl⟩ := hi x
  rw [ha,hb,hc,hd,h]

set_option maxHeartbeats 900000 in
theorem tower_ext_direct (x : G.FirstExt) :
    (G.towerIso L M).hom.pullExt ((G.extendField L).scalarExt M (G.scalarExt L x)) =
      G.scalarExt M x :=
  map_through (G.scalarBarH L) ((G.extendField L).scalarBarH M) (G.towerIso L M).hom.pullH
    (G.scalarBarH M) G.barExt (G.extendField L).barExt ((G.extendField L).extendField M).barExt
    (G.extendField M).barExt (G.scalarExt L) ((G.extendField L).scalarExt M)
    (G.towerIso L M).hom.pullExt (G.scalarExt M) G.barExt.surjective (G.scalarExt_bar L)
    ((G.extendField L).scalarExt_bar M) (G.towerIso L M).hom.pullExt_barExt (G.scalarExt_bar M)
    (G.tower_barH L M) x

end
end CharTwo.AffineGroup

