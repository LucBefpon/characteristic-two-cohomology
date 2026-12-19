import CharTwo.BarNerveScalarPoints
import CharTwo.BarNerveAction

/-!
# Scalar extension of regular cohomology
The field map is induced by extending the actual functions on each
power. It identifies the entire cohomology algebra after tensoring,
with its grading and restrictions.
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
set_option maxHeartbeats 650000

def scalarNerveCycles : G.FirstCocycles →+* (G.extendField L).FirstCocycles where
  toFun z := ⟨G.scalarNerve L z.val, by
    change (G.extendField L).firstD _ = 0
    rw [← G.scalarNerve_d, show G.firstD z.val = 0 from z.prop, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

@[simp] theorem scalarNerveCycles_val (z : G.FirstCocycles) :
    (G.scalarNerveCycles L z).val = G.scalarNerve L z.val := rfl

def scalarRegularH : G.FirstRegularH →+* (G.extendField L).FirstRegularH :=
  (G.extendField L).regularBar.symm.toAlgHom.toRingHom.comp
    ((G.scalarBarH L).comp G.regularBar.toAlgHom.toRingHom)

theorem scalarRegularH_bar (x : G.FirstRegularH) :
    (G.extendField L).regularBar (G.scalarRegularH L x) = G.scalarBarH L (G.regularBar x) :=
  (G.extendField L).regularBar.apply_symm_apply _

theorem scalarRegularH_class (z : G.FirstCocycles) :
    G.scalarRegularH L (G.firstClass z) =
      (G.extendField L).firstClass (G.scalarNerveCycles L z) := by
  apply (G.extendField L).regularBar.injective
  rw [scalarRegularH_bar, regularBar_class, regularBar_class, scalarBarH_cls]
  apply congrArg (Bar.cls L (G.extendField L).Aug)
  apply Subtype.ext
  exact (G.scalarNerve_distributions L z.val).symm

theorem scalarRegularH_extends : Scalar.Extends K L (G.scalarRegularH L) :=
  (G.scalarBarH_extends L).transport G.regularBar.symm (G.extendField L).regularBar.symm
    (fun x => by
      apply (G.extendField L).regularBar.injective
      rw [scalarRegularH_bar, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply])

def extendRegularH : L ⊗[K] G.FirstRegularH ≃ₐ[L] (G.extendField L).FirstRegularH :=
  (G.scalarRegularH_extends L).equiv

theorem extendRegularH_tmul (c : L) (x : G.FirstRegularH) :
    G.extendRegularH L (c ⊗ₜ[K] x) = c • G.scalarRegularH L x :=
  (G.scalarRegularH_extends L).equiv_tmul c x

theorem extendRegularH_class (c : L) (z : G.FirstCocycles) :
    G.extendRegularH L (c ⊗ₜ[K] G.firstClass z) =
      c • (G.extendField L).firstClass (G.scalarNerveCycles L z) := by
  rw [extendRegularH_tmul, scalarRegularH_class]

theorem extendRegularH_bar (x : L ⊗[K] G.FirstRegularH) :
    (G.extendField L).regularBar (G.extendRegularH L x) =
      G.extendBarH L (Algebra.TensorProduct.map (AlgHom.id L L) G.regularBar.toAlgHom x) :=
  (G.scalarRegularH_extends L).tensor_square_apply (G.scalarBarH_extends L)
    G.regularBar.toAlgHom (G.extendField L).regularBar.toAlgHom (G.scalarRegularH_bar L) x

def firstComponent (n : ℕ) : Module.End K G.FirstRegularH :=
  G.regularBar.symm.toLinearMap.comp ((Bar.component K G.Aug n).comp G.regularBar.toLinearMap)

theorem firstComponent_bar (x : G.FirstRegularH) (n : ℕ) :
    G.regularBar (G.firstComponent n x) = Bar.component K G.Aug n (G.regularBar x) :=
  G.regularBar.apply_symm_apply _

theorem scalarRegularH_component (n : ℕ) (x : G.FirstRegularH) :
    (G.extendField L).firstComponent n (G.scalarRegularH L x) =
      G.scalarRegularH L (G.firstComponent n x) := by
  apply (G.extendField L).regularBar.injective
  rw [(G.extendField L).firstComponent_bar, G.scalarRegularH_bar L, G.scalarRegularH_bar L,
    G.firstComponent_bar,
    G.scalarBarH_component]

theorem extendRegularH_degree (n : ℕ) :
    ((G.firstDegree n).baseChange L).map (G.extendRegularH L).toLinearMap =
      (G.extendField L).firstDegree n := by
  apply (G.scalarRegularH_extends L).grade_projection _ _ _ _ (G.scalarRegularH_component L n)
  · intro x
    rw [← regularBar_grade, firstComponent_bar]
    exact Bar.component_mem _ _ _ _
  · intro y hy
    apply (G.extendField L).regularBar.injective
    rw [firstComponent_bar, Bar.component_same ((G.extendField L).regularBar_grade.mpr hy)]
  · intro x hx
    rw [← regularBar_grade, scalarRegularH_bar]
    exact G.scalarBarH_degree L (G.regularBar_grade.mpr hx)

namespace Hom
variable {G} {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {J : AffineGroup K B} (φ : G.Hom J)

theorem scalarNerve_natural (f : J.FirstCochains) :
    (φ.scalarExtension L).pullNerve (J.scalarNerve L f) = G.scalarNerve L (φ.pullNerve f) := by
  obtain ⟨z,rfl⟩ := (functions J.firstGroup).surjective f
  rw [scalarNerve_functions, pullNerve, pullNerve, Bar.Nerve.Regular.pullback_functions,
    Bar.Nerve.Regular.pullback_functions, scalarNerve_functions]
  apply congrArg (functions _)
  apply (G.nerveChange L).unique
  intro l
  rw [pull_apply, Bar.Change.cochain_apply, pull_apply]
  have e : (l.map (G.nerveChange L).into).map (φ.scalarExtension L).first.dual =
      (l.map φ.first.dual).map (J.nerveChange L).into := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => φ.scalarDist_natural L x
  rw [e, Bar.Change.cochain_apply]

theorem extendNerve_natural (x : L ⊗[K] J.FirstCochains) :
    (φ.scalarExtension L).pullNerve (J.extendNerve L x) =
      G.extendNerve L (Algebra.TensorProduct.map (AlgHom.id L L) φ.pullNerve x) := by
  induction x using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add,hs,ht]
  | tmul c f =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, extendNerve_tmul, extendNerve_tmul,
      map_smul, φ.scalarNerve_natural L]

theorem scalarRegularH_natural (x : J.FirstRegularH) :
    (φ.scalarExtension L).pullRegularH (J.scalarRegularH L x) =
      G.scalarRegularH L (φ.pullRegularH x) := by
  apply (G.extendField L).regularBar.injective
  rw [regularBar_pull, scalarRegularH_bar, scalarRegularH_bar, regularBar_pull,
    φ.scalarBarH_natural]

theorem extendRegularH_natural (x : L ⊗[K] J.FirstRegularH) :
    (φ.scalarExtension L).pullRegularH (J.extendRegularH L x) =
      G.extendRegularH L (Algebra.TensorProduct.map (AlgHom.id L L) φ.pullRegularH x) :=
  (J.scalarRegularH_extends L).tensor_square_apply (G.scalarRegularH_extends L)
    φ.pullRegularH (φ.scalarExtension L).pullRegularH (φ.scalarRegularH_natural L) x

end Hom

end
end CharTwo.AffineGroup
