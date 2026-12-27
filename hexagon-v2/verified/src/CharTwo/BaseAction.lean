import CharTwo.BarScalarRational

/-!
# Change of field on conjugation and the Tate action

A rational action commutes with extension of scalars if its point action
commutes with restriction on all test algebras. The conjugation action
satisfies this criterion directly. We pass to fixed functions and then
to their classes, keeping both the test points and the tensor formula.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct

namespace Scalar.Extends
variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {i : B →+* C} (h : Extends K L i)
    {G : AffineGroup K A} (X : G.AlgebraAction B) (Y : (G.extendField L).AlgebraAction C)

theorem coaction_of_point
    (he : ∀ (R : Type) [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
      (p : C →ₐ[L] R) (g : (G.extendField L).Point R),
      h.point (Y.point p g) = X.point (h.point p) (G.restrictPoint L R g))
    (x : B) : Y.ρ (i x) = h.coactionMap A (X.ρ x) := by
  let R := C ⊗[L] (L ⊗[K] A)
  let : Algebra L R := inferInstance
  let : Algebra K R := Algebra.compHom R (algebraMap K L)
  let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := R) fun _ => rfl
  let p : C →ₐ[L] R := includeLeft
  let g : (G.extendField L).Point R := ⟨includeRight⟩
  have hx := DFunLike.congr_fun (he R p g) x
  rw [point_apply,show Y.point p g = Y.ρ from Y.point_universal,X.point_def] at hx
  refine hx.trans ?_
  generalize X.ρ x = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b a =>
    rw [productMap_apply_tmul,h.point_apply,G.restrictPoint_eval,h.coactionMap_tmul]
    change (i b ⊗ₜ[L] (1 : L ⊗[K] A)) * ((1:C) ⊗ₜ[L] ((1:L) ⊗ₜ[K] a)) = _
    rw [tmul_mul_tmul,mul_one,one_mul]

theorem part_of_coaction
    (he : ∀ x, Y.ρ (i x) = h.coactionMap A (X.ρ x))
    (u : L →ₗ[K] K) (v : (G.extendField L).Dual) (x : B) :
    h.part u (Y.rep.action v (i x)) = X.rep.action (G.lowerDual L u v) x := by
  change h.part u (Bar.FiniteGroup.slice v.lin (Y.ρ (i x))) = _
  rw [he,h.coactionMap_part]
  rfl

end Scalar.Extends

namespace AffineGroup
open Frontier.Tate Symbol
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]

theorem scalar_conjugation (x : A) :
    (G.extendField L).conjugation.ρ (Scalar.incl K L A x) =
      (Scalar.Extends.original K L A).coactionMap A (G.conjugation.ρ x) := by
  apply (Scalar.Extends.original K L A).coaction_of_point
  intro R _ _ _ _ p g
  rw [conjugation_point,conjugation_point]
  change (G.restrictPoint L R (g⁻¹ * ⟨p⟩ * g)).eval =
    ((G.restrictPoint L R g)⁻¹ * G.restrictPoint L R ⟨p⟩ * G.restrictPoint L R g).eval
  rw [map_mul,map_mul,map_inv]

theorem scalarFixed_action (u : L →ₗ[K] K) (v : (G.extendField L).Dual)
    (a : fixedRing G.σ.toRingHom) :
    ((Scalar.Extends.original K L A).fixed (G.extendField_inv L)).part u
      ((G.extendField L).fixedAction.rep.action v (G.scalarFixed L a)) =
      G.fixedAction.rep.action (G.lowerDual L u v) a := by
  apply Subtype.ext
  rw [Scalar.Extends.part_fixed,fixed_action_val,fixed_action_val]
  exact (Scalar.Extends.original K L A).part_of_coaction _ _ (G.scalar_conjugation L) u v a.val

theorem scalarT_action (u : L →ₗ[K] K) (v : (G.extendField L).Dual) (x : G.T) :
    (G.scalarT_extends L).part u ((G.extendField L).tateAction.rep.action v (G.scalarT L x)) =
      G.tateAction.rep.action (G.lowerDual L u v) x := by
  obtain ⟨a,rfl⟩ := Symbol.cls_surjective _ x
  rw [G.scalarT_cls,tate_action_cls,tate_action_cls]
  exact ((Scalar.Extends.original K L A).part_cls (G.extendField_inv L) u _).trans
    (congrArg (Symbol.cls _) (G.scalarFixed_action L u v a))

theorem scalarT_coaction (x : G.T) :
    (G.extendField L).tateAction.ρ (G.scalarT L x) =
      (G.scalarT_extends L).coactionMap A (G.tateAction.ρ x) :=
  (G.scalarT_extends L).coaction_of_part _ _ (G.scalarT_action L) x

theorem scalarT_point {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : (G.extendField L).T →ₐ[L] R) (g : (G.extendField L).Point R) :
    (G.scalarT_extends L).point ((G.extendField L).tateAction.point p g) =
      G.tateAction.point ((G.scalarT_extends L).point p) (G.restrictPoint L R g) :=
  (G.scalarT_extends L).point_of_coaction _ _ (G.scalarT_coaction L) p g

end AffineGroup
end
end CharTwo

