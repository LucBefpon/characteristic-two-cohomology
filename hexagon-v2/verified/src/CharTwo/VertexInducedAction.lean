import CharTwo.VertexRationalMaps
import CharTwo.Conjugation

/-!
# Left translation of induced sections on the whole group scheme

The left regular coaction is the pullback along (x,g) ↦ g⁻¹ x.
Its restriction to each space of induced sections is characterized
by the same formula on every test algebra, with values computed on
arbitrary scalar extensions of those sections.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B S Λ : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
    (G : AffineGroup K A)

def leftRegularMap : A →ₐ[K] A ⊗[K] A :=
  ((G.input A)⁻¹ * G.leftPoint (AlgHom.id K A)).eval

theorem leftRegular_eval (p : A →ₐ[K] S) (g : G.Point S) :
    actValue G.leftRegularMap p g = (g⁻¹ * ⟨p⟩).eval := by
  let f := productMap p g.eval
  have e₁ : Point.extend f (G.leftPoint (AlgHom.id K A)) = (⟨p⟩ : G.Point S) :=
    Point.ext (AlgHom.ext (product_left _ _))
  have e₂ : Point.extend f (G.input A) = g :=
    Point.ext (AlgHom.ext (product_right _ _))
  change (Point.extend f ((G.input A)⁻¹ * G.leftPoint (AlgHom.id K A))).eval = _
  rw [map_mul,map_inv,e₁,e₂]

def leftRegular : G.AlgebraAction A where
  ρ := G.leftRegularMap
  one p := by rw [leftRegular_eval,inv_one,one_mul]
  mul p g h := by
    rw [leftRegular_eval,leftRegular_eval,leftRegular_eval]
    change ((g*h)⁻¹ * (⟨p⟩ : G.Point _)).eval = (h⁻¹ * (g⁻¹ * ⟨p⟩)).eval
    rw [mul_inv_rev,mul_assoc]

theorem leftRegular_point (g y : G.Point S) :
    G.leftRegular.point y.eval g = (g⁻¹*y).eval := G.leftRegular_eval y.eval g

theorem leftRegular_points : G.leftRegular.rep.onPoints = G.regularL := by
  ext g a
  rw [AlgebraAction.act_rep]
  exact DFunLike.congr_fun (G.leftRegular_point (base A g) G.generic) a

variable {G}

theorem AlgebraAction.testValue (X : G.AlgebraAction B) (p : B →ₐ[K] S)
    (g : G.Point S) (x : S ⊗[K] B) :
    LinearMap.liftBaseChange S p.toLinearMap (X.rep.onTest S g x) =
      LinearMap.liftBaseChange S (X.point p g).toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s x =>
    rw [Representation.onTest_tmul,map_smul,LinearMap.liftBaseChange_tmul]
    apply congrArg (s • ·)
    change LinearMap.liftBaseChange S p.toLinearMap
      (Representation.specialize g.eval.toLinearMap (X.ρ x)) = X.point p g x
    rw [X.point_def]
    generalize X.ρ x = t
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => simp only [map_add,ht,hr]
    | tmul b a =>
      rw [Representation.specialize_tmul,LinearMap.liftBaseChange_tmul,
        productMap_apply_tmul,smul_eq_mul]
      exact mul_comm (g.eval a) (p b)

namespace Induced
variable (hd : G.separating) (W : Symbol.Weights K (G.Point K) Λ) (i : Λ)

theorem regular_inj (h : G.separating) : Function.Injective G.regular.toLinearMap :=
  fun _ _ e => h fun g => congrFun e g

/-- The actual regular function on G corresponding to a section. -/
def coordinate : G.Induced W i →ₗ[K] A :=
  (LinearEquiv.ofInjective G.regular.toLinearMap (regular_inj hd)).symm.toLinearMap.comp
    ((G.Induced W i).subtype.codRestrict _ (fun x => x.property.1))

theorem regular_coordinate (x : G.Induced W i) :
    G.regular (coordinate hd W i x) = x.val := by
  let e := LinearEquiv.ofInjective G.regular.toLinearMap (regular_inj hd)
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x.val,x.property.1⟩)

theorem inj : Function.Injective (coordinate hd W i) := by
  intro x y h
  apply Subtype.ext
  rw [←regular_coordinate hd W i x,h,regular_coordinate]

theorem translate (g : G.Point K) (x : G.Induced W i) :
    G.leftRegular.rep.onPoints g (coordinate hd W i x) =
      coordinate hd W i (inducedAct W i g x) := by
  apply regular_inj hd
  change G.regular _ = G.regular _
  rw [G.leftRegular_points,regular_coordinate]
  funext y
  rw [regular_left,regular_coordinate,inducedAct_apply]

theorem rational :
    ∃! V : G.Representation (G.Induced W i),
      V.Intertwines G.leftRegular.rep (coordinate hd W i) ∧ V.onPoints = inducedAct W i :=
  Representation.restrict_points hd G.leftRegular.rep (coordinate hd W i) (inj hd W i)
    (inducedAct W i) (translate hd W i)

def rep : G.Representation (G.Induced W i) :=
  (rational hd W i).choose

theorem intertwines : (rep hd W i).Intertwines G.leftRegular.rep (coordinate hd W i) :=
  (rational hd W i).choose_spec.1.1

theorem onPoints : (rep hd W i).onPoints = inducedAct W i :=
  (rational hd W i).choose_spec.1.2

theorem unique (V : G.Representation (G.Induced W i)) (hv : V.onPoints = inducedAct W i) :
    V = rep hd W i := by
  apply Representation.equals_on_points hd
  intro g x
  rw [hv,onPoints]

def value (y : G.Point S) : S ⊗[K] ↥(G.Induced W i) →ₗ[S] S :=
  (LinearMap.liftBaseChange S y.eval.toLinearMap).comp ((coordinate hd W i).baseChange S)

theorem value_tmul (y : G.Point S) (s : S) (x : G.Induced W i) :
    value hd W i y (s ⊗ₜ[K] x) = s * y.eval (coordinate hd W i x) := by
  rw [value,LinearMap.comp_apply,LinearMap.baseChange_tmul,LinearMap.liftBaseChange_tmul]
  rfl

/-- The induced action on any test algebra, evaluated at any point. -/
theorem onTest (g y : G.Point S) (x : S ⊗[K] ↥(G.Induced W i)) :
    value hd W i y ((rep hd W i).onTest S g x) = value hd W i (g⁻¹*y) x := by
  unfold value
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    ←(Representation.intertwines_test _ _ _).mp (intertwines hd W i) S g x,
    G.leftRegular.testValue,G.leftRegular_point]

end Induced
end
end CharTwo.AffineGroup
