import PhaseTwo.DerivedCoverTensor

/-!
# An affine group from a Hopf algebra of representative functions
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family
variable {X : Type} [Group X] {S : Subalgebra K (X → K)}

def table (S : Subalgebra K (X → K)) : S ⊗[K] S →ₐ[K] X × X → K :=
  AlgHom.pi fun p => productMap (eval S p.1) (eval S p.2)

omit [Group X] in
theorem table_inj (S : Subalgebra K (X → K)) : Function.Injective (table S) :=
  fun _ _ h => product_ext fun x y => congrFun h (x,y)

def multFun (K X : Type) [Field K] [Group X] : (X → K) →ₐ[K] X × X → K :=
  AlgHom.pi fun p => Pi.evalAlgHom K (fun _ : X => K) (p.1*p.2)

def invFun (K X : Type) [Field K] [Group X] : (X → K) →ₐ[K] X → K :=
  AlgHom.pi fun p => Pi.evalAlgHom K (fun _ : X => K) p⁻¹

structure Hopf (S : Subalgebra K (X → K)) : Prop where
  mul : S ≤ (table S).range.comap (multFun K X)
  inv : S ≤ S.comap (invFun K X)

namespace Hopf
variable (h : Hopf S)

def delta (h : Hopf S) : S →ₐ[K] S ⊗[K] S :=
  (AlgEquiv.ofInjective (table S) (table_inj S)).symm.toAlgHom.comp
    (((multFun K X).comp S.val).codRestrict _ (fun a => h.mul a.property))

def antipode (h : Hopf S) : S →ₐ[K] S :=
  ((invFun K X).comp S.val).codRestrict _ (fun a => h.inv a.property)

theorem product_delta (x y : X) (a : S) :
    productMap (eval S x) (eval S y) (h.delta a) = eval S (x*y) a := by
  let e := AlgEquiv.ofInjective (table S) (table_inj S)
  let q : (table S).range := ⟨multFun K X a.val,h.mul a.property⟩
  exact congrFun (congrArg Subtype.val (e.apply_symm_apply q)) (x,y)

theorem eval_delta (x y : X) :
    (productMap (eval S x) (eval S y)).comp h.delta = eval S (x*y) :=
  AlgHom.ext (h.product_delta x y)

theorem eval_antipode (x : X) : (eval S x).comp h.antipode = eval S x⁻¹ := rfl

omit [Group X] in
theorem eval_constant {B : Type} [CommRing B] [Algebra K B]
    (x : X) (a : B →ₐ[K] K) : (eval S x).comp ((Algebra.ofId K S).comp a) = a :=
  AlgHom.ext fun b => (eval S x).commutes (a b)

def group (h : Hopf S) : AffineGroup K S where
  Δ := h.delta
  ε := eval S 1
  σ := h.antipode
  coassoc a := by
    refine triple_ext ?_
    intro x y z
    rw [test_assoc]
    have hl := test_map (B := S ⊗[K] S) (C := S) h.delta (AlgHom.id K S)
      (productMap (eval S x) (eval S y)) (eval S z) (h.delta a)
    have hr := test_map (B := S) (C := S ⊗[K] S) (AlgHom.id K S) h.delta
      (eval S x) (productMap (eval S y) (eval S z)) (h.delta a)
    refine hl.trans (Eq.trans ?_ hr.symm)
    rw [h.eval_delta,h.eval_delta,AlgHom.comp_id,AlgHom.comp_id,
      h.product_delta,h.product_delta,mul_assoc]
  counit_left a := by
    refine eval_ext ?_
    intro x
    rw [test_product,eval_constant,AlgHom.comp_id,h.product_delta,one_mul]
  counit_right a := by
    refine eval_ext ?_
    intro x
    rw [test_product,eval_constant,AlgHom.comp_id,h.product_delta,mul_one]
  antipode a := by
    refine eval_ext ?_
    intro x
    rw [test_product,h.eval_antipode,AlgHom.comp_id,h.product_delta,inv_mul_cancel,
      AlgHom.commutes,Algebra.algebraMap_self_apply]

def point (h : Hopf S) : X →* h.group.Point K where
  toFun x := ⟨eval S x⟩
  map_one' := Point.ext (AlgHom.ext fun _ => rfl)
  map_mul' x y := Point.ext (AlgHom.ext fun a => (h.product_delta x y a).symm)

theorem separating (h : Hopf S) : h.group.separating :=
  fun _ _ he => eval_ext fun x => he (h.point x)

end Hopf
end
end PhaseTwo.DerivedCover

