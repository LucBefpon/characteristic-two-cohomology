import PhaseTwo.OrbitFieldGradedLocalSmoothOpen
import PhaseTwo.IntervalDimension
import CharTwo.BarJacobsonDual
import PhaseTwo.RepRegAffine
import PhaseTwo.RepJetInverse

/-! # Smooth points on affine varieties are regular -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


open CharTwo.AffineGroup.OrbitRank MvPolynomial Rep

def test (x : A →ₐ[K] K) (a : A) : Module.Dual K (tangentSpace x) where
  toFun v := v.val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (x : A →ₐ[K] K) [Module.Finite K (tangentSpace x)]

theorem span_test : Submodule.span K (Set.range (test x)) = ⊤ := by
  let : Module.Free K (tangentSpace x) := Module.Free.of_divisionRing K (tangentSpace x)
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  obtain ⟨v,rfl⟩ := (Module.evalEquiv K (tangentSpace x)).surjective f
  have h (a : A) : v.val a = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hf (test x a)
      (Submodule.subset_span (Set.mem_range_self a))
  have hv : v = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    exact h
  rw [hv,map_zero]

theorem dim_chart :
    ∃ n : ℕ, n = Module.finrank K (tangentSpace x) ∧
      ∃ f : MvPolynomial (Fin n) K →ₐ[K] A, Function.Bijective (differential f x) := by
  classical
  let : Module.Free K (tangentSpace x) := Module.Free.of_divisionRing K (tangentSpace x)
  let n := Module.finrank K (Module.Dual K (tangentSpace x))
  obtain ⟨v,b,hb⟩ := Jacobson.basis_of_span (test x) (span_test x) (n := n) rfl
  let e := Module.evalEquiv K (tangentSpace x)
  let f : MvPolynomial (Fin n) K →ₐ[K] A := aeval v
  have ht (y : tangentSpace x) (i : Fin n) : e y (b i) = (differential f x y).val (X i) := by
    rw [hb,differential_apply,show f (X i) = v i from aeval_X _ _]
    rfl
  refine ⟨n,@Subspace.dual_finrank_eq K (tangentSpace x) _ _ _,f,?_,?_⟩
  · intro y z he
    apply e.injective
    apply b.ext
    intro i
    rw [ht,ht,show differential f x y = differential f x z from he]
  intro w
  let l : Module.Dual K (Module.Dual K (tangentSpace x)) :=
    b.constr K (fun i => w.val (X i))
  let y := e.symm l
  have hv (i : Fin n) : (differential f x y).val (X i) = w.val (X i) := by
    rw [← ht,show e y = l from e.apply_symm_apply _,show l = _ from rfl,
      Module.Basis.constr_basis]
  refine ⟨y,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => rw [C_eq_algebraMap,tangent_scalar,tangent_scalar]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | mul_X p i hp => rw [(differential f x y).property,w.property,hp,hv]


theorem finite_tangent (q : A →ₐ[K] K) [Algebra.FiniteType K A] :
    Module.Finite K (tangentSpace q) := by
  let : Module.Finite K (Jets q 1) := (point_rational q).finite 2
  exact Module.Finite.of_surjective _ (linearTangent_bijective q).surjective

theorem regular_of_smooth [CharP K 2] [IsAlgClosed K] [IsDomain A] [Algebra.FiniteType K A]
    (q : A →ₐ[K] K) (hs : InfSmooth K A) : Regular q := by
  let := finite_tangent q
  obtain ⟨n,hn,f,hf⟩ := dim_chart q
  have hd := Interval.jet_dimension (jet_inverse hs hf)
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj q)
  unfold Regular
  rw [Local.closed_point_dim K,← hd,ABDimension.polynomial_dimension,Nat.card_fin,hn]

end
end PhaseTwo.OrbitFieldGradedLocal
