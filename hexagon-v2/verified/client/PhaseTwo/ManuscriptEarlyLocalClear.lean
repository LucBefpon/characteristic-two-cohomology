import PhaseTwo.ManuscriptEarlyLocalMap
import PhaseTwo.ManuscriptEarlyLocalScaled
import CharTwo.VertexRadical
import CharTwo.LocalLaw

/-! # Clearing the germ denominator without changing its first jet -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Germ
open MvPolynomial CharTwo.AffineGroup.OrbitRank
variable {ι : Type}

theorem hom_scale {a : Q ι K} (ha : a.IsHomogeneous 2)
    (x y : Q ι K →ₐ[K] A) (c : A) (h : ∀ i, x (X i) = c * y (X i)) :
    x a = c ^ 2 * y a := by
  have hx : x = aeval (fun i => c * y (X i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X,h]
  have hy : y = aeval (fun i => y (X i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
  rw [hx]
  conv => rhs; rw [hy]
  simp only [aeval_def,eval₂_eq,Finset.mul_sum,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [ha.degree_eq_sum_deg_support hd,mul_left_comm]

theorem chain_ext {D : Differential K (Q ι K)} {E : Differential K A}
    (f : Q ι K →ₐ[K] A) (u : A)
    (h : ∀ i, f (D.d (X i)) = u * E.d (f (X i))) (a : Q ι K) :
    f (D.d a) = u * E.d (f a) := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [C_eq_algebraMap,Derivation.map_algebraMap,map_zero,f.commutes,
      Derivation.map_algebraMap,mul_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,mul_add]
  | mul_X a i ha =>
    rw [D.product,map_add,map_mul,map_mul,ha,h,map_mul,E.product]
    ring

theorem tangent_poly_ext {p : Q ι K →ₐ[K] K} {v w : tangentSpace p}
    (h : ∀ i, v.val (X i) = w.val (X i)) : v = w := by
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  have h1 (u : tangentSpace p) : u.val 1 = 0 := by
    have he := u.property 1 1
    rw [one_mul,map_one p,one_mul] at he
    exact (add_left_cancel (show u.val 1 + u.val 1 = u.val 1 + 0 by rw [← he,add_zero]))
  induction a using MvPolynomial.induction_on with
  | C c => rw [C_eq_algebraMap,Algebra.algebraMap_eq_smul_one,map_smul,map_smul,h1,h1]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | mul_X a i ha => rw [v.property,w.property,h,ha]

variable [IsDomain A] [CharP K 2] (p : A →ₐ[K] K) {D : Differential K (Q ι K)}
  {E : Differential K A}

theorem clear_denominator [Finite ι] (hq : Vertex.Quadratic D)
    (f : Q ι K →ₐ[K] RingAt p)
    (hc : ∀ a, f (D.d a) = (differential p E).d (f a)) :
    ∃ s : Scaled D E, p s.u = 1 ∧ p.comp s.f = (eval p).comp f ∧
      ∀ (v : tangentSpace p) a, v.val (s.f a) = (tangent p v).val (f a) := by
  obtain ⟨d,a,hd,ha⟩ := common p (fun i => f (X i))
  let g : Q ι K →ₐ[K] A := aeval a
  have h (i : ι) : ((η p).comp g) (X i) = η p d ^ 2 * f (X i) := by
    rw [AlgHom.comp_apply,show g = _ from rfl,aeval_X]
    exact (ha i).symm
  have hchain : ∀ b, g (D.d b) = d ^ 2 * E.d (g b) := by
    refine chain_ext g _ ?_
    intro i
    apply η_injective p
    rw [map_mul,map_pow,← differential_base]
    change ((η p).comp g) (D.d (X i)) =
      η p d ^ 2 * (differential p E).d (((η p).comp g) (X i))
    rw [hom_scale (hq i) _ _ _ h,h,hc,Differential.sq_mul,pow_two (η p d ^ 2),mul_assoc]
  have hd' : p (d^2) = 1 := by rw [map_pow,hd,one_pow]
  have ne : d^2 ≠ 0 := by intro h0; rw [h0,map_zero] at hd'; exact zero_ne_one hd'
  have hp : p.comp g = (eval p).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,show g = _ from rfl,aeval_X]
    exact (eval_spec p hd (ha i)).symm
  let s : Scaled D E := ⟨g,d^2,fun _ h₀ => (mul_eq_zero.mp h₀).resolve_left ne,
    E.sq_cycle d,hchain⟩
  refine ⟨s,hd',hp,?_⟩
  intro v b
  have he := tangent_poly_ext (v := preTangent g (rfl : p.comp g = _) v)
    (w := preTangent f hp.symm (tangent p v)) (fun i => by
      change v.val (g (X i)) = (tangent p v).val (f (X i))
      rw [show g = _ from rfl,aeval_X]
      exact (slope_spec p v hd (ha i)).symm)
  exact DFunLike.congr_fun (congrArg Subtype.val he) b

end Germ

end
end PhaseTwo.Manuscript.Local
