import EveCartierQuotient
import PhaseTwo.RepHighest
import PhaseTwo.RepBruhat

/-!
# Extremal coefficient of a quadratic root string

The two polynomial charts of the rank-one orbit meet at reciprocal
parameters. Their constant terms identify the quadratic coefficient
with the reflected vector.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 170000

variable {K A : Type} [Field K] [Infinite K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem reciprocal_zero {P Q : K[X]} (h : ∀ z : Kˣ, P.eval (z : K) = Q.eval (↑(z⁻¹) : K)) :
    P.eval 0 = Q.eval 0 := by
  have eq {p q : K[X]} (e : ∀ z : Kˣ, p.eval (z : K) = q.eval (↑(z⁻¹) : K)) :
      p.eval 0 = p.eval 1 := by
    by_cases hp : p = 0
    · rw [hp,eval_zero,eval_zero]
    have hd := poly_reciprocal_degree (q := q) (m := 0) hp (fun z => by
      rw [zpow_zero,Units.val_one,one_mul,e])
    have ev (t : K) : p.eval t = p.coeff 0 := by
      rw [eval_eq_sum_range' (show p.natDegree < 1 by omega),Finset.sum_range_one,pow_zero,mul_one]
    rw [ev,ev]
  rw [eq h,eq (p := Q) (q := P) (fun z => by rw [h,inv_inv])]
  simpa only [inv_one,Units.val_one] using h 1

variable [CharP K 2]

omit [Infinite K] in
theorem parameter_inv {α : F.P} (r : F.Parameter α) (t : K) : (r.u t)⁻¹ = r.u t :=
  inv_eq_of_mul_eq_one_right (by rw [← r.add,CharTwo.add_self_eq_zero,r.zero])

theorem root_coefficient {α : F.P} (r : d.Root α) (hα : α ∈ d.roots)
    (hm : Lattice.pair d.rootSum (d.coroot α) = 2)
    {x y : A} (hx : x ∈ d.weights.eig G.regularL (-d.rootSum))
    (he : ∀ t : K, G.regularL (r.plus.u t) x = x + t^2 • y) :
    G.regularL r.n y = x ∧ G.regularL r.n x = y := by
  have hs (z : Kˣ) :
      G.regularL (r.minus.u (↑(z⁻¹) : K)) x =
      (z : K)^2 • G.regularL (r.plus.u (z : K)) (G.regularL r.n x) +
        G.regularL (r.plus.u (z : K)) (G.regularL r.n y) := by
    have hv : (z : K) * (↑(z⁻¹) : K) = 1 := z.val_inv
    have ht : G.regularL (r.plus.u (z : K) * r.minus.u (↑(z⁻¹) : K)) x =
        (z : K)^2 • G.regularL r.n x + G.regularL r.n y := by
      rw [r.gauss_shift hα,map_mul,mul_apply_eq_comp,cocharacter_eig d hx,neg_pair,hm,zpow_neg,
        inv_zpow,inv_inv,zpow_ofNat,Units.val_pow_eq_pow_val,map_smul,map_mul,mul_apply_eq_comp,
        he,map_add,map_smul,smul_add,smul_smul,← mul_pow,hv,one_pow,one_smul]
    have h := congrArg (G.regularL (r.plus.u (z : K))⁻¹) ht
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_left,parameter_inv,map_add,map_smul] at h
    exact h
  have hn : G.regularL r.n y = x := by
    by_contra h
    obtain ⟨e,he'⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr h)
    obtain ⟨b,hb⟩ := regular_coefficients G e x
    obtain ⟨c,hc⟩ := regular_coefficients G e (G.regularL r.n x)
    obtain ⟨a,ha⟩ := regular_coefficients G e (G.regularL r.n y)
    obtain ⟨q,hq⟩ := r.minus.regular b
    obtain ⟨p,hp⟩ := r.plus.regular c
    obtain ⟨u,hu⟩ := r.plus.regular a
    have h₀ := reciprocal_zero (P := X^2*p + u) (Q := q) (fun z => by
      rw [eval_add,eval_mul,eval_pow,eval_X,hp,hc,hu,ha,hq,hb,hs,map_add,map_smul,smul_eq_mul])
    rw [eval_add,eval_mul,eval_pow,eval_X,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,
      hu,ha,hq,hb,r.plus.zero,r.minus.zero,map_one,one_apply_eq_self,one_apply_eq_self] at h₀
    exact he' (by rw [map_sub,h₀,sub_self])
  refine ⟨hn,?_⟩
  rw [← hn,← mul_apply_eq_comp,← map_mul,show r.n * r.n = 1 from (by nth_rw 1 [← r.inv]; exact inv_mul_cancel _),map_one,one_apply_eq_self]

#print axioms reciprocal_zero
#print axioms root_coefficient
end EveCartier
end
