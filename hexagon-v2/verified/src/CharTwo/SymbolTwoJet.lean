import CharTwo.CascadePath

/-!
# Two-parameter jets

Mixed coefficients are obtained from an iterated polynomial ring.
The first nonconstant bidegree has a primitive product rule. This
allows detection of a commutator without using any Chevalley
commutator constants.
-/
namespace CharTwo.AffineGroup.TwoJet
open Polynomial
noncomputable section
set_option autoImplicit false

variable {K : Type} [Field K]

abbrev Ring (K : Type) [Field K] := K[X][X]

def test (x y : K) : Ring K →ₐ[K] K :=
  (Arc.atScalar K y).comp (Arc.atScalar K[X] x)

def first (K : Type) [Field K] : K[X] →ₐ[K] Ring K := mapAlgHom (Algebra.ofId K K[X])
def second (K : Type) [Field K] : K[X] →ₐ[K] Ring K := CAlgHom

theorem first_eval (x y : K) (p : K[X]) : test x y (first K p) = p.eval x := by
  rw [test,first,AlgHom.comp_apply,Arc.atScalar_map,AlgHom.commutes,Algebra.algebraMap_self_apply]

theorem second_eval (x y : K) (p : K[X]) : test x y (second K p) = p.eval y := by
  rw [test,second,AlgHom.comp_apply]
  change Arc.atScalar K y (Arc.atScalar K[X] x (C p)) = _
  rw [Arc.atScalar_C,Arc.atScalar_eval,Algebra.algebraMap_self_apply]

theorem test_map (x y : K) (p : Ring K) :
    test x y p = (p.map (evalRingHom y)).eval x := by
  have he : evalRingHom y (C x) = x := eval_C
  rw [eval_map,← he,eval₂_at_apply]
  rw [test,AlgHom.comp_apply,Arc.atScalar_eval,Arc.atScalar_eval,
    Algebra.algebraMap_self_apply,Polynomial.algebraMap_eq]
  rw [he]
  rfl

theorem test_zero (p : Ring K) : test 0 0 p = (p.coeff 0).coeff 0 := by
  rw [test,AlgHom.comp_apply,Arc.atScalar_zero,Arc.atScalar_zero]

theorem test_scaling [Infinite K] {p q : Ring K} {a b : K}
    (h : ∀ x y, test x y p = test (a*x) (b*y) q) (i j : ℕ) :
    (p.coeff i).coeff j = (a^i * b^j) * (q.coeff i).coeff j := by
  have hh (y : K) : p.map (evalRingHom y) =
      (q.map (evalRingHom (b*y))).comp (C a * X) := by
    apply Polynomial.funext
    intro x
    rw [eval_comp,eval_mul,eval_C,eval_X,← test_map,← test_map,h]
  have he : p.coeff i = C (a^i) * (q.coeff i).comp (C b * X) := by
    apply Polynomial.funext
    intro y
    have hc := congrArg (fun z : K[X] => z.coeff i) (hh y)
    rw [comp_C_mul_X_coeff,coeff_map,coeff_map] at hc
    rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,mul_comm]
    exact hc
  rw [he,coeff_C_mul,comp_C_mul_X_coeff,mul_assoc,mul_comm _ (b^j)]

theorem vanish_axis [Infinite K] {p : Ring K} {c : K}
    (h : ∀ x, test x 0 p = c) {i : ℕ} (hi : 0 < i) : (p.coeff i).coeff 0 = 0 := by
  have he : p.map (evalRingHom (0 : K)) = C c := by
    apply Polynomial.funext
    intro x
    rw [← test_map,h,eval_C]
  have hc := congrArg (fun z : K[X] => z.coeff i) he
  rw [coeff_map,coeff_C,ite_eq_right hi.ne'] at hc
  rw [coeff_zero_eq_eval_zero]
  exact hc

theorem vanish_axis' [Infinite K] {p : Ring K} {c : K}
    (h : ∀ y, test 0 y p = c) {j : ℕ} (hj : 0 < j) : (p.coeff 0).coeff j = 0 := by
  have he : p.coeff 0 = C c := by
    apply Polynomial.funext
    intro y
    have hc := h y
    rw [test,AlgHom.comp_apply,Arc.atScalar_zero,Arc.atScalar_eval,Algebra.algebraMap_self_apply] at hc
    rw [hc,eval_C]
  rw [he,coeff_C,ite_eq_right hj.ne']

theorem coeff_product {p q : Ring K} {i j : ℕ} (hn : 0 < i+j)
    (hp : ∀ u v, 0 < u+v → u+v < i+j → (p.coeff u).coeff v = 0) :
    ((p*q).coeff i).coeff j =
      (p.coeff 0).coeff 0 * (q.coeff i).coeff j +
      (q.coeff 0).coeff 0 * (p.coeff i).coeff j := by
  rw [coeff_mul,finsetSum_coeff]
  simp only [coeff_mul]
  rw [← Finset.sum_product']
  let S := Finset.antidiagonal i ×ˢ Finset.antidiagonal j
  let a := ((0,i),(0,j))
  let b := ((i,0),(j,0))
  have ha : a ∈ S := by simp [a,S]
  have hb : b ∈ S := by simp [b,S]
  have hne : b ≠ a := by simp only [a,b,ne_eq,Prod.mk.injEq]; omega
  rw [← Finset.add_sum_erase _ _ ha,Finset.sum_eq_single b]
  · exact congrArg (_ + ·) (mul_comm _ _)
  · rintro ⟨⟨u,r⟩,v,s⟩ hx h
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hx
    obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp h₂
    simp only [Finset.mem_antidiagonal] at h₃ h₄
    simp only [a,b,ne_eq,Prod.mk.injEq] at h₁ h
    rw [hp u v (by omega) (by omega),zero_mul]
  · exact fun h => (h (Finset.mem_erase.mpr ⟨hne,hb⟩)).elim

end
end CharTwo.AffineGroup.TwoJet
