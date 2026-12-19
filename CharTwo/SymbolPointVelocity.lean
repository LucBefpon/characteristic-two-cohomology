import CharTwo.SymbolRationalPath

/-!
# Velocities of pointwise products and symbols of rational curves

Any function of order at least n has a polynomial giving its leading
coefficient on every rational curve with a given velocity. This uses
the surjective presentation of the associated graded by linear symbols
and does not require a smoothness assumption.
-/
namespace CharTwo.AffineGroup
open Symbol Symbol.RationalPath Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {f g : K → G.Point K} {v w : G.lie}

/-- Regularity at zero with the specified first derivative. -/
def HasVelocity (f : K → G.Point K) (v : G.lie) : Prop :=
  ∀ x : A, RationalPath.First (fun t => (f t).eval x) (G.ε x) (v.val.lin x)

namespace HasVelocity

theorem one (G : AffineGroup K A) : HasVelocity (fun _ => (1 : G.Point K)) 0 := by
  intro x
  simp only [Point.one_eval,Algebra.algebraMap_self_apply]
  exact First.constant _

theorem mul (h : HasVelocity f v) (k : HasVelocity g w) :
    HasVelocity (fun t => f t * g t) (v+w) := by
  intro z
  have ht : RationalPath.First (fun t => productMap (f t).eval (g t).eval (G.Δ z))
      (pair (1 : G.Dual).lin (1 : G.Dual).lin (G.Δ z))
      (pair (1 : G.Dual).lin w.val.lin (G.Δ z) + pair v.val.lin (1 : G.Dual).lin (G.Δ z)) := by
    generalize G.Δ z = u
    induction u using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add]
      rw [add_add_add_comm]
      exact hx.add hy
    | tmul x y =>
      rw [pair_tmul,pair_tmul,pair_tmul,mul_comm (v.val.lin x)]
      exact (h x).mul (k y)
  rw [← Dual.mul_apply,← Dual.mul_apply,← Dual.mul_apply,one_mul,one_mul,mul_one,add_comm] at ht
  simp only [Point.mul_eval]
  exact ht

theorem parameter [Infinite K] [CharP K 2] {F : G.Flag} {a : F.P}
    (q : F.Parameter a) (c : K) : HasVelocity (fun t => q.u (c*t)) (c • q.vector) := by
  intro z
  have he : (fun t => (q.u (c*t)).eval z) =
      (fun t => ((q.path.eval z).comp (Polynomial.C c * Polynomial.X)).eval t) := by
    funext t
    rw [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      ← Point.specializeAt_eval,q.path_at]
  rw [he]
  have h := First.polynomial ((q.path.eval z).comp (Polynomial.C c * Polynomial.X))
  rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_X,mul_zero,← Point.specializeAt_eval,q.path_at,q.zero,Point.one_eval,
    Algebra.algebraMap_self_apply,Polynomial.comp_C_mul_X_coeff,pow_one,← q.vector_apply,mul_comm _ c] at h
  exact h

variable [CharP K 2] [Algebra.FiniteType K A]
open MvPolynomial

theorem symbol {n : ℕ} {z : A} (hz : z ∈ G.m ^ n) :
    ∃ p : G.Q, G.fromPolynomial p = term (adic G.m) n z hz ∧
      ∀ (f : K → G.Point K) (v : G.lie), HasVelocity f v →
        Leading n (fun t => (f t).eval z) (G.model.atVector v p) := by
  induction n generalizing z with
  | zero =>
    refine ⟨C (G.ε z),?_,fun f v h => ?_⟩
    · rw [C_eq_algebraMap,AlgHom.commutes]
      exact (G.residue_term z).symm
    · rw [Restricted.atVector_C]
      exact (h z).leading
  | succ n ih =>
    have hm : z ∈ G.m ^ n * G.m := by rw [← pow_succ]; exact hz
    suffices ∀ (u : A) (hu : u ∈ G.m ^ n * G.m),
        ∃ p : G.Q, G.fromPolynomial p =
          term (adic G.m) (n+1) u (by rw [adic,pow_succ]; exact hu) ∧
          ∀ (f : K → G.Point K) (v : G.lie), HasVelocity f v →
            Leading (n+1) (fun t => (f t).eval u) (G.model.atVector v p) by exact this z hm
    intro u hu
    induction hu using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      obtain ⟨p,hp,h⟩ := ih hx
      have hy' : y ∈ G.m ^ 1 := by simpa only [pow_one]
      refine ⟨p * G.linearJet y,?_,fun f v hf => ?_⟩
      · rw [map_mul,hp,G.fromPolynomial_linear,G.linearSymbol_mem hy',term_mul]
      · simp only [map_mul,G.linearJet_apply,Restricted.atVector_linear,G.jetCovector_apply]
        have hk := hf y
        simp only [RationalPath.First,(G.mem_m _).mp hy,sub_zero] at hk
        exact (h f v hf).mul hk
    | add x hx y hy ix iy =>
      obtain ⟨p,hp,h⟩ := ix
      obtain ⟨q,hq,k⟩ := iy
      refine ⟨p+q,by rw [map_add,hp,hq,term_add],fun f v hf => ?_⟩
      simp only [map_add]
      exact (h f v hf).add (k f v hf)

end HasVelocity
end
end CharTwo.AffineGroup
