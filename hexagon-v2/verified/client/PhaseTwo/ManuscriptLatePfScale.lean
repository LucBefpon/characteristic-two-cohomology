import PhaseTwo.ManuscriptLatePfFrameAction

/-! # Proposition 12.1, coefficient tests for infinitesimally fixed frame polynomials -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open MvPolynomial (X aeval)
variable [Algebra K R]

def rescale (K : Type) [Field K] [Algebra K R] (i : α) (u : R) :
    MvPolynomial α K →ₐ[K] MvPolynomial α R :=
  aeval fun j => MvPolynomial.C (if j = i then u else 1) * X j

theorem coeff_rescale (i : α) (u : R) (p : MvPolynomial α K) (s : α →₀ ℕ) :
    (rescale K i u p).coeff s = u ^ s i * algebraMap K R (p.coeff s) := by
  induction p using MvPolynomial.induction_on generalizing s with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes]
    change (MvPolynomial.C (algebraMap K R c)).coeff s = _ * algebraMap K R ((MvPolynomial.C c).coeff s)
    rw [MvPolynomial.coeff_C,MvPolynomial.coeff_C]
    by_cases he : s = 0
    · simp [he]
    simp [Ne.symm he]
  | add x y hx hy => rw [map_add,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy,map_add,mul_add]
  | mul_X x j hx =>
    have he : rescale K i u (X j) = MvPolynomial.C (if j = i then u else 1) * X j :=
      MvPolynomial.aeval_X _ _
    rw [map_mul,he,mul_left_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_mul_X',
      MvPolynomial.coeff_mul_X']
    by_cases hj : j ∈ s.support
    case neg => simp [hj]
    rw [ite_eq_left hj,ite_eq_left hj,hx,Finsupp.tsub_apply,Finsupp.single_apply]
    by_cases h : j = i
    · subst j
      have hi : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      rw [ite_eq_left rfl,ite_eq_left rfl,← mul_assoc,← pow_succ',Nat.sub_add_cancel hi]
    simp [h]

theorem rescale_square [CharP R 2] (i : α) (u : R) (hu : u^2 = 1)
    (p : MvPolynomial α K) :
    rescale K i u p ^ 2 = rescale K i (1:R) p ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes]
  | add x y hx hy =>
    rw [map_add,map_add,CharTwo.add_sq,CharTwo.add_sq,hx,hy]
  | mul_X x j hx =>
    rw [map_mul,map_mul,mul_pow,mul_pow,hx]
    simp only [rescale,MvPolynomial.aeval_X,mul_pow,← map_pow]
    split <;> simp [hu]

theorem map_square [CharP R 2] {x y : S →+* R}
    (hh : ∀ a, y a ^ 2 = x a ^ 2) (z : Polynomial S) :
    Polynomial.map y z ^ 2 = Polynomial.map x z ^ 2 := by
  induction z using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,Polynomial.map_add,CharTwo.add_sq,CharTwo.add_sq,hp,hq]
  | monomial j a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_X,mul_pow,mul_pow,← map_pow Polynomial.C,← map_pow Polynomial.C,hh]

theorem dual_ne (K : Type) [Field K] : epsilon K ≠ 0 := by
  intro h
  have hs := congrArg (slope K K) h
  change slope K K (cut K 2 Polynomial.X) = _ at hs
  rw [slope_cut,Polynomial.coeff_X_one,map_zero] at hs
  exact one_ne_zero hs

end
end PhaseTwo.ManuscriptLate.Pf
