import PhaseTwo.RepLieData

/-!
# Comparing the square of a quadratic adjoint path
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}

open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {y : G.lie} {hy : G.rsq y = 0}

open Polynomial

omit [CharP K 2] in
theorem quartic_components [Infinite K] (a b c d e f g : K)
    (h : ∀ t : K, a + t*b + t^2*c + t^3*d + t^4*e = a + t*f + t^2*g) : c = g ∧ e = 0 := by
  have he : (C a + C b * X + C c * X^2 + C d * X^3 + C e * X^4 : K[X]) =
      C a + C f * X + C g * X^2 := by
    apply Polynomial.funext
    intro t
    simpa only [eval_add,eval_mul,eval_C,eval_X,eval_pow,mul_comm] using h t
  constructor
  · have h₂ := congrArg (fun p : K[X] => p.coeff 2) he
    simpa [coeff_add,coeff_C_mul,coeff_X_pow] using h₂
  have h₄ := congrArg (fun p : K[X] => p.coeff 4) he
  simpa [coeff_add,coeff_C_mul,coeff_X_pow] using h₄

theorem quadratic_square (u v w : G.lie) (t : K) :
    G.rsq (u + t • v + t^2 • w) = G.rsq u + t • G.model.ad u v +
      t^2 • (G.rsq v + G.model.ad u w) + t^3 • G.model.ad v w + t^4 • G.rsq w := by
  rw [lie_square_sum,lie_square_sum,lie_square_smul,lie_square_smul,
    G.model.ad_symm (u + t • v),map_add,map_smul,map_smul,G.model.ad_symm (t^2 • w) u,
    G.model.ad_symm (t^2 • w) v,map_smul,map_smul,smul_smul,← pow_mul,
    show (2:ℕ)*2 = 4 by decide,show t * t^2 = t^3 by ring,smul_add]
  abel

theorem quadratic_compare [Infinite K] (u v w f g : G.lie)
    (h : ∀ t : K, G.rsq (u + t • v + t^2 • w) = G.rsq u + t • f + t^2 • g) :
    G.rsq v + G.model.ad u w = g ∧ G.rsq w = 0 := by
  have he (l : G.lie →ₗ[K] K) :
      l (G.rsq v + G.model.ad u w) = l g ∧ l (G.rsq w) = 0 := by
    apply quartic_components (l (G.rsq u)) (l (G.model.ad u v)) _ (l (G.model.ad v w)) _ (l f)
    intro t
    have hc := congrArg l (h t)
    rw [quadratic_square] at hc
    simpa only [map_add,map_smul,smul_eq_mul] using hc
  exact ⟨Representation.dual_ext (K := K) fun l => (he l).1,
    Representation.dual_ext (K := K) fun l => (he l).2.trans (map_zero l).symm⟩


end PhaseTwo.Rep
