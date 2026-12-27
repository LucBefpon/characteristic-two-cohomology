import CharTwo.ArcResults
import CharTwo.CupComponents

/-!
# Scaling the tangent and reading the cohomological degree

Evaluation at the identity of a weight vector of weight i in the
untwisted degree q can be nonzero only if ⟨i,η⟩ = q. The proof uses
the integral cocharacter, not its differential in characteristic two.
-/
namespace CharTwo.AffineGroup.Arc
open CharTwo.Lattice MvPolynomial
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (c : G.Arc K) (d : F.Data)

/-- The cocharacter of the actual cascade scales the velocity by 2. -/
def Scales : Prop := ∀ z : Kˣ,
  (conjugate (F.T.τ (cocharacter d.η z))).tangent c.tangent = ((z : K)^2) • c.tangent

variable [IsAlgClosed K] [IsReduced A] (s : G.Smooth)

theorem pullCup_scale (sc : c.Scales d) {q : ℕ} {x : G.H} (hx : x ∈ G.Hq q) (z : Kˣ) :
    (F.T.τ (cocharacter d.η z))⁻¹.eval (c.pullCup s x) =
      ((z : K)^2)^q * G.ε (c.pullCup s x) := by
  obtain ⟨p,hp,he⟩ := G.evalH_graded hx
  have hm : c.pullCup s x = c.orbit.derivative p := by
    change (G.coneAction s).orbitAt c.coneVelocity (G.evalH x) = _
    rw [c.orbit_cone, ← he]
    exact c.orbit.coneVelocity_restrict p
  rw [hm,c.derivative_point,c.derivative_identity,sc z,c.derivative_atVector]
  change G.model.atVector _ p = _
  rw [Restricted.atVector, Restricted.atVector, map_smul]
  exact ((mem_homogeneousSubmodule _ _).mp hp).aeval_smul _ _

abbrev cupValue := G.ε.comp (c.cupRoot s)

theorem cupValue_scale (sc : c.Scales d) {q : ℕ} {x : Untwist K G.H}
    (hx : x ∈ Untwist.sub (G.Hq q)) (z : Kˣ) :
    c.cupValue s ((G.cupUntwist s).act (F.T.τ (cocharacter d.η z)) x) =
      (z : K)^q * c.cupValue s x := by
  let g := F.T.τ (cocharacter d.η z)
  have he : G.ε (G.regularL g (c.cupRoot s x)) = g⁻¹.eval (c.cupRoot s x) := by
    rw [← G.regular_one, G.regular_left, mul_one, G.regular_apply]
  apply frobenius_inj K 2
  change G.ε (c.cupRoot s ((G.cupUntwist s).act g x)) ^ 2 = ((z : K)^q * G.ε (c.cupRoot s x)) ^ 2
  rw [c.cupRoot_act,he,mul_pow,← map_pow g⁻¹.eval,← map_pow G.ε,c.cupRoot_eq,← pow_mul, Nat.mul_comm,pow_mul]
  exact c.pullCup_scale d s sc (x := Untwist.val x) hx z

theorem degree_test (sc : c.Scales d) {q : ℕ} {x : Untwist K G.H}
    (hx : x ∈ Untwist.sub (G.Hq q)) {i : F.P} (hi : x ∈ d.weight (G.cupUntwist s).rep i)
    (hn : c.cupValue s x ≠ 0) : d.degree i = q := by
  apply sub_eq_zero.mp
  apply powers_separate (K := K)
  intro z
  have he := c.cupValue_scale d s sc hx z
  rw [← AlgebraAction.act_rep,(d.eig_iff _).mp hi,character_pair,map_smul,smul_eq_mul] at he
  have he' : z^(d.degree i) = z^q :=
    Units.ext ((mul_right_cancel₀ hn he).trans (Units.val_pow_eq_pow_val _ _).symm)
  rw [zpow_sub, zpow_natCast, he', mul_inv_cancel]

theorem matrix_degree (sc : c.Scales d) {q : ℕ} {x : Untwist K G.H}
    (hx : x ∈ Untwist.sub (G.Hq q)) {i : F.P} (hi : d.degree i ≠ q) :
    d.matrix (G.cupUntwist s) (c.cupValue s) i x = 0 := by
  funext g
  rw [Flag.Data.matrix_apply]
  by_contra hn
  exact hi (c.degree_test d s sc (d.proj_cupDegree s (G.cupPart_stable s g⁻¹ hx) i)
    ((d.split _).weight_proj _ _) hn)

theorem matrix_component (sc : c.Scales d) (q : ℕ) (x : Untwist K G.H) {i : F.P}
    (hi : d.degree i = q) :
    d.matrix (G.cupUntwist s) (c.cupValue s) i (G.cupPart q x) =
      d.matrix (G.cupUntwist s) (c.cupValue s) i x := by
  obtain ⟨n,hn⟩ := G.sum_cupPart x
  rw [← hn,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : q = j
  · subst j
    rw [G.cupPart_same (G.cupPart_mem q x)]
  · rw [G.cupPart_other (G.cupPart_mem j x) hj,map_zero,
      c.matrix_degree d s sc (G.cupPart_mem j x) (by omega : d.degree i ≠ j)]

end
end CharTwo.AffineGroup.Arc
