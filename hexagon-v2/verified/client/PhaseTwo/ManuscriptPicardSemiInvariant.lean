import PhaseTwo.ManuscriptPicardOperator

/-!
# Determinant character of a stabilizer at the identity
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical
open Module CharTwo CharTwo.AffineGroup.OrbitRank
open _root_.PhaseTwo.ManuscriptVolume _root_.PhaseTwo.OrbitFieldGradedLocal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K R A ι : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {p : R →ₐ[K] K} {f : R →ₐ[K] A}

open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped Matrix
variable {Y : AffineGroup K A} [Fintype ι]
    {D : ι → R →ₗ[K] A} {J : (ι → R) → A}

theorem at_shift [Algebra.FiniteType K R] (hj : Frame f J) (hm : Moves Y f J)
    {s : ι → R} (hs : Y.ε (J s) = 1) (g h : Y.Point K)
    (he : h.eval.comp f = Y.ε.comp f) (x : ι → R) :
    (g*h).eval (J x) = g.eval (J x) * h.eval (J s) := by
  obtain ⟨t,_,ht⟩ := hm g⁻¹ x
  have h₀ : Y.ε (J t) = g.eval (J x) := by
    rw [ht,Y.regularL_apply,left_counit]
  have h₁ : h.eval (J t) = (g*h).eval (J x) := by
    rw [ht,← Y.regular_apply,Y.regular_left,inv_inv,Y.regular_apply]
  have hl := hj.point h.eval
  rw [he] at hl
  let := finite_tangent (Y.ε.comp f)
  have hp := (hj.point Y.ε).compare hl (hj.dimension Y.ε) s t
  rw [hs,one_mul,h₀,h₁,mul_comm] at hp
  exact hp

variable {H T : Subgroup (Y.Point K)}

theorem fixed_char [Algebra.FiniteType K R] (sep : Y.separating) (hj : Frame f J)
    (hm : Moves Y f J) (he : ∀ h ∈ H, h.eval.comp f = Y.ε.comp f)
    (hc : ∀ a : A, (∀ g ∈ H, ∀ h ∈ H, (g*h).eval a = g.eval a * h.eval a) →
      (∀ t ∈ T, t.eval a = 1) → ∀ h ∈ H, h.eval a = 1)
    {s : ι → R} (hs : Y.ε (J s) = 1) (ht : ∀ t ∈ T, t.eval (J s) = 1)
    (x : ι → R) (h : Y.Point K) (hh : h ∈ H) : Y.rightPull h (J x) = J x := by
  have hχ := hc (J s) (fun g _ k hk => at_shift hj hm hs g k (he k hk) s) ht h hh
  apply sep
  intro g
  change g.eval (Y.regularR h (J x)) = _
  rw [← Y.regular_apply,Y.regular_right,Y.regular_apply,at_shift hj hm hs g h (he h hh) x,
    hχ,mul_one]

end PhaseTwo.ManuscriptPicard
