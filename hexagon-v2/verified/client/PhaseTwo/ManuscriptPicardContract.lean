import PhaseTwo.ManuscriptPicardFactor
import PhaseTwo.ManuscriptPicardPair

/-!
# Picard triviality for a contractible normal affine variety

Here `ClassGroup` is the group of invertible fractional ideals modulo
principal fractional ideals, i.e. the affine Picard group of a domain.
There is no assumption of local factoriality or smoothness.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

variable [IsDomain R] [IsIntegrallyClosed R]

theorem trivialize (f : R →ₐ[K] R[X]) (h₁ : ∀ z, (f z).eval 1 = z)
    (h₀ : ∀ z, ∃ c : K, (f z).eval 0 = algebraMap K R c)
    {I J : Submodule R L} (h : I*J = 1) : I.IsPrincipal := by
  obtain ⟨x,y,he⟩ := pair_nonzero h ((evalRingHom 0).comp f.toRingHom)
  change (f (pair h x y)).eval 0 ≠ 0 at he
  obtain ⟨c,hc⟩ := h₀ (pair h x y)
  have hn : c ≠ 0 := fun h => he (by rw [hc,h,map_zero])
  let x' : I := algebraMap K R c⁻¹ • x
  let B (i : I) (j : J) := f (pair h i j)
  have hp : (B x' y).eval 0 = 1 := by
    dsimp only [B,x']
    rw [pair_smul,map_mul,f.commutes,eval_mul,Polynomial.algebraMap_apply,eval_C,hc,
      ← map_mul,inv_mul_cancel₀ hn,map_one]
  have hr (i : I) (j : J) : B i y * B x' j = B x' y * B i j := by
    dsimp only [B]
    rw [← map_mul,← map_mul,pair_rank]
  obtain ⟨u,v,hv⟩ := factor B hp hr
  apply principal h (u := fun i => (u i).eval 1) (v := fun j => (v j).eval 1)
  intro i j
  rw [← eval_mul,← hv]
  exact (h₁ _).symm

omit [IsIntegrallyClosed R] [IsFractionRing R L] [IsDomain R] in
theorem inverse (I : (FractionalIdeal R⁰ L)ˣ) :
    (I : Submodule R L) * ((I⁻¹ : (FractionalIdeal R⁰ L)ˣ) : Submodule R L) = 1 := by
  rw [← FractionalIdeal.coeToSubmodule_mul,Units.mul_inv,FractionalIdeal.coeToSubmodule_one]

theorem contract (f : R →ₐ[K] R[X]) (h₁ : ∀ z, (f z).eval 1 = z)
    (h₀ : ∀ z, ∃ c : K, (f z).eval 0 = algebraMap K R c) :
    Subsingleton (ClassGroup R) := by
  have he (x : ClassGroup R) : x = 1 := by
    refine ClassGroup.induction (FractionRing R) ?_ x
    intro I
    exact ClassGroup.mk_eq_one_iff.mpr (trivialize f h₁ h₀ (inverse I))
  exact ⟨fun x y => (he x).trans (he y).symm⟩

end PhaseTwo.ManuscriptPicard
