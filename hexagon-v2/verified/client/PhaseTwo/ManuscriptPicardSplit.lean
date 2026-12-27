import PhaseTwo.ManuscriptPicardContract

/-!
# Trivialization after a map to a contractible normal domain

The input map is allowed to be semilinear. In the application a
Frobenius twist changes the scalar structure of the normalization.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

variable {S : Type} [CommRing S] [IsDomain S] [Algebra K S] [IsIntegrallyClosed S]
    {I J : Submodule R L}

omit [Algebra K R] in
theorem split (f : S →ₐ[K] S[X]) (h₁ : ∀ z, (f z).eval 1 = z)
    (h₀ : ∀ z, ∃ c : K, (f z).eval 0 = algebraMap K S c)
    (h : I*J = 1) (ι : R →+* S) :
    ∃ u : I → S, ∃ v : J → S, ∀ i j, ι (pair h i j) = u i * v j := by
  obtain ⟨x,y,he⟩ := pair_nonzero h (((evalRingHom 0).comp f.toRingHom).comp ι)
  change (f (ι (pair h x y))).eval 0 ≠ 0 at he
  obtain ⟨c,hc⟩ := h₀ (ι (pair h x y))
  have hn : c ≠ 0 := fun h => he (by rw [hc,h,map_zero])
  let b := algebraMap K S c⁻¹
  let B (i : I) (j : J) := f (b * ι (pair h i j))
  have hp : (B x y).eval 0 = 1 := by
    dsimp only [B,b]
    rw [map_mul,f.commutes,eval_mul,Polynomial.algebraMap_apply,eval_C,hc,← map_mul,inv_mul_cancel₀ hn,map_one]
  have hr (i : I) (j : J) : B i y * B x j = B x y * B i j := by
    dsimp only [B]
    rw [← map_mul,← map_mul,mul_mul_mul_comm b _ b,mul_mul_mul_comm b _ b,← map_mul ι,← map_mul ι,pair_rank]
  obtain ⟨u,v,hv⟩ := factor B hp hr
  refine ⟨fun i => algebraMap K S c * (u i).eval 1,fun j => (v j).eval 1,?_⟩
  intro i j
  rw [mul_assoc,← eval_mul,← hv]
  dsimp only [B,b]
  rw [h₁,← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]

theorem generate (h : I*J = 1) {D : Type} [CommRing D] (ι : R →+* D)
    (P : Ideal D) (hp : ∀ i j, ι (pair h i j) ∈ P) : (1 : D) ∈ P := by
  have he : ∀ z ∈ I*J, ∃ b, algebraMap R L b = z ∧ ι b ∈ P := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      exact ⟨_,pair_map h ⟨x,hx⟩ ⟨y,hy⟩,hp _ _⟩
    intro x y hx hy
    obtain ⟨b,rfl,hb⟩ := hx
    obtain ⟨c,rfl,hc⟩ := hy
    exact ⟨b+c,map_add _ _ _,by rw [map_add]; exact P.add_mem hb hc⟩
  obtain ⟨b,hb,hb'⟩ := he 1 (by rw [h]; exact Submodule.one_le.mp le_rfl)
  have e : b = 1 := IsFractionRing.injective R L (hb.trans (map_one _).symm)
  rwa [e,map_one] at hb'

end PhaseTwo.ManuscriptPicard
