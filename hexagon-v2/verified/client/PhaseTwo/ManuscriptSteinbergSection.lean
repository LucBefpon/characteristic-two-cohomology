import PhaseTwo.ManuscriptPicardJacobianFormula

/-! # A polynomial section gives a point of full rank on the character fibre -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

def Section (K : Type) [Field K] [Algebra K A] (χ : Fin r → A) : Prop :=
  ∃ s : A →ₐ[K] MvPolynomial (Fin r) K, ∀ i, s (χ i) = MvPolynomial.X i

open Polynomial

theorem point [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p] {χ : Fin r → A}
    (he : Ideal.span (Set.range χ) = traceIdeal G) (hs : Section K χ) :
    ∃ x : G.Point K, Power p x ∧ Depth.FullRank χ x.eval := by
  obtain ⟨s,hs⟩ := hs
  let x : G.Point K := ⟨(MvPolynomial.aeval (0 : Fin r → K)).comp s⟩
  refine ⟨x,(trace_equations p G).support x ?_,?_⟩
  · rw [← he]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change MvPolynomial.aeval (0 : Fin r → K) (s (χ i)) = (0:K)
    rw [hs,MvPolynomial.aeval_X]
    rfl
  intro c
  let g : MvPolynomial (Fin r) K →ₐ[K] K[X] :=
    MvPolynomial.aeval (fun i => C (c i) * X)
  have hg : (aeval (0:K)).comp g = MvPolynomial.aeval (0 : Fin r → K) := by
    ext i
    simp [g]
  let f := g.comp s
  have hf (a : A) : (f a).coeff 0 = x.eval a := by
    rw [coeff_zero_eq_eval_zero]
    exact DFunLike.congr_fun hg (s a)
  let v := (lcoeff K 1).comp f.toLinearMap
  have hv : v ∈ tangentSpace x.eval := by
    intro a b
    change (f (a*b)).coeff 1 = x.eval a * (f b).coeff 1 + x.eval b * (f a).coeff 1
    rw [map_mul,mul_coeff_one,hf,hf,mul_comm _ (x.eval b)]
  refine ⟨⟨v,hv⟩,?_⟩
  intro i
  change (g (s (χ i))).coeff 1 = c i
  simp [hs,g]

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
