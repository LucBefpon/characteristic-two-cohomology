import PhaseTwo.ManuscriptSpringerDominance

/-!
# The polynomial parametrization of the Borel orbit
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open MvPolynomial

/-- Parametrize the conjugates of a given upper unipotent by the Borel.
A common multiple of the fundamental coweights gives independent powers
on the simple coordinates. -/
structure Parameters (c : Cells p G ι) (x : G.Point K) (σ : Type) where
  change : ι → MvPolynomial σ K
  exponent : ℕ
  positive : 0 < exponent
  simple : ∀ i ∈ c.simple, ∃ (a : K) (j : σ), change i = MvPolynomial.C a * X j ^ exponent
  onto : ∀ b ∈ c.borel, ∃ t : σ → K,
    b*x*b⁻¹ = atPoint c.u (fun i => MvPolynomial.aeval t (change i))
  orbit : ∀ t : σ → K, (∀ i ∈ c.simple, MvPolynomial.aeval t (change i) ≠ 0) →
    ∃ g : G.Point K, atPoint c.u (fun i => MvPolynomial.aeval t (change i)) = g*x*g⁻¹

namespace Parameters
variable {c : Cells p G ι} {x : G.Point K} (d : Parameters c x σ)

def substitution : MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial (ι ⊕ σ) K :=
  MvPolynomial.aeval (Sum.elim (X ∘ Sum.inl) (MvPolynomial.rename Sum.inr ∘ d.change))

def coordinates (t : ι ⊕ σ → K) : ι ⊕ ι → K :=
  Sum.elim (t ∘ Sum.inl) (fun i => MvPolynomial.aeval (t ∘ Sum.inr) (d.change i))

theorem evaluation (t : ι ⊕ σ → K) :
    (MvPolynomial.aeval t).comp d.substitution = MvPolynomial.aeval (d.coordinates t) := by
  have he : (MvPolynomial.aeval (R := K) t).comp (MvPolynomial.rename Sum.inr) =
      MvPolynomial.aeval (t ∘ Sum.inr) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  apply MvPolynomial.algHom_ext
  rintro (i|i)
  · simp [substitution,coordinates]
  rw [substitution,AlgHom.comp_apply,aeval_X,aeval_X]
  exact DFunLike.congr_fun he (d.change i)

theorem pullback (t : ι ⊕ σ → K) (a : A) :
    MvPolynomial.aeval t (d.substitution ((product c.l c.u).eval a)) =
      (atPoint (product c.l c.u) (d.coordinates t)).eval a := by
  rw [patch_eval,←d.evaluation]
  rfl

theorem covers {g : G.Point K} {s : ι → K} {b : G.Point K}
    (hb : b ∈ c.borel) (hg : g = atPoint c.l s * b) :
    ∃ t : ι ⊕ σ → K, g*x*g⁻¹ = atPoint (product c.l c.u) (d.coordinates t) := by
  obtain ⟨t,ht⟩ := d.onto b hb
  refine ⟨Sum.elim s t,?_⟩
  rw [at_product,hg,show d.coordinates (Sum.elim s t) ∘ Sum.inl = s from rfl,
    show d.coordinates (Sum.elim s t) ∘ Sum.inr =
      (fun i => MvPolynomial.aeval t (d.change i)) from rfl,←ht]
  simp only [mul_inv_rev,mul_assoc]

theorem image (t : ι ⊕ σ → K) (ht : ∀ i ∈ c.simple, d.coordinates t (.inr i) ≠ 0) :
    ∃ g : G.Point K, atPoint (product c.l c.u) (d.coordinates t) = g*x*g⁻¹ := by
  obtain ⟨b,hb⟩ := d.orbit (t ∘ Sum.inr) ht
  refine ⟨atPoint c.l (t ∘ Sum.inl) * b,?_⟩
  rw [at_product,show d.coordinates t ∘ Sum.inr =
      (fun i => MvPolynomial.aeval (t ∘ Sum.inr) (d.change i)) from rfl,hb,
    show d.coordinates t ∘ Sum.inl = t ∘ Sum.inl from rfl]
  simp only [mul_inv_rev,mul_assoc]

end Parameters

end
end PhaseTwo.ManuscriptSpringer
