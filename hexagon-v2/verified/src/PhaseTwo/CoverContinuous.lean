import PhaseTwo.CoverNear

/-!
# Continuity of the lifted field action

Use a finite presentation over the target, fixing the coefficients of
the defining equations and the marked point. Rigidity then identifies
the resulting ring map with the lift of the scalar automorphism.
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

open MvPolynomial

theorem match_counit (t : Lift π σ) (u : B →+* B)
    (hb : ∀ z, u (π.pull z) = π.pull (coefficients σ A z))
    {n : ℕ} (f : MvPolynomial (Fin n) (L ⊗[K] A) →+* B) (hf : Function.Surjective f)
    (hc : ∀ z, f (C z) = π.pull z)
    (hx : ∀ i, Y.ε (u (f (X i))) = σ (Y.ε (f (X i)))) (b : B) :
    Y.ε (u b) = σ (Y.ε b) := by
  have h : (Y.ε.toRingHom.comp u).comp f =
      (σ.toAlgHom.toRingHom.comp Y.ε.toRingHom).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change Y.ε (u (f (C z))) = σ (Y.ε (f (C z)))
      rw [hc,hb,← transform t,t.counit]
    exact hx
  obtain ⟨p,rfl⟩ := hf b
  exact DFunLike.congr_fun h p

variable [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]

theorem near_fixed (hπ : SchemeCover π) (hp : Etale.Certificate π.pull)
    (t : ∀ σ : L ≃ₐ[K] L, Lift π σ) (b : B) :
    Near fun σ => (t σ).auto b = b := by
  let := π.pull.toRingHom.toAlgebra
  let : Algebra.FinitePresentation (L ⊗[K] A) B := hp.presentation
  obtain ⟨n,f,hf,hg⟩ := Algebra.FinitePresentation.out (R := L ⊗[K] A) (A := B)
  obtain ⟨p,rfl⟩ := hf b
  have hx : Near fun σ : L ≃ₐ[K] L => ∀ i : Fin n, σ (Y.ε (f (X i))) = Y.ε (f (X i)) :=
    ⟨Set.range (fun i => Y.ε (f (X i))),Set.finite_range _,fun σ h i => h _ ⟨i,rfl⟩⟩
  apply (((near_relations f hg).both (near_eval f p)).both hx).mono
  rintro σ ⟨⟨hs,he⟩,hm⟩
  let u := RingHom.liftOfSurjective f.toRingHom hf ⟨reevaluate σ f,hs⟩
  have hu (q) : u (f q) = reevaluate σ f q :=
    RingHom.liftOfSurjective_comp_apply f.toRingHom hf ⟨reevaluate σ f,hs⟩ q
  have hc (z) : f (C z) = π.pull z := f.commutes z
  have hb (z) : u (π.pull z) = π.pull (coefficients σ A z) := by
    rw [← hc z,hu,reevaluate_C]
    rfl
  have hε := match_counit (t σ) u hb f.toRingHom hf hc (by
    intro i
    change Y.ε (u (f (X i))) = σ (Y.ε (f (X i)))
    rw [hu,reevaluate_X,hm])
  exact (rigid hπ (t σ) u hb hε (f p)).symm.trans ((hu p).trans he)

theorem continuous (hπ : SchemeCover π) (hp : Etale.Certificate π.pull)
    (t : ∀ σ : L ≃ₐ[K] L, Lift π σ) (b : B) :
    ∃ s : Set L, s.Finite ∧ ∀ σ τ : L ≃ₐ[K] L, (∀ c ∈ s, σ c = τ c) →
      (t σ).auto b = (t τ).auto b := by
  obtain ⟨s,hs,h⟩ := near_fixed hπ hp t b
  refine ⟨s,hs,fun σ τ e => ?_⟩
  let r := σ.trans τ.symm
  have hr : (t r).auto b = b :=
    h r fun c hc => (congrArg τ.symm (e c hc)).trans (τ.symm_apply_apply c)
  have he : r.trans τ = σ := AlgEquiv.ext fun c => τ.apply_symm_apply (σ c)
  have hm := action_mul hπ (t r) (t τ) (t (r.trans τ)) b
  rw [hr,he] at hm
  exact hm.symm

end
end PhaseTwo.CoverField
