import PhaseTwo.CoverInterpolation

/-!
# Interpolation of lifts before testing étaleness

Finite presentation and rigidity over the base, rather than unique
infinitesimal lifting, suffice to fix a whole list of generators
simultaneously on an open subgroup of the Galois group.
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
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

open MvPolynomial
variable [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]

omit [IsScalarTower K L B] in
theorem fix_generators (hπ : SchemeCover π)
    (t : ∀ σ : L ≃ₐ[K] L, Lift π σ) {n : ℕ}
    [Algebra (L ⊗[K] A) B] (f : MvPolynomial (Fin n) (L ⊗[K] A) →ₐ[L ⊗[K] A] B)
    (hf : Function.Surjective f) (hg : (RingHom.ker f).FG)
    (hc : ∀ z, f (C z) = π.pull z) :
    Near fun σ => ∀ q, (t σ).auto (f q) = reevaluate σ f q := by
  have hx : Near fun σ : L ≃ₐ[K] L => ∀ i : Fin n, σ (Y.ε (f (X i))) = Y.ε (f (X i)) :=
    ⟨Set.range (fun i => Y.ε (f (X i))),Set.finite_range _,fun σ h i => h _ ⟨i,rfl⟩⟩
  apply ((near_relations f hg).both hx).mono
  rintro σ ⟨hs,hm⟩
  let u := RingHom.liftOfSurjective f.toRingHom hf ⟨reevaluate σ f,hs⟩
  have hu (q) : u (f q) = reevaluate σ f q :=
    RingHom.liftOfSurjective_comp_apply f.toRingHom hf ⟨reevaluate σ f,hs⟩ q
  have hb (z) : u (π.pull z) = π.pull (coefficients σ A z) := by
    rw [← hc z,hu,reevaluate_C]
    exact (f.commutes _).symm.trans (hc _)
  have hε := match_counit (t σ) u hb f.toRingHom hf hc (by
    intro i
    change Y.ε (u (f (X i))) = σ (Y.ε (f (X i)))
    rw [hu,reevaluate_X,hm])
  exact fun q => (rigid hπ (t σ) u hb hε (f q)).symm.trans (hu q)

variable [Normal K L] [Algebra.FiniteType K A]

theorem interpolate_cover (hπ : SchemeCover π)
    (t : ∀ σ : L ≃ₐ[K] L, Lift π σ) (b : B) :
    ∃ z : L ⊗[K] B, ∀ σ, specialize σ B z = (t σ).auto b := by
  let := π.pull.toRingHom.toAlgebra
  let := Algebra.FiniteType.isNoetherianRing L (L ⊗[K] A)
  let : IsScalarTower L (L ⊗[K] A) B :=
    IsScalarTower.of_algebraMap_eq fun l => (π.pull.commutes l).symm
  let : Algebra.FinitePresentation (L ⊗[K] A) B := Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType L (L ⊗[K] A) B)
  obtain ⟨n,f,hf,hg⟩ := Algebra.FinitePresentation.out (R := L ⊗[K] A) (A := B)
  obtain ⟨q,rfl⟩ := hf b
  have hn := (fix_generators hπ t f hf hg (fun z => f.commutes z)).both (near_eval f q)
  obtain ⟨s,hs,h⟩ := hn
  apply interpolate (fun σ => (t σ).auto (f q)) s hs
  intro σ τ e
  let r := σ.trans τ.symm
  obtain ⟨h₁,h₂⟩ := h r fun c hc => (congrArg τ.symm (e c hc)).trans (τ.symm_apply_apply c)
  have hr : (t r).auto (f q) = f q := (h₁ q).trans h₂
  have he : r.trans τ = σ := AlgEquiv.ext fun c => τ.apply_symm_apply (σ c)
  have hm := action_mul hπ (t r) (t τ) (t (r.trans τ)) (f q)
  rw [hr,he] at hm
  exact hm.symm

end
end PhaseTwo.CoverField
