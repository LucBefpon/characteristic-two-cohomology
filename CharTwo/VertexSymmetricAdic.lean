import CharTwo.VertexSymmetricCone

/-!
# The symmetric algebra of cotangent vectors at a smooth identity

The filtered ring of regular functions supplies its own realization of
the universal property. Its generator is uniquely determined by the
identity-ideal class of each centered regular function.
-/

namespace CharTwo
noncomputable section
open Symbol MvPolynomial
set_option autoImplicit false

namespace SymmetricModel
variable {K M R S : Type} [CommRing K] [AddCommGroup M] [Module K M]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (U : SymmetricModel K M R) (e : R ≃ₐ[K] S)

def alongEquiv : SymmetricModel K M S where
  linear := e.toLinearMap.comp U.linear
  universal T _ _ u := by
    refine ⟨(U.lift u).comp e.symm.toAlgHom, ?_, ?_⟩
    · apply LinearMap.ext
      intro m
      change U.lift u (e.symm (e (U.linear m))) = _
      rw [AlgEquiv.symm_apply_apply, lift_linear]
    · intro f hf
      have h : f.comp e.toAlgHom = U.lift u := by
        apply U.hom_ext
        intro m
        rw [lift_linear]
        exact LinearMap.congr_fun hf m
      apply AlgHom.ext
      intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
      exact DFunLike.congr_fun h y

theorem alongEquiv_linear (m : M) : (U.alongEquiv e).linear m = e (U.linear m) := rfl

theorem alongEquiv_change : (U.change (U.alongEquiv e)).toAlgHom = e.toAlgHom :=
  (U.change_unique _ _ (fun _ => rfl)).symm

end SymmetricModel

namespace AffineGroup
variable {K A R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- The associated graded at the identity as a symmetric algebra. -/
def adicModel (s : G.Smooth) : G.Cochains G.Adic :=
  G.polynomialModel.alongEquiv (G.adicIso s).symm

theorem adicModel_linear (s : G.Smooth) (a : A) :
    (G.adicModel s).linear (G.jetCovector a) = G.linearSymbol a := by
  change (G.adicIso s).symm (G.linearJet a) = _
  rw [G.adicIso_symm, G.fromPolynomial_linear]

theorem adicModel_part (s : G.Smooth) (q : ℕ) :
    (G.adicModel s).part q = grade K (adic G.m) q := by
  have e := G.polynomialModel.alongEquiv_change (G.adicIso s).symm
  ext x
  obtain ⟨y,rfl⟩ := (G.adicIso s).symm.surjective x
  rw [← G.adicIso_graded s, AlgEquiv.apply_symm_apply]
  have he : G.polynomialModel.change (G.adicModel s) y = (G.adicIso s).symm y :=
    DFunLike.congr_fun e y
  rw [← he, SymmetricModel.change_mem, G.polynomial_part]

/-- Basis-free characterization of the graded ring at the identity. -/
theorem adic_universal (s : G.Smooth) (u : Module.Dual K G.lie →ₗ[K] S) :
    ∃! f : G.Adic →ₐ[K] S, ∀ a, f (G.linearSymbol a) = u (G.jetCovector a) := by
  refine ⟨(G.adicModel s).lift u, ?_, ?_⟩
  · intro a
    rw [← G.adicModel_linear s, SymmetricModel.lift_linear]
  · intro f hf
    apply (G.adicModel s).hom_ext
    intro ℓ
    obtain ⟨a,rfl⟩ := G.jetCovector_surjective ℓ
    rw [SymmetricModel.lift_linear, G.adicModel_linear, hf]

namespace Cochains
variable {G} (U : G.Cochains R) (V : G.Cochains S)

/-- The map sending a cotangent vector to its linear symbol is canonical,
even before the smoothness condition makes it bijective. -/
def toAdic : R →ₐ[K] G.Adic := G.fromPolynomial.comp U.toQ.toAlgHom

theorem toAdic_linear (a : A) : U.toAdic (U.linear (G.jetCovector a)) = G.linearSymbol a := by
  rw [toAdic, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toQ_linear, ← G.linearJet_apply,
    G.fromPolynomial_linear]

theorem toAdic_unique (f : R →ₐ[K] G.Adic)
    (h : ∀ a, f (U.linear (G.jetCovector a)) = G.linearSymbol a) : f = U.toAdic := by
  apply U.hom_ext
  intro ℓ
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective ℓ
  rw [h, toAdic_linear]

theorem toAdic_surjective : Function.Surjective U.toAdic :=
  G.fromPolynomial_surjective.comp U.toQ.surjective

theorem toAdic_chain (x : R) : G.adicD.d (U.toAdic x) = U.toAdic (U.D.d x) := by
  rw [toAdic, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toQ_D,
    G.fromPolynomial_chain]

/-- The isomorphism determined by the first derivative. -/
def fromAdic (s : G.Smooth) : G.Adic ≃ₐ[K] R := (G.adicIso s).trans U.fromQ

theorem fromAdic_apply (s : G.Smooth) (x : G.Adic) :
    U.fromAdic s x = U.fromQ (G.adicIso s x) := rfl

theorem fromAdic_symm (s : G.Smooth) : (U.fromAdic s).symm.toAlgHom = U.toAdic := rfl

theorem fromAdic_linear (s : G.Smooth) (a : A) :
    U.fromAdic s (G.linearSymbol a) = U.linear (G.jetCovector a) := by
  rw [fromAdic_apply, G.adicIso_linearSymbol, G.linearJet_apply, fromQ_linear]

theorem fromAdic_unique (s : G.Smooth) (f : G.Adic →ₐ[K] R)
    (h : ∀ a, f (G.linearSymbol a) = U.linear (G.jetCovector a)) :
    f = (U.fromAdic s).toAlgHom :=
  (G.adic_universal s U.linear).unique h (U.fromAdic_linear s)

theorem fromAdic_change (s : G.Smooth) :
    ((G.adicModel s).change U).toAlgHom = (U.fromAdic s).toAlgHom := by
  apply U.fromAdic_unique
  intro a
  rw [AlgEquiv.coe_toAlgHom, ← G.adicModel_linear s, SymmetricModel.change_linear]

theorem fromAdic_mem (s : G.Smooth) {q : ℕ} {x : G.Adic} :
    U.fromAdic s x ∈ U.part q ↔ x ∈ grade K (adic G.m) q := by
  rw [fromAdic_apply, fromQ_mem, ← mem_homogeneousSubmodule, G.adicIso_graded]

theorem fromAdic_chain (s : G.Smooth) (x : G.Adic) :
    U.D.d (U.fromAdic s x) = U.fromAdic s (G.adicD.d x) := by
  rw [fromAdic_apply, fromAdic_apply, D_fromQ, G.adicIso_chain]

theorem adic_differential (s : G.Smooth) :
    ((G.adicModel s).D).d = G.adicD.d := by
  have h : ∀ x, (G.adicModel s).fromAdic s x = x := fun x =>
    (DFunLike.congr_fun ((G.adicModel s).fromAdic_change s).symm x).trans
      ((G.adicModel s).change_self x)
  apply Derivation.ext
  intro x
  simpa only [h] using (G.adicModel s).fromAdic_chain s x

end Cochains
end AffineGroup
end
end CharTwo
