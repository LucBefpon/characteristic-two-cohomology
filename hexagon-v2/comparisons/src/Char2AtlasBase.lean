import Char2AtlasIdentification

/-!
The affine spectrum of the release base algebra R, with R mapped into E.
The operator on this spectrum is fixed before quantifying over embeddings.
-/
namespace Char2Atlas.Base
open TopologicalSpace PrimeSpectrum
open PhaseTwo.ManuscriptEmbedding (Extension)
open PhaseTwo.ManuscriptEmbedding.Atlas (Germ germ_iff stalk_exists)
noncomputable section
set_option autoImplicit false

variable (K R E : Type) [Field K] [CommRing R] [Field E] [Algebra K R] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

def coordinates : Subalgebra K E := (IsScalarTower.toAlgHom K R E).range

def iso : R ≃ₐ[K] coordinates K R E :=
  AlgEquiv.ofInjective (IsScalarTower.toAlgHom K R E) (IsFractionRing.injective R E)

theorem iso_apply (r : R) : (iso K R E r : E) = algebraMap R E r := rfl

theorem fraction : IsFractionRing (coordinates K R E) E := by
  apply IsFractionRing.of_ringEquiv_left (iso K R E).symm.toRingEquiv
  intro a
  exact congrArg Subtype.val ((iso K R E).apply_symm_apply a).symm

def spectrum : PrimeSpectrum R ≃ₜ PrimeSpectrum (coordinates K R E) :=
  homeomorphOfRingEquiv (iso K R E).toRingEquiv

def rings (p : PrimeSpectrum R) : Subalgebra K E :=
  letI := fraction K R E
  (stalk_exists (E := E) (spectrum K R E p).isPrime).choose

theorem mem_rings (p : PrimeSpectrum R) (z : E) :
    z ∈ rings K R E p ↔ Germ (spectrum K R E p).asIdeal z := by
  let := fraction K R E
  exact (germ_iff (stalk_exists (E := E) (spectrum K R E p).isPrime).choose_spec.choose_spec).symm

def chart : Affine (rings K R E) (coordinates K R E) where
  pt := (spectrum K R E).symm
  emb := (spectrum K R E).symm.isOpenEmbedding
  localRing p z := by rw [mem_rings, Homeomorph.apply_symm_apply]

theorem cover (p : PrimeSpectrum R) : p ∈ (chart K R E).domain :=
  (spectrum K R E).symm.surjective p

theorem regular : RegularBase R (rings K R E) ⊤ :=
  fun r p _ => (chart K R E).le_at (cover K R E p) (iso K R E r).property

theorem mem_basic (p : PrimeSpectrum R) (b : R) :
    p ∈ (chart K R E).basic (iso K R E b) ↔ p ∈ basicOpen b := by
  obtain ⟨q, rfl⟩ := (spectrum K R E).symm.surjective p
  exact (chart K R E).mem_basic

variable {R E} {C : R →+ R} {D : E →+ E}

theorem preserves (he : Extension C D) : Regular (rings K R E) D := by
  intro p z hz
  rw [mem_rings] at hz ⊢
  refine germ_preserve he.linear (fun a => ?_) hz
  obtain ⟨r, rfl⟩ := (iso K R E).surjective a
  rw [iso_apply, he.base]
  exact (iso K R E (C r)).property

def splitting (he : Extension C D) : Operator (rings K R E) 1 :=
  descend he.linear (preserves K he)

theorem splitting_apply (he : Extension C D) (U : Opens (PrimeSpectrum R))
    (s : Sec (rings K R E) U) (x : U) :
    ((splitting K he).app U s).val x = D (s.val x) := rfl

theorem splitting_base (he : Extension C D) (r : R) :
    (splitting K he).app ⊤ (baseOn (regular K R E) le_rfl r) =
      baseOn (regular K R E) le_rfl (C r) :=
  sec_ext fun _ => he.base r

end
end Char2Atlas.Base
