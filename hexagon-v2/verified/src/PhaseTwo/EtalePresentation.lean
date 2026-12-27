import PhaseTwo.EtaleOpen
import Mathlib.RingTheory.FinitePresentation

/-!
# Finite presentation and the relative infinitesimal criterion for étaleness
-/
namespace PhaseTwo.Etale
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K R S T D E : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [CommRing D] [CommRing E] [Algebra K R] [Algebra K S] [Algebra K T]
    [Algebra K D] [Algebra K E]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S}
    {t : T} {x : S →ₐ[K] K} {z : D →ₐ[K] E}

open _root_.PhaseTwo.Chart

/-- Finite presentation with unique lifting against arbitrary nilpotent
surjections. The relative ideal-quotient criterion is given below. -/
structure Certificate (f : R →ₐ[K] S) : Prop where
  presentation : letI := f.toRingHom.toAlgebra; Algebra.FinitePresentation R S
  lifts : Lifts f

theorem Lifts.certificate [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (H : Lifts f) : Certificate f := by
  let := f.toRingHom.toAlgebra
  let := Algebra.FiniteType.isNoetherianRing K R
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  exact ⟨Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType K R S),H⟩

theorem Lifts.relative (H : Lifts f) :
    letI := f.toRingHom.toAlgebra
    ∀ ⦃B : Type⦄ [CommRing B] [Algebra R B] (I : Ideal B), IsNilpotent I →
      Function.Bijective ((Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] B) → S →ₐ[R] B ⧸ I) := by
  let := f.toRingHom.toAlgebra
  intro B _ _ I hn
  let := ((algebraMap R B).comp (algebraMap K R)).toAlgebra
  let : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let a := IsScalarTower.toAlgHom K R B
  let z := Ideal.Quotient.mkₐ K I
  have hz : Function.Surjective z := Ideal.Quotient.mkₐ_surjective K I
  have hnil : IsNilpotent (RingHom.ker z) := by
    rwa [show RingHom.ker z = I from Ideal.Quotient.mkₐ_ker K I]
  apply (Function.bijective_iff_existsUnique _).mpr
  intro v
  obtain ⟨b,⟨hb,hb'⟩,hb₁⟩ := H hz hnil a (v.restrictScalars K)
    (AlgHom.ext fun r => (v.commutes r).symm)
  let c : S →ₐ[R] B := { b.toRingHom with
    commutes' := fun r => DFunLike.congr_fun hb' r }
  refine ⟨c,AlgHom.ext (fun s => DFunLike.congr_fun hb s),?_⟩
  intro w hw
  have hw' := hb₁ (w.restrictScalars K)
    ⟨AlgHom.ext fun s => DFunLike.congr_fun hw s,AlgHom.ext fun r => w.commutes r⟩
  exact AlgHom.ext fun s => DFunLike.congr_fun hw' s

/-- The two standard conditions for étaleness, with the square-zero
test stated verbatim in relative algebra homomorphisms. -/
theorem Certificate.criterion (H : Certificate f) :
    letI := f.toRingHom.toAlgebra
    Algebra.FinitePresentation R S ∧
    ∀ ⦃B : Type⦄ [CommRing B] [Algebra R B] (I : Ideal B), I^2 = ⊥ →
      Function.Bijective ((Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] B) → S →ₐ[R] B ⧸ I) :=
  ⟨H.presentation,fun _ _ _ I hI => Lifts.relative H.lifts I ⟨2,hI⟩⟩

theorem of_jet [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (hf : JetAt f x) : ∃ d : S, x d = 1 ∧ Certificate ((loc K d).comp f) := by
  obtain ⟨d,hd,H⟩ := near hf
  let := loc_type K d
  exact ⟨d,hd,H.certificate⟩


end
end PhaseTwo.Etale

