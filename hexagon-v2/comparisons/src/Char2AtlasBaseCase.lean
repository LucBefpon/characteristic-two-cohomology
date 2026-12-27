import Char2AtlasBaseProduct
import Char2AtlasTheorems

/-!
Non-vacuity of the geometric comparison on ordinary affine spectra.
The base has its real Zariski topology, actual localized stalks, the diagonal
defined by the multiplication map and the coaction supplied by X.
-/
namespace Char2Atlas
open TopologicalSpace
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
noncomputable section
set_option autoImplicit false

variable {K R E A : Type} [Field K] [CommRing R] [Field E] [Algebra K R] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction R} {C : R →+ R}
    [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}

theorem Every.base [IsDomain R] [Algebra.FiniteType K R] [IsIntegrallyClosed R]
    {P : ∀ (Y : Type) [TopologicalSpace Y] (L : Y → Subalgebra K E)
      [∀ y, IsLocalRing (L y)] (O : Opens Y),
      Identification L (Base.rings K R E) O → Action X L → Prop}
    (h : Every red X E P) :
    letI := Base.localRings K R E
    P (PrimeSpectrum R) (Base.rings K R E) ⊤ Base.self (Base.action X E) := by
  let := Base.localRings K R E
  let := productDomain red E
  let := Base.fraction K R E
  let := Algebra.FiniteType.of_surjective (Base.iso K R E).toAlgHom (Base.iso K R E).surjective
  let := IsIntegrallyClosed.of_equiv (Base.iso K R E).toRingEquiv
  let T := fun _ : Unit => Base.coordinates K R E
  let c := fun _ : Unit => Base.chart K R E
  have hc : ∀ p, ∃ i, p ∈ (c i).domain := fun p => ⟨(), Base.cover K R E p⟩
  have hs : ClosedDiagonal c := fun _ _ => (Base.chart K R E).diagonal_closed
  have he : (↑(⊤ : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)).Nonempty := ⟨⊥, trivial⟩
  obtain ⟨α, hu, hp⟩ := h (PrimeSpectrum R) Unit _ T c hc ⊤ Base.self he hs
    (fun _ => Base.product X E)
  rw [hu (Base.action X E)]
  exact hp

/-- The affine case interpreted in the intrinsic ideal sheaves. -/
def Base.Splits (d : F.Data) (X : G.AlgebraAction R) (C : R →+ R) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    letI := Base.localRings K R E
    ∃ D : E →+ E, Extension C D ∧ RationalCanonical d X D ∧
      ∃ τ : Operator (Base.rings K R E) 1, Compatible d C D τ Base.self (Base.action X E) τ

def Base.Orbits (X : G.AlgebraAction R) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    letI := Base.localRings K R E
    (∀ y, NormalAlong (Base.rings K R E) ((Base.action X E).orbitClosure y)) ∧
      GlobalSections (Base.rings K R E)

theorem Simultaneous.base [IsDomain R] [Algebra.FiniteType K R] [IsIntegrallyClosed R]
    (h : Simultaneous red d X C) : Base.Splits d X C := by
  intro E _ _ _ _ _
  let := Base.localRings K R E
  obtain ⟨D, he, hd, τ, _, ht, _, hg⟩ := h E
  obtain ⟨σ, hs⟩ := hg.base
  have eq : τ = σ := hs.unique τ (Base.self.intertwines ht ht)
  exact ⟨D, he, hd, τ, eq.symm ▸ hs⟩

theorem OrbitResults.base [IsDomain R] [Algebra.FiniteType K R] [IsIntegrallyClosed R]
    (h : OrbitResults red X) : Base.Orbits X := by
  intro E _ _ _ _ _
  obtain ⟨_, hn, hc⟩ := (h E).base
  exact ⟨hn, hc inferInstance⟩

end
end Char2Atlas
