import PhaseTwo.ManuscriptAtlasBorel
import PhaseTwo.ManuscriptEmbeddingAll

/-!
# Lemma 8.1 with only closed-point conditions on the charts
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

/-- A single rational operator supplies the splitting on every chart,
including charts which are not invariant under any group action. -/
structure Splitting (d : F.Data) (X : G.AlgebraAction R) (C : R →+ R) : Prop where
  canonical : BCanonical d X C
  common : Common X C
  all : ∃ (_ : IsDomain R) (_ : CharP R 2),
    ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E]
      [IsScalarTower K R E] [IsFractionRing R E],
    ∃ D : E →+ E, Extension C D ∧ RationalCanonical d X D ∧
      ∀ (T : Subalgebra K E) [IsFractionRing T E] [Algebra.FiniteType K T] [IsIntegrallyClosed T],
      Embedding X T →
      ∃ U : T →+ T, FLinear 1 U ∧ U 1 = 1 ∧ (∀ x : T, (U x : E) = D x) ∧
        (∀ P : Ideal T, P.IsRadical → ClosedStable X ⊤ P → ∀ x ∈ P, U x ∈ P) ∧
        (∀ P : Ideal T, Divisor P → BClosed d X P → ∀ x ∈ P, U x ∈ P)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem splitting (red : G.Reductive) (h : OnCharts d X C) : Splitting d X C := by
  obtain ⟨h₁,h₂,he⟩ := h.all
  refine ⟨h.canonical,h.common,h₁,h₂,?_⟩
  intro E _ _ _ _ _
  obtain ⟨D,hd,hc,ht⟩ := he E
  refine ⟨D,hd.extendsMap,hc,?_⟩
  intro T _ _ _ hb
  let := Algebra.FiniteType.isNoetherianRing K T
  obtain ⟨U,hu,ho,hu',hi,hv⟩ := ht T (hb.boundary red)
  refine ⟨U,hu,ho,hu',?_,fun P hp hf => hv P (hb.divisor red d hp hf)⟩
  intro Z hr hz x hx
  apply hr
  rw [←Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
  exact fun P hp => hi P (hb.components red hz hp) x (hp.1.2 hx)

theorem lemma8_1 (red : G.Reductive) (d : F.Data) :
    ∃ (p : d.RootGroups) (j : Untwist K G.T →ₐ[K] A)
      (C : Untwist K G.T →+ Untwist K G.T),
      Trace.Chart p (G.tateUntwist red.smooth) j ∧ Splitting d (G.tateUntwist red.smooth) C := by
  obtain ⟨p,j,C,he,h⟩ := ManuscriptEmbedding.lemma8_1 red d
  exact ⟨p,j,C,he,splitting red h⟩

end
end PhaseTwo.ManuscriptEmbedding.Atlas
