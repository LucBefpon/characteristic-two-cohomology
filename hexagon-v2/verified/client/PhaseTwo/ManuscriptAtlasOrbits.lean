import PhaseTwo.ManuscriptAtlasSplitting
import PhaseTwo.ManuscriptEmbeddingGlobal
import PhaseTwo.ManuscriptEmbeddingChartAll

/-!
# Theorem 8.6 on all equivariant embeddings in closed-point charts
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

def Global (X : G.AlgebraAction R) : Prop :=
  ∃ (_ : IsDomain R) (_ : CharP R 2), ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E], ∀ (ι : Type) [Fintype ι] (T : ι → Subalgebra K E)
    [∀ i, IsFractionRing (T i) E] [∀ i, Algebra.FiniteType K (T i)]
    [∀ i, IsIntegrallyClosed (T i)], (∀ i, Embedding X (T i)) →
    ∀ (r : ι → E), (∀ i, r i ∈ T i) → (∀ i, r i ≠ 0) →
    ∃ e : ℕ, 0 < e ∧ ∃ Φ : E →+ E, FLinear e Φ ∧ Φ 1 = 1 ∧
      (∀ i, ∀ z ∈ T i, Φ (z / r i) ∈ T i) ∧
      (∀ x s : E, Φ (x / s^(2^e)) = Φ x / s)

def Closures (X : G.AlgebraAction R) : Prop :=
  ∃ (_ : IsDomain R) (_ : CharP R 2), ∀ (E : Type) [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    ∀ (T : Subalgebra K E) [IsFractionRing T E] [Algebra.FiniteType K T]
    [IsIntegrallyClosed T], Embedding X T →
    ∀ (S : Type) [CommRing S] [Algebra K S] [IsDomain S] (q : T →ₐ[K] S),
    Function.Surjective q → ClosedStable X ⊤ (RingHom.ker q) → IsIntegrallyClosed S

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem global (red : G.Reductive) (h : ManuscriptEmbedding.Global X) : Global X := by
  obtain ⟨h₁,h₂,h⟩ := h
  refine ⟨h₁,h₂,?_⟩
  intro E _ _ _ _ _ ι _ T _ _ _ he
  exact h E ι T fun i => (he i).boundary red

theorem closures (red : G.Reductive) (h : ChartModel.AllClosures X) : Closures X := by
  obtain ⟨h₁,h₂,h⟩ := h
  refine ⟨h₁,h₂,?_⟩
  intro E _ _ _ _ _ T _ _ _ he S _ _ _ q hq hp
  have hm : RingHom.ker q ∈ (RingHom.ker q).minimalPrimes :=
    ⟨⟨RingHom.ker_isPrime q,le_rfl⟩,fun _ h' _ => h'.2⟩
  exact h E T (he.boundary red) S q hq (he.components red hp hm)

def Conclusion (d : F.Data) (X : G.AlgebraAction R) : Prop :=
  (∃ C : R →+ R, Splitting d X C) ∧ Closures X ∧ Global X

open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData
open PhaseTwo.Orbit

theorem theorem8_6 (red : G.Reductive) (d : F.Data) (x : Null G) :
    Conclusion d (firstUntwist (lieAct red x) red.smooth) ∧
    Conclusion d (firstUntwist (groupAction red x) red.smooth) := by
  obtain ⟨_,_,h⟩ := theorem8_6_splitting red d
  obtain ⟨⟨V,_,hl⟩,⟨W,_,hg⟩⟩ := h x
  obtain ⟨cl,cg⟩ := ChartModel.theorem8_6_closures red d x
  obtain ⟨gl,gg⟩ := theorem8_6_global red d x
  exact ⟨⟨⟨V,splitting red hl⟩,closures red cl,global red gl⟩,
    ⟨⟨W,splitting red hg⟩,closures red cg,global red gg⟩⟩

end
end PhaseTwo.ManuscriptEmbedding.Atlas
