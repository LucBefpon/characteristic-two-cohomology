import PhaseTwo.ManuscriptAtlasChart

/-!
# Transporting Borel stability and codimension across the open orbit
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

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

def BClosed (d : F.Data) (X : G.AlgebraAction R) (P : Ideal T) : Prop :=
  ClosedStable X F.T.τ.range P ∧ ClosedStable X (F.T.rising d.twiceRho) P

variable [Algebra.FiniteType K A] [Algebra.FiniteType K T] [IsFractionRing T E]

theorem ClosedStable.transfer {H : Subgroup (G.Point K)} (h : ClosedStable X H P)
    (hc : G.Connected (H : Set (G.Point K))) (hr : RegularAction X T)
    {Q : Ideal R} (hs : CommonPoint Q P) (g : G.Point K) (hg : g ∈ H) (x : R) (hx : x ∈ Q) :
    X.act g x ∈ Q := by
  let := Algebra.FiniteType.isNoetherianRing K T
  obtain ⟨L,I,hp,hq⟩ := hs
  have hm : P ∈ P.minimalPrimes := ⟨⟨hp.prime,le_rfl⟩,fun _ h' _ => h'.2⟩
  have hu := (h.stable hr).ideal hc hm hp g hg (algebraMap R E x)
    ⟨_,(hq.base x).choose_spec.mpr hx⟩
  rw [translate_base] at hu
  exact (hq.base _).choose_spec.mp hu.choose_spec

variable [IsDomain R] [CharP R 2] [CharP K 2] [IsAlgClosed K]

theorem Embedding.divisor (h : Embedding X T) (red : G.Reductive) (d : F.Data)
    (hp : Divisor P) (hb : BClosed d X P) : BDivisor F X P := by
  refine ⟨hp,?_⟩
  rcases h.dichotomy red hp with hi|ho
  · exact .inl hi
  obtain ⟨L,I,hs⟩ := stalk_exists hp.1
  obtain ⟨Q,hq⟩ := ho.common hs
  have hq' : Divisor Q := by
    obtain ⟨L',I',ht,hr⟩ := hq
    exact (Model.compare hr).mpr ((Model.compare ht).mp hp)
  refine .inr ⟨Q,hq',⟨fun t => hb.1.transfer F.T.connected_points h.regular hq _ ⟨t,rfl⟩,?_⟩,hq⟩
  rw [(d.radicals red).1]
  exact hb.2.transfer (F.T.rising_connected d.twiceRho) h.regular hq

theorem Embedding.components (h : Embedding X T) (red : G.Reductive)
    (hz : ClosedStable X ⊤ Z) (hp : P ∈ Z.minimalPrimes) : InvariantPoint X P := by
  let := Algebra.FiniteType.isNoetherianRing K T
  exact (hz.stable h.regular).invariant red h.regular hp

end
end PhaseTwo.ManuscriptEmbedding.Atlas
