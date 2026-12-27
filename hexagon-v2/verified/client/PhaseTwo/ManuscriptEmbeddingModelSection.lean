import PhaseTwo.ManuscriptEmbeddingModelShift

/-!
# Sections of a linearized line bundle in a standard trivialization
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {T : Subalgebra K E} {P : Ideal T}

/-- On a standard open where the degree-one section v is nonvanishing,
f i extracts the ith homogeneous component divided by v^i. -/
structure Trivialization (X : G.AlgebraAction R) (Y : G.AlgebraAction S)
    (T : Subalgebra K E) where
  f : ℕ → S →ₗ[K] T
  v : S
  unit : f 1 v = 1
  shift : ∀ (g : G.Point K) (x : S) (i : ℕ),
    translate X E g (f i x) * (f 1 (Y.act g v) : E)^i = (f i (Y.act g x) : E)

variable [IsDomain R] [CharP R 2] [IsNoetherianRing R] [Algebra.FiniteType K A]
    [CharP K 2] [IsAlgClosed K]

theorem Trivialization.divisor (tr : Trivialization X Y T)
    (red : G.Reductive) (d : F.Data) (hb : Boundary X T)
    {x : S} {a : F.P} (hx : d.weights.Highest Y.rep.onPoints a x)
    (i : ℕ) (hne : tr.f i x ≠ 0) (hp : Divisor P) (hm : tr.f i x ∈ P) :
    BDivisor F X P := by
  refine ⟨hp,?_⟩
  rcases hb P hp with hi|⟨Q,hq⟩
  · exact Or.inl hi
  have hq' : Divisor Q := by
    obtain ⟨L,I,ht,hs⟩ := hq
    exact (compare hs).mpr ((compare ht).mp hp)
  have hs (H : Subgroup (G.Point K)) (hH : G.Connected (H : Set (G.Point K)))
      (h : ∀ g ∈ H, ∃ b : K, Y.rep.onPoints g x = b • x) :
      ∀ g ∈ H, ∀ z ∈ Q, X.act g z ∈ Q := by
    apply stable_zeros hp hq H hH (tr.f 1) tr.unit hne i (Y := Y)
    intro g hg
    obtain ⟨b,hb⟩ := h g hg
    refine ⟨tr.f i (Y.act g x),?_,tr.shift g x i⟩
    rw [←Y.act_rep,hb,map_smul]
    exact (P.restrictScalars K).smul_mem _ hm
  refine Or.inr ⟨Q,hq',⟨?_,?_⟩,hq⟩
  · exact fun t => hs _ F.T.connected_points (fun g hg => ⟨_,hx.1 g hg⟩) _ ⟨t,rfl⟩
  have hu : ∀ g ∈ F.U, ∃ b : K, Y.rep.onPoints g x = b • x :=
    fun g hg => ⟨1,by rw [one_smul];exact hx.2 _ hg⟩
  rw [(d.radicals red).1] at hu ⊢
  exact hs _ (F.T.rising_connected d.twiceRho) hu

end
end PhaseTwo.ManuscriptEmbedding.Model
