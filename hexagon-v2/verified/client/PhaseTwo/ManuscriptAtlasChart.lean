import PhaseTwo.ManuscriptAtlasOverlap
import PhaseTwo.ManuscriptAtlasInfinitesimal

/-!
# Affine charts for embeddings, with conditions at closed points only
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

theorem some_closed [Algebra.FiniteType K T] (hp : P.IsPrime) {b : T} (hb : b ∉ P) :
    ∃ M : Ideal T, M.IsMaximal ∧ P ≤ M ∧ b ∉ M := by
  let := isJacobsonRing_of_finiteType (A := K) (B := T)
  by_contra hn
  have hm : b ∈ P.jacobson := by
    exact Ideal.mem_sInf.mpr fun M h => by_contra fun h' => hn ⟨M,h.2,h.1,h'⟩
  rw [←Ideal.radical_eq_jacobson,hp.radical] at hm
  exact hb hm

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

/-- An affine chart of an equivariant embedding in its function field.
These tests involve only regular functions and the closed points of the
chart. The chart itself need not be preserved by the group. -/
structure Embedding (X : G.AlgebraAction R) (T : Subalgebra K E) : Prop where
  action : ∀ M : Ideal T, M.IsMaximal → ∀ t : T, Family M (fun g => translate X E g t)
  orbit : ∃ Z : Ideal T, Z ≠ ⊥ ∧ ClosedStable X ⊤ Z ∧
    ∀ M : Ideal T, M.IsMaximal → ¬Z ≤ M → Overlap R M

variable [Algebra.FiniteType K T]

theorem Embedding.regular (h : Embedding X T) : RegularAction X T := by
  rintro P hp x ⟨d,c,hd,he⟩
  obtain ⟨M,hm,hle,hn⟩ := some_closed hp hd
  obtain ⟨u,v,hv,hu⟩ := h.action M hm c
  obtain ⟨a,b,hb,ha⟩ := h.action M hm d
  have e1 := ha 1
  simp only [ChartModel.translate_one] at e1
  have hₐ : AffineGroup.specialize T (1 : G.Point K) a ∉ M := by
    rw [show AffineGroup.specialize T (1 : G.Point K) a =
        d * AffineGroup.specialize T (1 : G.Point K) b from Subtype.ext e1.symm]
    exact hm.isPrime.mul_notMem hn hb
  refine ⟨u*b,a*v,?_,fun g => ?_⟩
  · rw [map_mul]
    exact fun h' => hm.isPrime.mul_notMem hₐ hv (hle h')
  have e := congrArg (translate X E g) he
  rw [map_mul] at e
  rw [map_mul,map_mul,Subalgebra.coe_mul,Subalgebra.coe_mul,←ha,←hu]
  dsimp only
  rw [←e]
  ring

theorem Embedding.orbit_or_boundary (h : Embedding X T) (hp : Divisor P) :
    Overlap R P ∨ ∃ Z : Ideal T, ClosedStable X ⊤ Z ∧ P ∈ Z.minimalPrimes := by
  obtain ⟨Z,hz,hstab,ho⟩ := h.orbit
  by_cases he : Z ≤ P
  · right
    exact ⟨Z,hstab,⟨hp.1,he⟩,fun Q hQ => hp.2.2 Q hQ.1
      (fun h₀ => hz (bot_unique (h₀ ▸ hQ.2)))⟩
  obtain ⟨b,hb,hn⟩ := Set.not_subset.mp (show ¬ (Z : Set T) ⊆ P from he)
  obtain ⟨M,hm,hle,hb'⟩ := some_closed hp.1 hn
  exact .inl ((ho M hm (fun h' => hb' (h' hb))).mono hle)

variable [IsDomain R] [CharP R 2] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [IsFractionRing T E]

theorem Embedding.dichotomy (h : Embedding X T) (red : G.Reductive) (hp : Divisor P) :
    InvariantPoint X P ∨ Overlap R P := by
  let := Algebra.FiniteType.isNoetherianRing K T
  rcases h.orbit_or_boundary hp with ho|⟨Z,hz,he⟩
  · exact .inr ho
  exact .inl ((hz.stable h.regular).invariant red h.regular he)

theorem Embedding.boundary (h : Embedding X T) (red : G.Reductive) : Boundary X T := by
  intro P hp
  rcases h.dichotomy red hp with hi|ho
  · exact .inl hi
  obtain ⟨L,I,hs⟩ := stalk_exists hp.1
  exact .inr (ho.common hs)

end
end PhaseTwo.ManuscriptEmbedding.Atlas
