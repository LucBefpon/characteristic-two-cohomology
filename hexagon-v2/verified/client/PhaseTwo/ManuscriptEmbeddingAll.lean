import PhaseTwo.ManuscriptEmbeddingCharts
import PhaseTwo.ManuscriptEmbeddingRational
import PhaseTwo.OrbitFace

/-!
# Lemma 8.1 in affine charts of the homogeneous function field
-/
namespace PhaseTwo.ManuscriptEmbedding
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
structure OnCharts (d : F.Data) (X : G.AlgebraAction R) (C : R →+ R) : Prop where
  canonical : BCanonical d X C
  common : Common X C
  all : ∃ (_ : IsDomain R) (_ : CharP R 2),
    ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E]
      [IsScalarTower K R E] [IsFractionRing R E],
    ∃ D : E →+ E, Compatible F X C D ∧ RationalCanonical d X D ∧
      ∀ (T : Subalgebra K E) [IsFractionRing T E] [IsNoetherianRing T] [IsIntegrallyClosed T],
      Boundary X T →
      ∃ U : T →+ T, FLinear 1 U ∧ U 1 = 1 ∧ (∀ x : T, (U x : E) = D x) ∧
        (∀ P : Ideal T, InvariantPoint X P → ∀ x ∈ P, U x ∈ P) ∧
        (∀ P : Ideal T, BDivisor F X P → ∀ x ∈ P, U x ∈ P)

theorem onCharts [IsDomain R] [CharP R 2] (hc : BCanonical d X C) (hm : Common X C)
    (he : ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E]
      [IsScalarTower K R E] [IsFractionRing R E], ∃ D : E →+ E, Compatible F X C D) :
    OnCharts d X C := by
  refine ⟨hc,hm,inferInstance,inferInstance,?_⟩
  intro E _ _ _ _ _
  obtain ⟨D,hd⟩ := he E
  exact ⟨D,hd,rational hc hd.extendsMap,fun _ _ _ _ => hd.split hc.one⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem lemma8_1 (red : G.Reductive) (d : F.Data) :
    ∃ (p : d.RootGroups) (j : Untwist K G.T →ₐ[K] A)
      (C : Untwist K G.T →+ Untwist K G.T),
      Trace.Chart p (G.tateUntwist red.smooth) j ∧ OnCharts d (G.tateUntwist red.smooth) C := by
  obtain ⟨p,j,C,v,z,f,h⟩ := frame red d
  let R := Untwist K G.T
  let := red.domain
  let : IsDomain R := Function.Injective.isDomain j f.chart.inj
  let : CharP R 2 := charP_of_injective_algebraMap (algebraMap K R).injective 2
  let : Algebra.FiniteType K R := finite_untwist_tate red p
  let := Algebra.FiniteType.isNoetherianRing K R
  let : IsIntegrallyClosed R := ((CharTwo.theoremA K).at_group G red).tate_ring.normal
  exact ⟨p,j,_,f.chart,onCharts h f.common fun _ _ _ _ _ _ => f.compatible red⟩

end
end PhaseTwo.ManuscriptEmbedding
