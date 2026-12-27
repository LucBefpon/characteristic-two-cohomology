import PhaseTwo.ManuscriptEmbeddingChartGenerate
import PhaseTwo.ManuscriptEmbeddingChartRepresentation
import PhaseTwo.ManuscriptEmbeddingModelProjective

/-!
# Projective coordinates on every normal affine chart of the embedding
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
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

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

variable {a : G.Point K → E}
open Module

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem System.projective (h : System X M a) (sep : G.separating) (hl : Envelope X L)
    (hp : Pair T L M N b) : Model.ProjectiveChart X T := by
  let := Module.Finite.iff_fg.mpr (hp.fg hl.finite)
  let n := finrank K M
  let := Module.Finite.iff_fg.mpr ((hp.fg hl.finite).pow n)
  have hn : 0 < n := positive hp.one
  let v : ↥(M^n) := ⟨1,pair_le_pow hp n hn hp.one⟩
  obtain ⟨B,hB⟩ := h.representation sep hl hp
  refine ⟨↥(M^n),_,_,inferInstance,B,coordinates hp n,v,rfl,coordinates_generate hp n hn,?_⟩
  intro g m
  rw [hB,hB]
  change translate X E g m * ((h g).factor * translate X E g 1) =
    (h g).factor * translate X E g m
  rw [map_one,mul_one,mul_comm]

variable [IsDomain R] [CharP R 2] [CharP K 2] [Algebra.FiniteType K R]
    [IsIntegrallyClosed R] [IsFractionRing T E] [Algebra.FiniteType K T] [IsIntegrallyClosed T]

/-- A chart of a normal equivariant embedding has projective coordinates
for the rational action. Only the behavior of its prime divisors and the
trivial action of the center on the open orbit are needed here. -/
theorem projective_chart (red : G.Reductive) (hc : TrivialCenter X)
    (hb : Boundary X T) : Model.ProjectiveChart X T := by
  let := Algebra.FiniteType.isNoetherianRing K T
  obtain ⟨L,M,N,b,hl,hp⟩ := pair_exists X T
  have ht (g : G.Point K) : ∃ a : E, Transports M (translate X E g) a := by
    obtain ⟨γ,hγ,he⟩ := motion_to (E := E) red hc g
    rw [←he]
    exact hγ.lift hb hl hp
  choose a ha using ht
  exact System.projective (a := a) ha (G.separating_of_smooth red.smooth) hl hp

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
