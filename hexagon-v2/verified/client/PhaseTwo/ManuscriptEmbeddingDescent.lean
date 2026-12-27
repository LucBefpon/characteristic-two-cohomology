import PhaseTwo.ManuscriptEmbeddingPullCenter
import PhaseTwo.ManuscriptEmbeddingPushIdeal
import PhaseTwo.ManuscriptEmbeddingHighest

/-!
# The canonical splitting descends to each smaller orbit and its embeddings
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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : R →ₐ[K] S} {V : S →+ S}
    [IsNoetherianRing R] [IsIntegrallyClosed R] [IsNoetherianRing S] [IsDomain S]

theorem quotient_charts (red : G.Reductive) (he : X.Equivariant Y q)
    (hq : Function.Surjective q)
    (ho : ∀ y : Y.upperFixed F, ∃ x : X.upperFixed F, q x.val = y.val)
    (h : OnCharts d X C) :
    ∃ V : S →+ S, (∀ a, V (q a) = q (C a)) ∧ OnCharts d Y V := by
  obtain ⟨V,hv,hm,hc⟩ := push_split he hq h
  obtain ⟨hd,hp,ha⟩ := h.all
  let := charP_of_injective_algebraMap (algebraMap K S).injective 2
  obtain ⟨D,hD,_⟩ := ha (FractionRing R)
  have hs (P : Ideal S) (hh : Divisor P) (hP : BStable F Y P) : ∀ y ∈ P, V y ∈ P := by
    obtain ⟨a,y,hy,hne,hy'⟩ := hP.highest red d hh.2.1
    obtain ⟨x,rfl,hx⟩ := lift_highest red d he ho hy'
    have hx' : x ≠ 0 := fun h₀ => hne ((congrArg q h₀).trans (map_zero q))
    exact split_image hq hv hm.linear hm.one
      (stable_radical red d hD.borel (principal_stable hx) hx') hh hne hy
  refine ⟨V,hv,onCharts hc hm ?_⟩
  intro E _ _ _ _ _
  obtain ⟨W,hw⟩ := extend (E := E) hm.linear
  exact ⟨W,hw,fun _ _ c _ hy => descend_center he hq hD hw hv c hy,hs⟩

end
end PhaseTwo.ManuscriptEmbedding
