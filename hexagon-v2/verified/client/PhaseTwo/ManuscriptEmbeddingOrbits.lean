import PhaseTwo.ManuscriptEmbeddingCup
import PhaseTwo.ManuscriptOrbitCover

/-!
# The simultaneous extension clause of Theorem 8.6 for both orbit families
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

open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData
open PhaseTwo.Orbit

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {red : G.Reductive} {J : Finset F.P}

theorem face_charts {Y : G.AlgebraAction S}
    {q : Untwist K G.H →ₐ[K] Untwist K Y.firstInvariants}
    {C : Untwist K G.H →+ Untwist K G.H}
    (he : PointEquivariant (G.cupUntwist red.smooth) (firstUntwist Y red.smooth) q)
    (hf : FaceConclusion.{0} red d J Y q)
    (h : OnCharts d (G.cupUntwist red.smooth) C) :
    ∃ V : Untwist K Y.firstInvariants →+ Untwist K Y.firstInvariants,
      (∀ a, V (q a) = q (C a)) ∧ OnCharts d (firstUntwist Y red.smooth) V := by
  have ha := (CharTwo.theoremA K).at_group G red
  let := ha.cohomology_ring.finite
  let := hf.ring.finite
  let : IsDomain (Untwist K Y.firstInvariants) := hf.ring.domain
  let : IsNoetherianRing (Untwist K Y.firstInvariants) :=
    Algebra.FiniteType.isNoetherianRing K Y.firstInvariants
  let : IsNoetherianRing (Untwist K G.H) := Algebra.FiniteType.isNoetherianRing K G.H
  let : IsIntegrallyClosed (Untwist K G.H) := ha.cohomology_ring.normal
  have hb := (CharTwo.theoremB K G red F d).cohomology_weights
  obtain ⟨u⟩ := hb.upper
  obtain ⟨v⟩ := hb.height
  have hr := hf.projection u v
  exact quotient_charts red (AlgebraAction.equivariant_of_points
    (G.separating_of_smooth red.smooth) (fun g x => (he g x).symm)) hr.surjective hr.highest_surj h

theorem theorem8_6_splitting (red : G.Reductive) (d : F.Data) :
    ∃ C : Untwist K G.H →+ Untwist K G.H, OnCharts d (G.cupUntwist red.smooth) C ∧
    ∀ x : Null G,
      (∃ V : Untwist K (lieRing red x) →+ Untwist K (lieRing red x), (∀ a, V (lieU red x a) = lieU red x (C a)) ∧
        OnCharts d (firstUntwist (lieAct red x) red.smooth) V) ∧
      (∃ W : Untwist K (groupAction red x).firstInvariants →+ Untwist K (groupAction red x).firstInvariants, (∀ a, W (groupU red x a) = groupU red x (C a)) ∧
        OnCharts d (firstUntwist (groupAction red x) red.smooth) W) := by
  obtain ⟨C,hc⟩ := cup_charts red d
  refine ⟨C,hc,fun x => ?_⟩
  obtain ⟨_,⟨_,hl,hg⟩,_⟩ := paired_face.{0} red d x
  exact ⟨face_charts (lieU_equiv red x) hl hc,face_charts (groupU_equiv red x) hg hc⟩

end
end PhaseTwo.ManuscriptEmbedding
