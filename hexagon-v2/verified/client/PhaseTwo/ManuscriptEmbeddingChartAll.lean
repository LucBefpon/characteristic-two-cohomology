import PhaseTwo.ManuscriptEmbeddingChartCenter

/-!
# Theorem 8.6 on arbitrary normal affine charts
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

open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData
open PhaseTwo.Orbit

/-- Orbit closures are normal on every normal affine chart. No group
action on the chart, projectivity or linearization is assumed. -/
def AllClosures (X : G.AlgebraAction R) : Prop :=
  ∃ (_ : IsDomain R) (_ : CharP R 2), ∀ (E : Type) [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    ∀ (T : Subalgebra K E) [IsFractionRing T E] [Algebra.FiniteType K T]
    [IsIntegrallyClosed T], Boundary X T →
    ∀ (S : Type) [CommRing S] [Algebra K S] [IsDomain S] (q : T →ₐ[K] S),
    Function.Surjective q → InvariantPoint X (RingHom.ker q) → IsIntegrallyClosed S

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem all_closures [hR : IsIntegrallyClosed R] [Algebra.FiniteType K R]
    (red : G.Reductive) (hc : TrivialCenter X) (h : OnCharts d X C) : AllClosures X := by
  let := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨h₁,h₂,hn⟩ := Model.normal_closures red h
  refine ⟨h₁,h₂,?_⟩
  intro E _ _ _ _ _ T _ _ _ hb S _ _ _ q hq hp
  have he := G.separating_of_smooth red.smooth
  let : IsIntegrallyClosed R := hR
  have hc' : Model.ProjectiveChart X T := projective_chart red hc hb
  exact hn E T hb S q hq hp ((hc'.ambient he).restrict he hq hp)

theorem theorem8_6_closures (red : G.Reductive) (d : F.Data) (x : Null G) :
    AllClosures (firstUntwist (lieAct red x) red.smooth) ∧
    AllClosures (firstUntwist (groupAction red x) red.smooth) := by
  obtain ⟨c₁,c₂⟩ := paired_center red d x
  obtain ⟨_,_,h⟩ := theorem8_6_splitting red d
  obtain ⟨⟨_,_,l⟩,⟨_,_,g⟩⟩ := h x
  obtain ⟨_,⟨_,hl,hg⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨p,_,_,_,_⟩ := lemma8_1 red d
  let := finite_untwist_tate red p
  let := Algebra.FiniteType.of_surjective (cupMap red) (cup_bijective red).2
  let := Algebra.FiniteType.of_surjective (lieU red x) (lieU_surj red x)
  let := Algebra.FiniteType.of_surjective (groupU red x) (groupU_surj red x)
  let h₁ : IsIntegrallyClosed (Untwist K (lieRing red x)) := hl.ring.normal
  let h₂ : IsIntegrallyClosed (Untwist K (groupAction red x).firstInvariants) := hg.ring.normal
  exact ⟨all_closures red c₁ l, all_closures red c₂ g⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
