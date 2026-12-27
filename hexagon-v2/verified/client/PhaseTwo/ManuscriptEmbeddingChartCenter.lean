import PhaseTwo.ManuscriptEmbeddingChartProjective

/-!
# Trivial central action on the two orbit models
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

theorem TrivialCenter.quotient (h : TrivialCenter X) {q : R →ₐ[K] S}
    (hq : Function.Surjective q) (he : PointEquivariant X Y q) : TrivialCenter Y := by
  intro c hc y
  obtain ⟨x,rfl⟩ := hq y
  rw [←he,h c hc]

theorem center_chart (hc : Trace.Chart p X j) (sep : G.separating) : TrivialCenter X := by
  intro c h x
  have hh := (Subgroup.mem_center_iff.mp ((Subgroup.center _).inv_mem h)) p.n
  have hm : c⁻¹ * p.n * (c⁻¹)⁻¹ = p.n := by rw [←hh,mul_inv_cancel_right]
  have hl := hc.fixed x c⁻¹ hm
  apply hc.inj
  rw [hc.act]
  apply sep
  intro g
  change G.regular (G.regularR c (j x)) g = G.regular (j x) g
  rw [G.regular_right,(Subgroup.mem_center_iff.mp h) g]
  have he := G.regular_left (j x) c⁻¹ g
  rwa [hl,inv_inv,eq_comm] at he

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem paired_center (red : G.Reductive) (d : F.Data) (x : Null G) :
    TrivialCenter (firstUntwist (lieAct red x) red.smooth) ∧
    TrivialCenter (firstUntwist (groupAction red x) red.smooth) := by
  obtain ⟨_,_,_,ht,_⟩ := lemma8_1 red d
  have h := center_chart ht (G.separating_of_smooth red.smooth)
  have hu := h.quotient (cup_bijective red).2
    (PointEquivariant.of_equivariant (cup_equivariant red))
  exact ⟨hu.quotient (lieU_surj red x) (lieU_equiv red x),
    hu.quotient (groupU_surj red x) (groupU_equiv red x)⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
