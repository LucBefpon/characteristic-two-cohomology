import PhaseTwo.ManuscriptEmbeddingLiftTrace

/-!
# Detection of arbitrary functions by the ordered upper word
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


theorem word_directions (red : G.Reductive) (h : p.RootSpaces) :
    d.upperScheme.AllDirections {g | ∃ c, d.upperInclusion.point g = p.upperWord c} := by
  intro v
  have hm : d.upperInclusion.tangent v ∈ unipotentLie F d := by
    rw [unipotentLie_eq_hull]
    exact ⟨v,rfl⟩
  rw [unipotentLie_eq_span red F d h] at hm
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  have he : p.upperLinear c = d.upperInclusion.tangent v := hc
  have ho (t : K) : p.upperWord (fun i => c i*t) ∈ d.upperGroup := by
    change _ ∈ (F.T.rising d.twiceRho : Set (G.Point K))
    rw [←(d.radicals red).1]
    exact p.factors_upper h.support.positive _ _
  refine ⟨fun t => Hull.member d.upperGroup (ho t),?_,fun t => ⟨_,Hull.incl_member _ _⟩⟩
  intro y
  obtain ⟨x,rfl⟩ := Hull.onto d.upperGroup y
  have hh := p.upper_curve c x
  rw [he,Hom.tangent_apply] at hh
  rw [←d.upperInclusion.counit x] at hh
  exact hh

theorem upper_equal (red : G.Reductive) (h : p.RootSpaces) {y : A}
    (he : p.upperChart x = p.upperChart y) (u : G.Point K) (hu : u ∈ F.U) :
    u.eval x = u.eval y := by
  let := Hull.domain d.upperGroup (F.T.rising_connected d.twiceRho)
  have hx : d.upperInclusion.pull (x-y) = 0 := by
    apply (word_directions red h).dense
    rintro g ⟨c,hc⟩
    rw [←Hom.point_eval,hc,map_sub,←G.regular_apply x,←G.regular_apply y,
      ←p.upperChart_at,←p.upperChart_at,he,sub_self]
  rw [←d.upperPoints red] at hu
  obtain ⟨g,rfl⟩ := hu
  have hh := congrArg g.eval hx
  rwa [←Hom.point_eval,map_sub,map_zero,sub_eq_zero] at hh

end
end PhaseTwo.ManuscriptEmbedding.Lift
