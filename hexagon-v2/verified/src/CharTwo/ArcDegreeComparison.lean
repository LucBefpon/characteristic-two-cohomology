import CharTwo.ArcDegrees
import CharTwo.VertexCartanHeight

/-!
# Reading the second grading on the height-graded algebra

The choice of isomorphism matters. We use the matrix coefficients at
the specified velocity, so that scaling the velocity computes degrees
in the actual cup algebra. Projection to a single cohomological degree
lifts each height component back to the required filtered subspace.
-/
namespace CharTwo.AffineGroup.Arc.Results
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {c : G.Arc K}
  [IsAlgClosed K] {s : G.Smooth} (r : c.Results s d)

include r in
theorem cohomological [IsReduced A] (sc : c.Scales d) : d.CohomologicalComparison s := by
  let p := r.peaks
  let X := G.cupUntwist s
  refine ⟨p.heightIso r.full,fun q z => ?_⟩
  rw [p.heightIso_apply]
  constructor
  · intro hz m
    obtain ⟨x,hx⟩ := (d.heightFiltration X).component_mem m z
    refine ⟨G.cupPart q x.val,d.cupPart_W s x.property q,G.cupPart_mem q x.val,?_⟩
    apply p.hull_injective
    apply d.cartan_ext
    intro i
    rw [p.hull_leading,p.top_coeff,p.hull_component]
    by_cases hi : d.height i.val = m
    · rw [ite_eq_left hi,ite_eq_left hi]
      by_cases hq : d.degree i.val = q
      · rw [c.matrix_component d s sc q x.val hq]
        have he := congrArg (fun w => (p.hull w).val.coeff i) hx
        erw [p.hull_term m x,p.top_coeff m x,p.hull_component,ite_eq_left hi,ite_eq_left hi] at he
        exact he
      · rw [c.matrix_degree d s sc (G.cupPart_mem q x.val) hq,hz _ hq]
    · rw [ite_eq_right hi,ite_eq_right hi]
  · intro hz i hi
    obtain ⟨x,hx,hq,he⟩ := hz (d.height i.val)
    have ht := p.hull_component (d.height i.val) z i
    rw [ite_eq_left rfl,← he,p.hull_leading,p.top_coeff,ite_eq_left rfl] at ht
    exact ht.symm.trans (c.matrix_degree d s sc hq hi)

include r in
theorem character [IsReduced A] (sc : c.Scales d) : d.CharacterFormula s :=
  (r.cohomological sc).character r.peaks.expansion

variable [Algebra.FiniteType K d.Cartan]

include r in
theorem gorenstein (h : G.Reductive) (sc : c.Scales d)
    (hp : Vertex.Free.BoundedPairing K d.heightPart) : Gorenstein G.H ∧ Gorenstein G.T := by
  let := h.domain
  exact (r.cohomological sc).both_gorenstein h r.peaks.expansion r.tate.height.some hp

include r in
theorem complete (h : G.Reductive) (sc : c.Scales d)
    (hp : Vertex.Free.BoundedPairing K d.heightPart)
    (dim : ringKrullDim d.Cartan = d.D) (can : G.CanonicalShift d.D) :
    G.TheoremAAt h.smooth ∧ d.TheoremBAt h.smooth := by
  let := h.domain
  have hc := r.cohomological sc
  obtain ⟨gh,gt⟩ := r.gorenstein h sc hp
  obtain ⟨dh,dt⟩ := hc.dimensions h r.peaks.expansion r.tate.height.some
  exact ⟨r.theoremA h gh gt,dh.trans dim,dt.trans dim,r.tate,r.cup,hc,r.character sc,can⟩

end
end CharTwo.AffineGroup.Arc.Results
