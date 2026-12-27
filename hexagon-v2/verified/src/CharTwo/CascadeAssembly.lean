import CharTwo.CascadeOffzero
import CharTwo.SectionTransfer
import CharTwo.VertexCartanGorenstein

/-!
# The positive-rank comparison from the root and Cartan calculations

The same subgroup parameters are used in the two-sided filtration,
the local Borel family and the polynomial inversion family. The rank
and dimension calculations refer to the actual group lattice.
-/
namespace CharTwo.AffineGroup.Flag.Data.OrdinaryData
open Vertex
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (p : d.OrdinaryData) (h : p.parameters.Strong) (hn : p.representative.n = p.parameters.n)

section
variable [IsDomain A] (s : G.Smooth) (ht : (p.parameters.curve h).tangent ≠ 0)
  (geo : d.Offzero (p.parameters.curve h).tangent)

include geo in
theorem orbit :
    d.OrbitData ((G.coneAction s).stabilizer (p.parameters.curve h).coneVelocity) := by
  let c := p.parameters.curve h
  exact ⟨p.expansion,⟨p.parameters⟩,p.positive,
    (c.cone_dense s (d := d) geo.dense).invariants d,
    c.fixed_norm s (p.dilates h).sweeps (p.fixed h s)⟩

include geo hn ht s in
theorem high {σ M : Type} [Fintype σ] [Fintype M] {n : ℕ} {v : M → ℕ}
    {r : σ → d.Cartan} {g : M → d.Cartan}
    (P : Free.Presentation K d.degreePart n v r g) : SectionHigh G.polyD := by
  let := puncture_reduced geo.reduced.charts
  have hb := p.test_of_norm (p.dilates h) (p.fixed h s) ht (h.cell p.cell hn) geo.dense
  exact Arc.high_of_cartan_presentation p.ordinary hb s (p.dilates h) (p.orbit h s geo)
    p.representative P

include geo hn ht in
theorem from_cartan {σ M : Type} [Fintype σ] [Fintype M] {n : ℕ} {v : M → ℕ}
    {r : σ → d.Cartan} {g : M → d.Cartan}
    (P : Free.Presentation K d.degreePart n v r g) :
    (p.parameters.curve h).Results s d := by
  let := puncture_reduced geo.reduced.charts
  exact p.cascade_results h hn s ht geo.dense (p.high h hn s ht geo P)

end

section
variable (red : G.Reductive) [Algebra.FiniteType K d.Cartan]
  (hp : Free.RegularPairing K d.degreePart)
  {a : F.P} (ha : a ∈ d.cascade) {l : List ↥d.roots} (hi : p.parameters.Separate l p.parameters.vectors)
  (ht : F.T.SelfCentralizing) (hc : CommutingPositions F (p.parameters.vectors a))
  (hb : F.T.RootBounds red.smooth d.D)

include hp hn ha hi ht hc hb

/-- All evaluation, symbol and filtration consequences in one implication. -/
theorem comparison : (p.parameters.curve h).Results red.smooth d ∧ ringKrullDim G.H = d.D := by
  let := red.domain
  let := d.cartan_domain red
  have geo := p.offzero h ha hi red.smooth ht hc hb
  have hf : Module.Finite K (d.nabla 0) := p.finite 0
  obtain ⟨n,σ,M,hσ,hM,v,r,g,P,_⟩ := Free.symmetric_presentation d.cartanDegreeGrading
    (p.expansion.degree_connected hf) hp
  exact ⟨p.from_cartan h hn red.smooth (p.velocity_ne h ha hi) geo P,geo.dimension⟩

include h in
/-- The same degree pairing gives Gorensteinness of both rings. -/
theorem theoremA : G.TheoremAAt red.smooth := by
  have r := (p.comparison h hn red hp ha hi ht hc hb).1
  let := red.domain
  obtain ⟨gh,gt⟩ := (r.cohomological (p.dilates h).scales).both_gorenstein_of_degree
    red p.expansion r.tate.height.some hp
  exact r.theoremA red gh gt

include h in
/-- The ordinary big cell forces invariance of the canonical generator
obtained by the degree transfer. There is no separate character input. -/
theorem theoremB : d.TheoremBAt red.smooth := by
  let := red.domain
  obtain ⟨r,dim⟩ := p.comparison h hn red hp ha hi ht hc hb
  have hc' := r.cohomological (p.dilates h).scales
  have dh := (hc'.dimensions red p.expansion r.tate.height.some).1
  let B := p.representative.bigCell (p.parameters.contracts p.positive) p.dense
  exact hc'.theoremBAt red p.parameters B p.expansion hp (dh.symm.trans dim) r.tate r.cup

include h in
theorem theorems : G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth :=
  ⟨p.theoremA h hn red hp ha hi ht hc hb,p.theoremB h hn red hp ha hi ht hc hb⟩

end
end
end CharTwo.AffineGroup.Flag.Data.OrdinaryData
