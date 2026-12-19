import CharTwo.VertexOrbitPoints
import CharTwo.FlagComparison

/-!
# Orbit bounds for any rank-one parameter system

The positive-rank proof uses the actual curve attached to the specified
rank-one choices. The torus proof instead uses the two scalar algebra
calculations, so no nonzero tangent hypothesis enters the result.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace AlgebraAction
variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

omit [Algebra.FiniteType K A] in
/-- On a reduced locus covered by the squares of scalars the orbit and
the reduced stabilizer invariant ring both consist of constants. -/
theorem scalar_orbit [IsReduced B] (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    (f : C →ₐ[K] X.firstInvariants) (F : G.Flag) (hd : G.separating)
    (h : Function.Surjective (algebraMap K C)) (sq : ∀ b : B, ∃ x, (f x).val = b^2) :
    X.OrbitBounds y f ∧ X.BorelDetects y F := by
  have all_scalar : Function.Surjective (algebraMap K B) := by
    intro b
    let φ := X.firstInvariants.val.comp f
    obtain ⟨x,hx⟩ := scalar_squares φ h sq b
    obtain ⟨k,rfl⟩ := h x
    exact ⟨k,(φ.commutes k).symm.trans hx⟩
  have fixed (g : G.Point K) : g ∈ X.stabilizer y := by
    rw [X.mem_stabilizer]
    apply AlgHom.ext
    intro b
    obtain ⟨k,rfl⟩ := all_scalar b
    rw [AlgHom.comp_apply,AlgHom.commutes]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x x' he
    obtain ⟨k,rfl⟩ := h x
    obtain ⟨l,rfl⟩ := h x'
    rw [AlgHom.commutes,AlgHom.commutes] at he
    let := G.nontrivial_ring
    exact congrArg (algebraMap K C) ((algebraMap K A).injective he)
  · intro a ha
    have he : a = algebraMap K A (G.ε a) := by
      apply hd
      intro g
      have hw := G.regular_right a g 1
      rw [one_mul,show G.regularR g a = a from ha g (fixed g),G.regular_one] at hw
      rw [AlgHom.commutes]
      exact hw.symm
    apply (AlgHom.mem_range _).mpr
    exact ⟨algebraMap K C (G.ε a)^2,by rw [map_pow,AlgHom.commutes,←he]⟩
  intro b hb
  obtain ⟨k,rfl⟩ := all_scalar b
  have hz := hb 1 F.plus.one_mem
  rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_self_apply] at hz
  rw [hz,map_zero]

end AlgebraAction

/-- Only the orbit tests, grading and dimensions needed here. -/
structure Arc.OrbitFacts (c : G.Arc K) (s : G.Smooth) (d : F.Data) : Prop where
  cone : (G.coneAction s).OrbitBounds c.coneVelocity (G.evalHFirst s)
  cone_borel : (G.coneAction s).BorelDetects c.coneVelocity F
  group : (G.involutionAction s).OrbitBounds c.involution (G.evalTFirst s)
  group_borel : (G.involutionAction s).BorelDetects c.involution F
  scales : c.Scales d
  dim_cup : ringKrullDim G.H = d.D
  dim_tate : ringKrullDim G.T = d.D

theorem Arc.orbitFacts_toral (c : G.Arc K) (s : G.Smooth) (d : F.Data)
    (h : F.Toral) (sc : c.Scales d) : c.OrbitFacts s d := by
  let : IsReduced G.Cone := G.polyD.cone_reduced
  let : IsReduced G.Involutions := Inversion.locus_reduced G.σ
  have hd := G.separating_of_smooth s
  obtain ⟨n,bn⟩ := (G.coneAction s).scalar_orbit c.coneVelocity (G.evalHFirst s)
    F hd (F.T.cup_scalar h hd) G.evalH_squares
  obtain ⟨i,bi⟩ := (G.involutionAction s).scalar_orbit c.involution (G.evalTFirst s)
    F hd (F.T.tate_scalar h hd) G.evalT_squares
  let : Nontrivial G.H := Bar.nontrivial_cup K G.Aug
  let : Nontrivial G.T := G.tateCounit.toRingHom.domain_nontrivial
  exact ⟨n,bn,i,bi,sc,
    (scalar_dimension (F.T.cup_scalar h hd)).trans (by simp [h.dimension]),
    (scalar_dimension (F.T.tate_scalar h hd)).trans (by simp [h.dimension])⟩

namespace Flag.Data

theorem OrdinaryData.orbitFacts (p : d.OrdinaryData) (red : G.Reductive)
    (hs : p.parameters.RootSpaces) (hn : p.representative.n = p.parameters.n)
    (hr : d.NoDouble) (rank : d.RootRank) (strong : p.parameters.Strong) :
    (p.parameters.curve strong).OrbitFacts red.smooth d := by
  let := red.domain
  let c := p.parameters.curve strong
  have dil := p.dilates strong
  by_cases h : d.roots.Nonempty
  · have hb := rank.residual red hr
    let := p.cartan_finiteType hs rank.central hr
    have hp := p.pairing_of_roots hs hr hn red h rank.central hb
    obtain ⟨a,ha,hc⟩ := p.parameters.commuting_cascade hs.support h
    obtain ⟨l,hi⟩ := p.parameters.separate hs.support hr
    have geo := p.offzero strong ha hi red.smooth rank.central hc hb
    let := Vertex.puncture_reduced geo.reduced.charts
    obtain ⟨r,dim⟩ := p.comparison strong hn red hp ha hi rank.central hc hb
    obtain ⟨dh,dt⟩ := (r.cohomological dil.scales).dimensions red p.expansion r.tate.height.some
    have ht := p.ordinary.at_open (strong.cell p.cell hn)
    have bc := c.cone_dense red.smooth (d := d) geo.dense
    have bi := c.involution_dense red.smooth (d := d) dil.sweeps
      (p.velocity_ne strong ha hi) geo.dense (ht.orbit_injective (square_roots K))
    exact ⟨r.cone,bc.detects,r.involutions,bi.detects,dil.scales,dim,dt.trans (dh.symm.trans dim)⟩
  exact c.orbitFacts_toral red.smooth d
    (rank.toral red (Finset.not_nonempty_iff_eq_empty.mp h)) dil.scales

/-- The rank and root-space estimates apply to any prescribed
parameters satisfying the rank-one identities. -/
theorem RootGroups.orbitFacts (p : d.RootGroups) (red : G.Reductive) (strong : p.Strong) :
    (p.curve strong).OrbitFacts red.smooth d := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  have hs : p.RootSpaces := rank.rootSpaces p.root hr
  let q := hs.ordinaryOfLower rank.central (rank.sections hr red) (rank.ordinary_lower red hr)
  exact q.orbitFacts red hs rfl hr rank strong

end Flag.Data
end
end CharTwo.AffineGroup
