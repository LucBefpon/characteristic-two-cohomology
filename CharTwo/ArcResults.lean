import CharTwo.ArcWeights

/-!
# Joint evaluation, symbol and weight consequences of an orbit family

One polynomial family is used for both algebras. The torus stabilizer
test at the nonzero specialization propagates to the tangent by
polynomial identity, and only the Borel orbit on the cone has to be
tested for density.
-/
namespace CharTwo.AffineGroup.Arc
open Symbol Vertex
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (c : G.Arc K)

theorem commutes_specialize (sweep : c.Sweeps F) {g : G.Point K} (hg : g ∈ F.T.τ.range)
    (he : g⁻¹ * c.specialize 1 * g = c.specialize 1) (z : Kˣ) :
    g⁻¹ * c.specialize z * g = c.specialize z := by
  obtain ⟨r,hr,hs⟩ := sweep z
  have hc : Commute g r := by
    obtain ⟨x,rfl⟩ := hg
    obtain ⟨y,rfl⟩ := hr
    exact (Commute.all x y).map F.T.τ
  have hr' : (MulAut.conj g)⁻¹ r = r := by
    rw [MulAut.conj_inv_apply,hc.inv_left.eq,mul_assoc,inv_mul_cancel,mul_one]
  have hy : (MulAut.conj g)⁻¹ (c.specialize 1) = c.specialize 1 := he
  rw [← MulAut.conj_inv_apply,hs,map_mul,map_mul,map_inv,hr',hy]

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] (s : G.Smooth)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem fixed_tangent (sweep : c.Sweeps F) {g : G.Point K} (hg : g ∈ F.T.τ.range)
    (he : g⁻¹ * c.specialize 1 * g = c.specialize 1) :
    (conjugate g).tangent c.tangent = c.tangent := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [Hom.tangent_apply, tangent_apply, tangent_apply]
  have h : c.family ((conjugate g).pull a) = c.family a := by
    apply poly_units_ext
    intro z
    rw [← c.specialize_eval,← c.specialize_eval]
    change ((conjugate g).point (c.specialize z)).eval a = _
    rw [conjugate_point]
    exact congrArg (fun x : G.Point K => x.eval a) (c.commutes_specialize sweep hg he z)
  rw [h]

theorem fixed_norm [IsReduced A] {d : F.Data} (sweep : c.Sweeps F)
    (fix : d.FixesNorm ((G.involutionAction s).stabilizer c.involution)) :
    d.FixesNorm ((G.coneAction s).stabilizer c.coneVelocity) := by
  intro t
  obtain ⟨u,hu,he⟩ := fix t
  exact ⟨u,hu,c.tangent_stabilizer s (c.fixed_tangent sweep ⟨t*u,rfl⟩
    ((c.mem_stabilizer_involution s _).mp he))⟩

/-- Consequences on the actual maps and algebras. This record keeps the
specific highest coefficient map for the second grading comparison. -/
structure Results (c : G.Arc K) (s : G.Smooth) (d : F.Data) : Prop where
  cone : (G.coneAction s).OrbitBounds c.coneVelocity (G.evalHFirst s)
  involutions : (G.involutionAction s).OrbitBounds c.involution (G.evalTFirst s)
  symbol : Nonempty (G.SymbolIso s)
  tate : d.WeightConclusion (G.tateUntwist s)
  cup : d.WeightConclusion (G.cupUntwist s)
  sections : d.FiniteSections
  peaks : d.Peaks (G.cupUntwist s) (G.ε.comp (c.cupRoot s))
  full : peaks.Full

variable {c s} {d : F.Data}

theorem Results.theoremA (h : G.Reductive) (r : c.Results h.smooth d)
    (gh : Gorenstein G.H) (gt : Gorenstein G.T) : G.TheoremAAt h.smooth :=
  h.assemble_orbits r.cone r.involutions r.symbol.some gh gt

variable [IsDomain A] [IsReduced ↥(Puncture G.polyD)]
  {e : d.Expansion} {B : BigCell d.boundedWeights} {o : BigCell.Opposition e.doubled}

/-- The ordinary two-sided and orbit inputs no longer include any
conclusion about the dimensions, rows, or images of the two algebras. -/
theorem results (s : G.Smooth) (D : B.Ordinary o) (h : B.TestOrbit c)
    (sweep : c.Sweeps F) (fix : d.FixesNorm ((G.involutionAction s).stabilizer c.involution))
    (roots : d.RootGroups) (pos : d.PositiveHeights) (high : SectionHigh G.polyD) :
    c.Results s d := by
  have ht := D.at_open h.cell
  have dt := c.involution_dense s sweep h.tangent h.dense (ht.orbit_injective (square_roots K))
  have dn := c.cone_dense s h.dense
  have hi : d.OrbitData ((G.involutionAction s).stabilizer c.involution) :=
    ⟨e,⟨roots⟩,pos,dt.invariants d,fix⟩
  have hn : d.OrbitData ((G.coneAction s).stabilizer c.coneVelocity) :=
    ⟨e,⟨roots⟩,pos,dn.invariants d,c.fixed_norm s sweep fix⟩
  have bt := c.tate_injective s ht
  have bv := c.vertex_bijective s D h high
  have bn := c.cup_injective s h bv
  have pt := AlgebraAction.orbit_peaks (f := G.evalTFirst s) s G.tateAction (G.tate_factors s)
    (G.evalT_rational s) hi bt
  have pn := AlgebraAction.orbit_peaks (f := G.evalHFirst s) s G.cupAction (G.cup_factors s)
    (G.evalH_rational s) hn bn
  have fin := D.twoSided.finite_sections
  have sec := D.twoSided.has_sections
  have lt := c.tate_lower s pt ht
  have ln := c.cup_lower s D h pn bv
  obtain ⟨t,tw⟩ := AlgebraAction.orbit_conclusions (f := G.evalTFirst s) s G.tateAction (G.tate_factors s)
    (G.evalT_rational s) hi bt fin sec lt
  obtain ⟨n,nw⟩ := AlgebraAction.orbit_conclusions (f := G.evalHFirst s) s G.cupAction (G.cup_factors s)
    (G.evalH_rational s) hn bn fin sec ln
  exact ⟨n,t,⟨D.symbolIso h s (square_roots K) high⟩,tw,nw,fin,pn,pn.full_of_lower fin ln⟩

end
end CharTwo.AffineGroup.Arc
