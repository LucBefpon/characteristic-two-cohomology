import CharTwo.VertexOrbitChoices

/-!
# Both rows at the prescribed points

The specialization at one and the Weyl representative are conjugate
inside the Borel. Independent changes to the summands of X amount to
a torus translation, which commutes with the integral cocharacter η.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace Flag.Data
open AlgebraAction

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem etaDegree_translate (t : TorusPoints K F.rank) (a : A) (q : ℕ) :
    d.EtaDegree q (G.rightPull (F.T.τ t) a) ↔ d.EtaDegree q a := by
  have he (g : G.Point K) :
      g.eval (G.rightPull (F.T.τ t) a) = (g * F.T.τ t).eval a := G.regular_right _ _ _
  have eq (g : G.Point K) (z : Kˣ) :
      g * (F.T.τ (cocharacter d.η z))⁻¹ * F.T.τ t =
        g * F.T.τ t * (F.T.τ (cocharacter d.η z))⁻¹ := by
    rw [mul_assoc,mul_assoc,←map_inv,←map_mul,←map_mul,mul_comm (cocharacter d.η z)⁻¹]
  constructor
  · intro h g z
    have h' := h (g * (F.T.τ t)⁻¹) z
    rwa [he,he,eq,inv_mul_cancel_right] at h'
  intro h g z
  rw [he,he,eq,h]

/-- Both image chains at n and X with the intrinsic grading criterion. -/
structure OrbitAt (d : F.Data) (s : G.Smooth) (n : G.Point K) (hn : n^2 = 1)
    (x : G.lie) (hx : G.rsq x = 0) : Prop where
  group : (G.involutionAction s).OrbitRow (involutionEval n hn) (G.evalTFirst s) F d.D
  lie : (G.coneAction s).OrbitRow (coneEval x hx) (G.evalHFirst s) F d.D
  eta : ∀ q b, d.EtaDegree q ((G.coneAction s).pullOrbit (coneEval x hx) (G.evalHFirst s) b)
      ↔ b ∈ G.Hq q

namespace OrbitAt
variable {s : G.Smooth} {n : G.Point K} {hn : n^2 = 1} {x : G.lie} {hx : G.rsq x = 0}
    (h : d.OrbitAt s n hn x hx)
include h

omit [IsAlgClosed K] in
theorem degree (q : ℕ) (a : A) :
    a ∈ (G.Hq q).map ((G.coneAction s).pullOrbit (coneEval x hx) (G.evalHFirst s)).toLinearMap ↔
      a ∈ squareSet (G.rightInvariants ((G.coneAction s).stabilizer (coneEval x hx))) ∧
        d.EtaDegree q a := by
  rw [←h.lie.image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨⟨b,rfl⟩,(h.eta _ _).mpr hb⟩
  rintro ⟨⟨b,rfl⟩,hb⟩
  exact ⟨b,(h.eta _ _).mp hb,rfl⟩

theorem degree_test (q : ℕ) (a : A) :
    a ∈ (G.Hq q).map ((G.coneAction s).pullOrbit (coneEval x hx) (G.evalHFirst s)).toLinearMap ↔
      a ∈ squareSet (G.rightInvariants ((G.coneAction s).stabilizer (coneEval x hx))) ∧
        d.SchemeEtaDegree q a := by
  rw [h.degree,etaDegree_test (G.separating_of_smooth s)]

end OrbitAt
end Flag.Data

namespace Arc
variable {c : G.Arc K}

theorem OrbitFacts.rows (red : G.Reductive) (h : c.OrbitFacts red.smooth d)
    {n : G.Point K} (hn : n^2 = 1) {x : G.lie} (hx : G.rsq x = 0)
    {u : G.Point K} (hu : u ∈ F.plus) (hn' : u * c.specialize 1 * u⁻¹ = n)
    (t : TorusPoints K F.rank) (hx' : localAd (F.T.τ t) c.tangent = x) :
    d.OrbitAt red.smooth n hn x hx := by
  have ei := c.involution_translate n hn red.smooth u hn'
  have ev := coneEval_translate red.smooth c.tangent c.tangent_rsq (F.T.τ t) hx hx'
  rw [←c.coneVelocity_eq_coneEval] at ev
  have ht : F.T.τ t ∈ F.plus := F.torus_plus ⟨t,rfl⟩
  refine ⟨(h.group.translate ei).row red (h.group_borel.translate hu ei)
    G.evalT_squares h.dim_tate, (h.cone.translate ev).row red (h.cone_borel.translate ht ev)
    G.evalH_squares h.dim_cup,?_⟩
  intro q b
  rw [AlgebraAction.pullOrbit_apply,AlgebraAction.orbitAt_translate ev,
    Flag.Data.etaDegree_translate]
  exact c.pullCup_eta_iff red.smooth h.scales h.cone.detect q b

end Arc

namespace Flag.Data.CascadeParameters

/-- The rank-one choices yield the actual n and X in the two rows,
including arbitrary nonzero vectors of the indicated opposite weights. -/
theorem orbit (r : d.CascadeParameters) (red : G.Reductive)
    {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E) :
    ∃ (hn : r.n^2 = 1) (hx : G.rsq (∑ i, E i) = 0),
      d.OrbitAt red.smooth r.n hn (∑ i, E i) hx := by
  obtain ⟨p,hs,he⟩ := r.extend red
  let strong := hs.support.strong p
  let c := p.curve strong
  have hn' : r.n^2 = 1 := by
    rw [←(r.realizes he).1,sq,←inv_mul_cancel p.n,strong.n_inv]
  have hu : p.upperProduct 1 * c.specialize 1 * (p.upperProduct 1)⁻¹ = r.n := by
    have huu : p.upperProduct 1 * p.upperProduct 1 = 1 := by
      rw [←inv_mul_cancel (p.upperProduct 1),strong.upper_inv]
    rw [←(r.realizes he).1,p.curve_at,strong.gauss,←mul_assoc,mul_inv_cancel_right,
      ←mul_assoc,huu,one_mul]
  obtain ⟨t,ht⟩ := hE.translate hs strong
  have hx : G.rsq (∑ i, E i) = 0 := by rw [←ht,localAd_sq,Arc.tangent_rsq,map_zero]
  exact ⟨hn',hx,(p.orbitFacts red strong).rows red hn' hx (strong.upper_mem 1).1 hu t ht⟩

end Flag.Data.CascadeParameters
end
end CharTwo.AffineGroup
