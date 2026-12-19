import CharTwo.VertexOrbitRows
import CharTwo.DerivedEvaluation

/-!
# The orbit statement on the derived self-Ext algebra

The maps in this statement are the orbit pullbacks of the exact
evaluation maps of Theorem A. The two characterizations of the graded
image use either geometric points or identities on all test algebras.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace AlgebraAction
variable {B C R : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] {X : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] X.firstInvariants} {D : ℕ}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem OrbitRow.precompose (h : X.OrbitRow y f F D) (e : R ≃ₐ[K] C) :
    X.OrbitRow y (f.comp e.toAlgHom) F D := by
  have hr : (X.pullOrbit y (f.comp e.toAlgHom)).range = (X.pullOrbit y f).range := by
    apply Subalgebra.ext
    intro a
    rw [AlgHom.mem_range,AlgHom.mem_range]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨e x,hx⟩
    rintro ⟨b,hb⟩
    obtain ⟨x,rfl⟩ := e.surjective b
    exact ⟨x,hb⟩
  refine ⟨h.domain,h.irreducible,h.dimension,h.detects,h.dense,h.locus_embedding,
    h.algebra_embedding.comp e.injective,h.stabilizer_reduction,h.invariants,?_,?_,?_,h.invariant⟩
  · rw [hr]
    exact h.coordinate_squares
  · rw [hr]
    exact h.image
  rw [hr]
  exact h.restriction

end AlgebraAction

namespace Flag.Data
open AlgebraAction

/-- Both rows with the evaluation maps on Tate cohomology and self-Ext,
and the adjoint and conjugation formulas for their underlying orbit maps. -/
structure OrbitOnExt (d : F.Data) (red : G.Reductive) (n : G.Point K) (hn : n^2 = 1)
    (x : G.lie) (hx : G.rsq x = 0) : Prop where
  group : (G.involutionAction red.smooth).OrbitRow (involutionEval n hn)
    red.tateEvaluation.toAlgHom F d.D
  lie : (G.coneAction red.smooth).OrbitRow (coneEval x hx)
    red.extEvaluation.toAlgHom F d.D
  conjugation : ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
    (g.eval.comp ((G.involutionAction red.smooth).orbitAt (involutionEval n hn))).comp
      (Inversion.restrict G.σ) = (g * base S n * g⁻¹).eval
  adjoint : ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
    G.vector ((g.eval.comp ((G.coneAction red.smooth).orbitAt (coneEval x hx))).comp
      G.polyD.restrict) = G.adj g⁻¹ (G.scalarLie S x)
  centralizer : ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
    g ∈ ((G.involutionAction red.smooth).schemeStabilizer (involutionEval n hn)).points S ↔
      g * base S n * g⁻¹ = base S n
  stabilizer : ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
    g ∈ ((G.coneAction red.smooth).schemeStabilizer (coneEval x hx)).points S ↔
      G.adj g⁻¹ (G.scalarLie S x) = G.scalarLie S x
  degree : ∀ (q : ℕ) (a : A),
    a ∈ (G.FirstExtq q).map ((G.coneAction red.smooth).pullOrbit
      (coneEval x hx) red.extEvaluation.toAlgHom).toLinearMap ↔
    a ∈ squareSet (G.rightInvariants ((G.coneAction red.smooth).stabilizer (coneEval x hx))) ∧
      d.EtaDegree q a
  degree_test : ∀ (q : ℕ) (a : A),
    a ∈ (G.FirstExtq q).map ((G.coneAction red.smooth).pullOrbit
      (coneEval x hx) red.extEvaluation.toAlgHom).toLinearMap ↔
    (∃ b, (Hull.incl ((G.coneAction red.smooth).stabilizer (coneEval x hx))).RightFixed b ∧
      b^2 = a) ∧ d.SchemeEtaDegree q a

theorem OrbitAt.derived (red : G.Reductive) {n : G.Point K} {hn : n^2 = 1}
    {x : G.lie} {hx : G.rsq x = 0} (h : d.OrbitAt red.smooth n hn x hx) :
    d.OrbitOnExt red n hn x hx := by
  let Y := G.coneAction red.smooth
  let y := coneEval x hx
  have he (q : ℕ) (a : A) :
      a ∈ (G.FirstExtq q).map (Y.pullOrbit y red.extEvaluation.toAlgHom).toLinearMap ↔
      a ∈ (G.Hq q).map (Y.pullOrbit y (G.evalHFirst red.smooth)).toLinearMap := by
    have hcomp (b : G.H) : Y.pullOrbit y red.extEvaluation.toAlgHom (G.barExt b) =
        Y.pullOrbit y (G.evalHFirst red.smooth) b := by
      rw [pullOrbit_apply,AlgEquiv.coe_toAlgHom,red.extEvaluation_bar,pullOrbit_apply]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨b,rfl⟩ := G.barExt.surjective u
      exact ⟨b,(G.barExt_mem_iff _ _).mp hu,(hcomp b).symm⟩
    rintro ⟨b,hb,rfl⟩
    exact ⟨G.barExt b,(G.barExt_mem_iff _ _).mpr hb,hcomp b⟩
  refine ⟨h.group,h.lie.precompose G.barExt.symm,
    fun _ _ _ => involution_orbit_test n hn red.smooth,
    fun _ _ _ => cone_orbit_test red.smooth x hx,
    fun _ _ _ => involution_stabilizer_test n hn red.smooth,
    fun _ _ _ => cone_stabilizer_test red.smooth x hx,
    fun q a => (he q a).trans (h.degree q a),?_⟩
  intro q a
  refine (he q a).trans ((h.degree_test q a).trans ?_)
  exact and_congr_left' (exists_congr fun b => and_congr_left' (h.lie.invariants b))

end Flag.Data
end
end CharTwo.AffineGroup
