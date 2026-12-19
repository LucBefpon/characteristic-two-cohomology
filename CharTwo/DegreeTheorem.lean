import CharTwo.DegreeStabilizer
import CharTwo.DegreeRows
import CharTwo.VertexOrbitRank
import CharTwo.VertexOrbit

/-!
# Orbit ranks, field degrees, integral closure and smoothness

The two actual maps are the evaluation of self-Ext on the reduced
restricted nullcone and Tate restriction to the involutions. The
defect is computed from the integral lattice of the specified group.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open Degree
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}

namespace OrbitRow
variable (h : Y.OrbitRow y f F D)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

structure Conclusions (h : Y.OrbitRow y f F D) (red : G.Reductive) (e : ℕ) : Prop where
  degree : h.DegreeFacts red e
  reduced : IsReduced (Y.schemeStabilizer y).Coord ↔ e = 0
  smooth : (Y.schemeStabilizer y).scheme.Smooth ↔ e = 0
  squares : (↑(Y.pullOrbit y f).range : Set A) = squareSet (Y.orbitAt y).range ↔
    (Y.schemeStabilizer y).scheme.Smooth ∧ IsIntegrallyClosed B
  locus : (↑(middle f).range : Set B) = {b | ∃ a : B, a^2 = b} ↔
    (Y.schemeStabilizer y).scheme.Smooth ∧ IsIntegrallyClosed B
  cover : ((Y.coverAction y red.smooth).schemeStabilizer (Y.coverPoint y)).ideal =
      (Y.schemeStabilizer y).ideal.radical

theorem conclusions [Algebra.FiniteType K B] (red : G.Reductive) {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D) :
    h.Conclusions red e := by
  let := red.domain
  exact ⟨h.degree_facts red hr,h.stabilizer_reduced_iff red hr,h.stabilizer_smooth_iff red hr,
    h.squares_criterion red hr,h.coordinate_criterion red hr,h.cover_stabilizer_radical red.smooth⟩

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open AlgebraAction
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {red : G.Reductive}
    {n : G.Point K} {hn : n^2 = 1} {x : G.lie} {hx : G.rsq x = 0}

theorem OrbitOnExt.conclusions (o : d.OrbitOnExt red n hn x hx)
    (r : d.OrbitRanks red.smooth n hn x hx) :
    o.group.Conclusions red d.f ∧ o.lie.Conclusions red d.f := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact ⟨o.group.conclusions red (by rw [r.group.rank,Nat.sub_add_cancel d.f_le_D]),
    o.lie.conclusions red (by rw [r.lie.rank,Nat.sub_add_cancel d.f_le_D])⟩

structure Degrees (d : F.Data) (red : G.Reductive) : Prop where
  defect : d.OrbitDefect
  existence : Nonempty d.CascadeParameters
  both : ∀ (r : d.CascadeParameters) {E : ↥d.cascade → G.lie}, d.NegativeVectors E →
    ∃ (hn : r.n^2 = 1) (hx : G.rsq (∑ i, E i) = 0)
      (o : d.OrbitOnExt red r.n hn (∑ i, E i) hx),
      d.OrbitRanks red.smooth r.n hn (∑ i, E i) hx ∧
      o.group.Conclusions red d.f ∧ o.lie.Conclusions red d.f

theorem degrees (d : F.Data) (red : G.Reductive) : d.Degrees red := by
  refine ⟨d.orbit_defect red,d.cascadeParameters_exist red,?_⟩
  intro r E he
  obtain ⟨a,b,_,o,m⟩ := r.orbit_with_ranks red he
  exact ⟨a,b,o,m,o.conclusions m⟩

end
end CharTwo.AffineGroup.Flag.Data

namespace CharTwo
open AffineGroup
set_option autoImplicit false

structure DegreeStatements : Prop where
  orbit : TheoremOrbit
  degrees : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type}
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (red : G.Reductive) (F : G.Flag) (d : F.Data), d.Degrees red

theorem degreeStatements : DegreeStatements :=
  ⟨theoremOrbit,fun _ _ _ _ _ _ _ _ _ red _ d => d.degrees red⟩

end CharTwo
#print axioms CharTwo.degreeStatements
