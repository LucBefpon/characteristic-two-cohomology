import PhaseTwo.ManuscriptEarlySpecialScalarNormal

/-! # Full preimages of the stabilizers on the group side -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

namespace ScalarQuotient
variable (q : ScalarQuotient π p) (red : G.Reductive) (a : Label K y)

include q red in
theorem group_preimage (hs : 2*rk y < n+1) (D : Type) [CommRing D] [Algebra K D]
    (g : (group K n).Point D) :
    π.point g ∈ ((G.involutionAction red.smooth).schemeStabilizer
        (atE red (lieImage π y))).points D ↔
      g ∈ (((group K n).involutionAction (reductive K n).smooth).schemeStabilizer
        (atE (reductive K n) y)).points D := by
  rw [atE,atE,involution_stabilizer_test,involution_stabilizer_test,
    ← q.relates red,← Translation.point_base]
  let u := (expPoint (reductive K n) y).val
  let h := base D u
  change π.point g * π.point h * (π.point g)⁻¹ = π.point h ↔ g * h * g⁻¹ = h
  rw [← map_inv,← map_mul,← map_mul]
  refine ⟨fun hg => ?_,congrArg π.point⟩
  let c := g * h * g⁻¹ * h⁻¹
  have hc : π.point c = 1 := by
    dsimp only [c]
    rw [map_mul,hg,map_inv,mul_inv_cancel]
  obtain ⟨a⟩ := label K y
  let m := q.groupMark red a
  obtain ⟨b,hb⟩ := isConj_iff.mp m.conjugate
  have ht : c ∈ Translation.minus π (flag K n) a.w D := by
    apply (m.stabilizes hc).mpr
    have he : c * base D m.point = Translation.conjugated u (base D b * g) := by
      rw [← hb,base_mul,base_mul,base_inv,← mul_assoc,← mul_assoc,
        ← Subgroup.mem_center_iff.mp (q.isogeny.central _ c hc) (base D b)]
      change base D b * c * h * _ = (base D b * g) * h * (base D b * g)⁻¹
      dsimp only [c]
      group
    rw [he]
    exact Translation.OnClosure.conjugate _ _ _
  rw [q.minus a hs,Subgroup.mem_bot] at ht
  exact mul_inv_eq_one.mp ht

include q red in
theorem stabilizer_reduced (hs : 2*rk y < n+1) :
    IsReduced ((G.involutionAction red.smooth).schemeStabilizer
      (atE red (lieImage π y))).Coord := by
  let U := ((group K n).involutionAction (reductive K n).smooth).schemeStabilizer
    (atE (reductive K n) y)
  let V := (G.involutionAction red.smooth).schemeStabilizer (atE red (lieImage π y))
  let := OrbitRow.smooth_reduced U (small K y hs).2.2.2.1
  obtain ⟨S,_,_,f,w,hf,hw⟩ := Translation.lift_test q.isogeny (⟨V.π⟩ : G.Point V.Coord)
  have hu : w ∈ U.points S := (q.group_preimage red hs S w).mp (by
    rw [hw]
    exact V.extend _ _ V.universal)
  let g := Ideal.Quotient.liftₐ U.ideal w.eval ((U.test _ _).mp hu)
  refine ⟨fun z hz => ?_⟩
  obtain ⟨a,rfl⟩ := V.immersion z
  have hz' : IsNilpotent (U.π (π.pull a)) := by
    have hp := (V.test _ _).mp ((q.group_preimage red hs U.Coord _).mpr U.universal)
    obtain ⟨r,hr⟩ := hz
    refine ⟨r,?_⟩
    rw [← map_pow,← map_pow]
    have hv : a ^ r ∈ V.ideal := Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_pow V.π a r).trans hr)
    exact hp hv
  apply hf
  change (Point.extend f (⟨V.π⟩ : G.Point V.Coord)).eval a = _
  rw [← hw,Hom.point_eval,map_zero]
  exact (congrArg g hz'.eq_zero).trans (map_zero _)

end ScalarQuotient

end
end PhaseTwo.Manuscript.Special
