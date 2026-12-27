import PhaseTwo.OrbitFieldCascade
import PhaseTwo.OrbitFieldReps

/-! # Ground points and tangent vectors from an embedded negative root -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.Rigidity CharTwo.Extension.OrbitGeometry
open Rep HeightConjugate
open CharTwo.AstraSprint
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
variable {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {H : AffineGroup L B} {P : H.Flag} {d : F.Data} {b : P.Data}
    {e : P.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}
    {ι : H.Hom (G.extendField L)}

include red hs

omit [Algebra.FiniteType L B] in
theorem parameter_ground (h : Matches ι e) (hc : ι.ClosedImmersion) {a : P.P}
    (ha : a ≠ 0) (p : P.Parameter a) (hp : p.vector ≠ 0) :
    ∃ (t : Lˣ) (v : G.lie) (z : G.Point K),
      (t : L) • ι.tangent p.vector = KernelField.vector L v ∧
      ι.point (p.u (t : L)) = extendPoint L z := by
  obtain ⟨c,hd,he⟩ := push_arc ι p.arc
  have hc' : c.tangent ≠ 0 := by
    rw [hd]
    exact fun hv => hp (ι.inj_tangent hc (hv.trans (map_zero _).symm))
  have hv (x : L) : c.specialize x = ι.point (p.u x) := (he x).trans (congrArg ι.point (p.arc_at x))
  have hw (r : TorusPoints L F.rank) (x : L) :
      F.T.τ r * c.specialize x * (F.T.τ r)⁻¹ = c.specialize ((character (e a) r : L) * x) := by
    rw [hv,hv,parameter_scale h]
  obtain ⟨t,φ,hv',hφ⟩ :=
    RootField.all_values red hs (e a) ((map_ne_zero_iff e e.injective).mpr ha) c hc' hw
  refine ⟨t,φ.tangent (LineField.unit K),φ.point (linePoint K (1 : K)),?_,?_⟩
  · rw [hd] at hv'
    exact hv'
  apply (G.restrictPoint L L).injective
  rw [extendPoint_eq,← hv]
  have he' := hφ 1
  rw [mul_one] at he'
  rw [he']
  change _ = Point.extend (Algebra.ofId K L) (φ.point (linePoint K (1 : K)))
  rw [map_linePoint,map_one]

theorem negative_ground (h : Matches ι e) (hc : ι.ClosedImmersion) (redH : H.Reductive)
    (r : b.CascadeParameters) (i : b.cascade) :
    ∃ (t : Lˣ) (v : G.lie) (z : G.Point K),
      (t : L) • ι.tangent (r.E i) = KernelField.vector L v ∧
      ι.point ((r.root i).minus.u (t : L)) = extendPoint L z :=
  parameter_ground red hs h hc
    (neg_ne_zero.mpr ((b.positive i.val).mp (b.recursion.subset i.property)).1)
    (r.root i).minus ((r.negative redH) i).1

end
end PhaseTwo.OrbitField
