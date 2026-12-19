import CharTwo.CascadeProduct
import CharTwo.ArcOrdinary

/-!
# The cascade curve and its orbit tests

The curve is an actual coordinate map into K[X], formed from the
negative parameters in the recursive order. All nonzero specializations
are conjugate under the torus. The torus norms centralize the curve, and
the rank-one identity puts its value at one in the required open cell.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

namespace RootGroups
variable (p : d.RootGroups)

theorem scaled {t : TorusPoints K F.rank} {k : K}
    (h : ∀ i : d.cascade, (character i.val t : K) = k) (x : K) :
    (F.T.τ t)⁻¹ * p.lowerProduct x * F.T.τ t = p.lowerProduct (k*x) := by
  apply OrderedProduct.conjugate
  intro i _
  have he := (p.member i).minus.scales t⁻¹ x
  rw [map_inv,inv_inv,character_neg,character_inv,inv_inv,h] at he
  exact he

namespace Strong
variable [CharP K 2] {p} (h : p.Strong)

def representative (op : ∀ g, g ∈ F.plus ↔ p.n⁻¹*g*p.n ∈ F.minus)
    (hw : F.Implements p.n d.w₀.toLinearMap) : d.Representative where
  n := p.n
  inv := h.n_inv
  opposite := op
  acts := hw

variable [Infinite K]

theorem dilates (e : d.Expansion) (hw : d.InvolutiveLongest) :
    (p.curve h).Dilates d := by
  intro z x
  rw [p.curve_at,p.curve_at]
  apply p.scaled
  intro i
  rw [character_pair,show Lattice.pair i.val d.η = 2 from e.degree_root hw _ i.property,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,zpow_natCast,Units.val_pow_eq_pow_val]

theorem cell (B : BigCell d.boundedWeights) (hn : B.n = p.n) :
    B.Open ((p.curve h).specialize 1) := by
  refine ⟨p.upperProduct 1,h.upper_mem _,1,F.T.τ.range.one_mem,p.upperProduct 1,h.upper_mem _,?_⟩
  rw [p.curve_at,hn,h.upper_inv,inv_one,mul_one,h.gauss]

variable [Algebra.FiniteType K A]

theorem fixed (s : G.Smooth) (e : d.Expansion) (hw : d.InvolutiveLongest) :
    d.FixesNorm ((G.involutionAction s).stabilizer (p.curve h).involution) := by
  apply d.fixesNorm_of_annihilator
  intro t ht
  rw [(p.curve h).mem_stabilizer_involution,p.curve_at]
  have hc (i : d.cascade) : (character i.val t : K) = 1 := by
    rw [ht _ (e.root_gamma hw _ i.property),Units.val_one]
  rw [p.scaled hc,one_mul]

end Strong
end RootGroups

namespace OrdinaryData
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (p : d.OrdinaryData) (h : p.parameters.Strong)
    (hn : p.representative.n = p.parameters.n)

omit [Algebra.FiniteType K A] in
theorem dilates : (p.parameters.curve h).Dilates d :=
  h.dilates p.expansion p.representative.involutive

theorem fixed (s : G.Smooth) :
    d.FixesNorm ((G.involutionAction s).stabilizer (p.parameters.curve h).involution) :=
  h.fixed s p.expansion p.representative.involutive

include hn in
theorem cascade_results (s : G.Smooth) [IsDomain A] [IsReduced ↥(Vertex.Puncture G.polyD)]
    (ht : (p.parameters.curve h).tangent ≠ 0)
    (hd : Arc.DenseBorel d.boundedWeights (p.parameters.curve h).tangent)
    (high : Vertex.SectionHigh G.polyD) : (p.parameters.curve h).Results s d :=
  p.results (p.dilates h) (p.fixed h s) ht (h.cell p.cell hn) hd high

end OrdinaryData
end
end CharTwo.AffineGroup.Flag.Data
