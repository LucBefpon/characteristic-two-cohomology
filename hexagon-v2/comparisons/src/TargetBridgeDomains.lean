import TargetBridgeChartIso
import TargetBridgeNeighborhood
import TargetBridgeCover

/-! Domains on the actual target, and a check that the chart criterion
and the affine-open-immersion criterion are interchangeable. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K Y : Type} [Field K] [TopologicalSpace Y] {P : LRS K Y}

theorem affineOpens_iff : AffineOpens P ↔ LocallyFT P := by
  refine ⟨AffineOpens.locally, fun h y => ?_⟩
  let n := h.nb y
  refine ⟨n.B,n.ring,n.alg,n.finite,n.chart.fromSpec (AlgHom.id K _),n.chart.immersion,?_⟩
  change y ∈ n.chart.immersion.image
  rw [n.chart.image_open]
  exact n.mem

variable [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (aff : AffineOpens P)

include aff in
theorem AffineOpens.domains :
    (∀ y, IsDomain (P.stalk y)) ∧
    ∀ V : Opens Y, (V : Set Y).Nonempty → IsDomain (P.obj V) := by
  let h := aff.locally
  let g := h.generic
  refine ⟨fun y => Function.Injective.isDomain (g.toField y) (g.inj h y),fun V m => ?_⟩
  exact Function.Injective.isDomain (g.sheaf.gen m) ((g.cover h).gen_injective m)

include aff in
theorem AffineOpens.generic_unique : ∃! η : Y, IsGenericPoint η Set.univ := by
  let h := aff.locally
  let g := h.generic
  refine ⟨g.η,g.point,?_⟩
  intro x hx
  let t := (g.chart h x)
  let m := (h.nb x).mem
  let n := generic_mem g.point (U := (h.nb x).dom) ⟨x,m⟩
  exact congrArg Subtype.val (t.spec.injective ((t.generic_eq hx m).trans
    (t.generic_eq g.point n).symm))

theorem AffineOpens.affine_restriction (t : Y) {V : Opens Y} (m : V ≤ (aff.locally.nb t).dom) :
    let h := aff.locally
    let g := h.generic
    let c := g.chart h t
    ∃ e : P.obj V ≃ₐ[K] (Spec K (g.T h t)).obj
        (Char2Atlas.preimage (c.fromSpec (AlgHom.id K _)).cont V),
      ∀ r, e (P.res m (c.coord r)) = Fractions.coord (fun q => q) K _ r :=
  ⟨(aff.locally.generic.chart aff.locally t).interior m,
    (aff.locally.generic.chart aff.locally t).interior_coord m⟩

#print axioms affineOpens_iff
#print axioms AffineOpens.domains
#print axioms AffineOpens.generic_unique
#print axioms AffineOpens.affine_restriction

end
end TargetBridge
