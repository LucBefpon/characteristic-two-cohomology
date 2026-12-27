import ProjBridgeProjective
import Char2AtlasAffineCenter

/-! A valuation of any overfield of the function field which contains
the ground field has a center on this model. Only ratios of coordinates
in one chart are needed. -/
noncomputable section
namespace ProjBridge.Coordinates
open Char2Atlas CharTwo
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K E Y ι F : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [Finite ι] [Nonempty ι]
    (p : Coordinates T) [Field F] [Algebra K F] (k : E →ₐ[K] F)
    (V : Subalgebra K F) (hv : ∀ z : F, z ∈ V ∨ z⁻¹ ∈ V)

include hv in
theorem valuationLocal : IsLocalRing V :=
  let W : ValuationSubring F := { V.toSubring with mem_or_inv_mem' := hv }
  inferInstanceAs (IsLocalRing W)

include p hv in
theorem bounded_chart : ∃ i, T i ≤ V.comap k := by
  let B := Submodule.span K (Set.range p.x)
  let : Module.Finite K B := Module.Finite.span_of_finite K (Set.finite_range p.x)
  let z (i : ι) : B := ⟨p.x i, Submodule.subset_span ⟨i,rfl⟩⟩
  let f := k.toLinearMap.comp B.subtype
  obtain ⟨i,hi⟩ := Valuative.maximum V hv f z
    (fun i => (map_ne_zero_iff k k.injective).mpr (p.nz i))
  refine ⟨i, ?_⟩
  rw [p.affines]
  apply Algebra.adjoin_le
  rintro _ ⟨j,rfl⟩
  change k (p.x j / p.x i) ∈ V
  rw [map_div₀]
  exact hi j

variable [∀ i, IsFractionRing (T i) E] (a : P.Cover T)

include p a hv in
theorem center : ∃ y, Center P.stalks V.val.toRingHom k.toRingHom y := by
  let := valuationLocal V hv
  let := local_of_cover a.charts a.cover
  obtain ⟨i,hi⟩ := p.bounded_chart k V hv
  let u := (k.comp (T i).val).codRestrict V fun x => hi x.property
  exact ⟨_,(a.charts i).center (j := V.val.toRingHom) (φ := k.toRingHom) u (fun _ => rfl)⟩

include p a hv in
theorem unique_center [PreirreducibleSpace Y] [∀ y, IsLocalRing (P.stalks y)]
    (sep : ClosedDiagonal a.charts) : ∃! y, Center P.stalks V.val.toRingHom k.toRingHom y := by
  let := valuationLocal V hv
  obtain ⟨x,hx⟩ := p.center k V hv a
  exact ⟨x, hx, fun y hy => sep.unique_center a.cover Subtype.val_injective hy hx⟩

include p a hv in
theorem bounded_stalk : ∃ y, P.stalks y ≤ V.comap k := by
  obtain ⟨y,u,_,hu⟩ := p.center k V hv a
  refine ⟨y, fun z hz => ?_⟩
  change k z ∈ V
  have e : (u ⟨z,hz⟩ : F) = k z := hu ⟨z,hz⟩
  exact e ▸ (u ⟨z,hz⟩).property

end ProjBridge.Coordinates
end
