import TargetBridgeSlice

/-! Equality on actual sections after restriction to each chosen chart.
In particular the pullbacks used in the canonical identities come from
the given action. The opens under consideration can be empty. -/
namespace TargetBridge.Generic
open TopologicalSpace PrimeSpectrum LRS CharTwo Char2Atlas QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R A Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {U : Set R} {i : Hom (openSpec K (zariski U)) P}
    {G : AffineGroup K A} {X : G.AlgebraAction R} [PreirreducibleSpace Y]
    [∀ y, IsReduced (P.stalk y)] (g : Generic P) (h : LocallyFT P)
    {b : Binary P (Spec K A) M} {a : Hom M P} {V W : Opens Y}
    [Algebra R g.E] [IsScalarTower K R g.E] [IsFractionRing R g.E]
    (α : Action X g.sheaf.stalks) (mv : ∀ v y, atGroup b a v y = α.move v y)

include mv in
theorem slice_le (t : Y) (v : G.Point K) (m : ∀ y ∈ W, α.move v y ∈ V) :
    preimage (g.chartMap h t).cont W ≤ preimage (g.slice h b a t v).cont V := by
  intro x hx
  change (g.slice h b a t v).pt x ∈ V
  rw [g.slice_pt,mv]
  exact m _ hx

variable (hi : i.IsOpenImmersion) (p : g.sheaf.Patch R hi.image)
    (hc : ∀ r, i.pull hi.image (p.coord r) = openSection K (preimage i.cont hi.image) r)
    (ho : (hi.image : Set Y).Nonempty) (he : Equivariant X b a i)

include hc ho he in
theorem slice_pull (t : Y) (v : G.Point K) (m : ∀ y ∈ W, α.move v y ∈ V) (s : P.obj V) :
    (g.chartMap h t).pull W ((g.cover h).pullTo α v m s) =
      (Spec K (g.T h t)).res (g.slice_le h α mv t v m) ((g.slice h b a t v).pull V s) := by
  apply (Fractions.compare (fun q => q) continuous_id K g.E
    (preimage (g.chartMap h t).cont W)).injective
  apply sec_ext
  intro x
  let y : preimage (g.slice h b a t v).cont V := ⟨x.val,g.slice_le h α mv t v m x.property⟩
  let z : W := ⟨(g.chartMap h t).pt x.val,x.property⟩
  have e := congrArg (fun u : Sec g.sheaf.stalks W => u.val z)
    ((g.cover h).pullTo_apply α v m s)
  exact (g.chart_value h t ((g.cover h).pullTo α v m s) x).trans
    (e.trans (g.slice_value h hi p hc ho he t v s y).symm)

theorem jointly_injective {s r : P.obj V} (e : ∀ t, (g.chartMap h t).pull V s =
    (g.chartMap h t).pull V r) : s = r := by
  apply (g.sections h V).injective
  apply sec_ext
  intro y
  obtain ⟨t,q,hq⟩ := (g.cover h).cover y.val
  have eq := (g.chartMap_pt h t q).trans hq
  have mx : (g.chartMap h t).pt q ∈ V := eq.symm ▸ y.property
  let x : preimage (g.chartMap h t).cont V := ⟨q,mx⟩
  have k : (g.chartMap h t).onSections g.E V s = (g.chartMap h t).onSections g.E V r :=
    congrArg (Fractions.compare (fun p => p) continuous_id K g.E _) (e t)
  exact (g.chart_value h t s x).symm.trans
    ((congrFun (congrArg Subtype.val k) x).trans (g.chart_value h t r x))

include hc ho he in
theorem unique_pull (v : G.Point K) (m : ∀ y ∈ W, α.move v y ∈ V) (s : P.obj V) :
    ∃! r : P.obj W, ∀ t, (g.chartMap h t).pull W r =
      (Spec K (g.T h t)).res (g.slice_le h α mv t v m) ((g.slice h b a t v).pull V s) := by
  refine ⟨(g.cover h).pullTo α v m s,fun t => g.slice_pull h α mv hi p hc ho he t v m s,?_⟩
  intro r hr
  exact g.jointly_injective h fun t => (hr t).trans (g.slice_pull h α mv hi p hc ho he t v m s).symm

#print axioms slice_pull
#print axioms jointly_injective
#print axioms unique_pull

end
end TargetBridge.Generic
