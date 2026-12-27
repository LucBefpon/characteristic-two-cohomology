import FrobBridgeLocalLift

/-! A map with image in a locally liftable subspace factors through
its structure sheaf if it kills the kernel. First glue on each open. -/
namespace FrobBridge.Space
open CategoryTheory TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

variable {X Y Z : Space} {f : X ⟶ Z} {g : Y ⟶ Z}

structure Over (f : X ⟶ Z) (g : Y ⟶ Z) where
  pt : X.pts → Y.pts
  cont : Continuous pt
  comm : ∀ x, g.pt (pt x) = f.pt x
  lifts : LocalLift g
  kernel : ∀ U, RingHom.ker (g.app U) ≤ RingHom.ker (f.app U)

namespace Over
variable (d : Over f g) {U : Opens Y.pts} {V W : Opens Z.pts}

theorem sub (i : preimage g.cont V ≤ U) :
    preimage f.cont V ≤ preimage d.cont U :=
  fun x h => i (show g.pt (d.pt x) ∈ V from (d.comm x).symm ▸ h)

def Pulls (s : Y.obj U) (t : X.obj (preimage d.cont U)) : Prop :=
  ∀ (V : Opens Z.pts) (i : preimage g.cont V ≤ U) (a : Z.obj V),
    Y.res i s = g.app V a → X.res (d.sub i) t = f.app V a

include d in
theorem agree (s : Y.obj U) {a : Z.obj V} {b : Z.obj W}
    {i : preimage g.cont V ≤ U} {j : preimage g.cont W ≤ U}
    (ha : Y.res i s = g.app V a) (hb : Y.res j s = g.app W b) :
    X.res (preimage_le f.cont (inf_le_left : V ⊓ W ≤ V)) (f.app V a) =
      X.res (preimage_le f.cont inf_le_right) (f.app W b) := by
  rw [f.natural inf_le_left,f.natural inf_le_right]
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply d.kernel (V ⊓ W)
  rw [RingHom.mem_ker,map_sub,←g.natural inf_le_left,←g.natural inf_le_right,
    ←ha,←hb,Y.res_comp,Y.res_comp,sub_self]

theorem exists_pull (s : Y.obj U) : ∃ t, d.Pulls s t := by
  choose W mem i a ha using d.lifts U s
  have cov : ∀ x : preimage d.cont U, ∃ y, x.val ∈ preimage f.cont (W y) :=
    fun x => ⟨⟨d.pt x.val,x.property⟩,
      show f.pt x.val ∈ W ⟨d.pt x.val,x.property⟩ from (d.comm x.val) ▸ mem _⟩
  obtain ⟨t,ht,_⟩ := X.glue (fun y => preimage f.cont (W y)) (fun y => d.sub (i y)) cov
    (fun y => f.app (W y) (a y)) (fun y z => d.agree s (ha y) (ha z))
  refine ⟨t,fun V j b hb => ?_⟩
  apply Modules.local_ext X.structureModule (U := preimage f.cont V)
  intro x
  let y : U := ⟨d.pt x.val,d.sub j x.property⟩
  have hx : f.pt x.val ∈ W y := (d.comm x.val) ▸ mem y
  let k := preimage_le f.cont (inf_le_right : W y ⊓ V ≤ V)
  let l := preimage_le f.cont (inf_le_left : W y ⊓ V ≤ W y)
  refine ⟨preimage f.cont (W y ⊓ V),⟨hx,x.property⟩,k,?_⟩
  change X.res k (X.res (d.sub j) t) = X.res k (f.app V b)
  rw [X.res_comp,←X.res_comp (d.sub (i y)) l,ht]
  exact d.agree s (ha y) hb

def app (U : Opens Y.pts) (s : Y.obj U) : X.obj (preimage d.cont U) :=
  (d.exists_pull s).choose

theorem app_lift (s : Y.obj U) (i : preimage g.cont V ≤ U) (a : Z.obj V)
    (ha : Y.res i s = g.app V a) : X.res (d.sub i) (d.app U s) = f.app V a :=
  (d.exists_pull s).choose_spec V i a ha

include d in
theorem pair (s t : Y.obj U) (x : U) :
    ∃ (V : Opens Z.pts) (_ : g.pt x.val ∈ V) (i : preimage g.cont V ≤ U) (a b : Z.obj V),
      Y.res i s = g.app V a ∧ Y.res i t = g.app V b := by
  obtain ⟨V,hv,i,a,ha⟩ := d.lifts U s x
  obtain ⟨W,hw,j,b,hb⟩ := d.lifts U t x
  refine ⟨V ⊓ W,⟨hv,hw⟩,(preimage_le g.cont inf_le_left).trans i,Z.res inf_le_left a,
    Z.res inf_le_right b,?_,?_⟩
  · rw [←g.natural inf_le_left,←ha,Y.res_comp]
  · rw [←g.natural inf_le_right,←hb,Y.res_comp]

#print axioms exists_pull
#print axioms app_lift

end Over
end
end FrobBridge.Space
