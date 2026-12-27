import FrobBridgeLiftSections
import FrobBridgeStalk

/-! Factorization in the locally ringed category. -/
namespace FrobBridge.Space
open CategoryTheory TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

variable {X Y Z : Space} {f : X ⟶ Z} {g : Y ⟶ Z}

theorem ext_res {a b : X ⟶ Y} (e : a.pt = b.pt)
    (h : ∀ U (i : preimage b.cont U ≤ preimage a.cont U) (s : Y.obj U),
      X.res i (a.app U s) = b.app U s) : a = b := by
  cases a
  cases b
  cases e
  apply hom_ext
  · rfl
  apply heq_of_eq
  funext U
  apply RingHom.ext
  intro s
  exact (X.res_id _ _).symm.trans (h U le_rfl s)

namespace Over
variable (d : Over f g) {U W : Opens Y.pts}

theorem test (s t : Y.obj U) {b c : X.obj (preimage d.cont U)}
    (h : ∀ (V : Opens Z.pts) (i : preimage g.cont V ≤ U) (r q : Z.obj V),
      Y.res i s = g.app V r → Y.res i t = g.app V q → X.res (d.sub i) b = X.res (d.sub i) c) :
    b = c := by
  apply Modules.local_ext X.structureModule (U := preimage d.cont U)
  intro x
  obtain ⟨V,hv,i,r,q,hr,hq⟩ := d.pair s t ⟨d.pt x.val,x.property⟩
  exact ⟨preimage f.cont V,show f.pt x.val ∈ V from (d.comm x.val) ▸ hv,
    d.sub i,h V i r q hr hq⟩

def ringMap (U : Opens Y.pts) : Y.obj U →+* X.obj (preimage d.cont U) where
  toFun := d.app U
  map_zero' := by
    apply d.test (0 : Y.obj U) 0
    intro V i _ _ _ _
    rw [d.app_lift _ i 0 (by rw [map_zero,map_zero]),map_zero,map_zero]
  map_one' := by
    apply d.test (1 : Y.obj U) 1
    intro V i _ _ _ _
    rw [d.app_lift _ i 1 (by rw [map_one,map_one]),map_one,map_one]
  map_add' s t := by
    apply d.test s t
    intro V i r q hr hq
    rw [d.app_lift _ i (r+q) (by rw [map_add,hr,hq,map_add]),
      map_add,map_add,d.app_lift s i r hr,d.app_lift t i q hq]
  map_mul' s t := by
    apply d.test s t
    intro V i r q hr hq
    rw [d.app_lift _ i (r*q) (by rw [map_mul,hr,hq,map_mul]),
      map_mul,map_mul,d.app_lift s i r hr,d.app_lift t i q hq]

theorem natural (j : W ≤ U) (s : Y.obj U) :
    X.res (preimage_le d.cont j) (d.app U s) = d.app W (Y.res j s) := by
  apply d.test (Y.res j s) (Y.res j s)
  intro V i r _ hr _
  rw [X.res_comp,d.app_lift (Y.res j s) i r hr]
  exact d.app_lift s (i.trans j) r ((Y.res_comp j i s).symm.trans hr)

theorem local_germ (x : X.pts) (hx : d.pt x ∈ U) (s : Y.obj U)
    (hu : IsUnit (X.germ (U := preimage d.cont U) (x := x) hx (d.app U s))) :
    IsUnit (Y.germ hx s) := by
  obtain ⟨V,hv,i,r,hr⟩ := d.lifts U s ⟨d.pt x,hx⟩
  have k : f.pt x ∈ V := (d.comm x) ▸ hv
  have hu' : IsUnit (X.germ (U := preimage f.cont V) (x := x) k (f.app V r)) := by
    rw [←d.app_lift s i r hr]
    exact (X.germ_res (d.sub i) (x := x) k (d.app U s)).symm ▸ hu
  have ha : IsUnit (Z.germ (x := g.pt (d.pt x)) (U := V) hv r) := by
    have hb := f.localOnGerms V x k r hu'
    have transfer {a b : Z.pts} (e : a = b) (j : a ∈ V) (l : b ∈ V) :
        IsUnit (Z.germ l r) → IsUnit (Z.germ j r) := by
      subst b
      exact id
    exact transfer (d.comm x) hv k hb
  have ht := ha.map (stalkMap g (d.pt x))
  erw [stalkMap_germ,←hr,Y.germ_res] at ht
  exact ht

def hom : X ⟶ Y where
  pt := d.pt
  cont := d.cont
  app := d.ringMap
  natural i s := d.natural i s
  localOnGerms _ x h s := d.local_germ x h s

theorem triangle : d.hom ≫ g = f := by
  apply ext_res (funext d.comm)
  intro V i s
  exact d.app_lift (g.app V s) le_rfl s (Y.res_id _ _)

#print axioms ringMap
#print axioms local_germ
#print axioms triangle

end Over
end
end FrobBridge.Space
