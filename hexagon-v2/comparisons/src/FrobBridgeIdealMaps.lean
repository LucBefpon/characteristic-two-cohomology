import FrobBridgeIdeal

/-! Maps on vanishing ideal sheaves. This gives both the ideal square
across the immersion and its version for inclusions between supports. -/
namespace FrobBridge.Space
open CategoryTheory TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

variable {X Y : Space} {W : Set X.pts} {Z : Set Y.pts} (f : X ⟶ Y)
    (i : Set.MapsTo f.pt W Z)

include i in
theorem ideal_pull {U : Opens Y.pts} {s : Y.obj U} (h : s ∈ Y.ideal Z U) :
    f.app U s ∈ X.ideal W (preimage f.cont U) := by
  apply mem_ideal.mpr
  intro x hx
  have h' := mem_ideal.mp h ⟨f.pt x.val,x.property⟩ (i hx)
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at h' ⊢
  exact fun k => h' (f.localOnGerms U x.val x.property s k)

def pullIdeal : Y.idealModule Z ⟶ (push f).obj (X.idealModule W) where
  app U := {
    toFun s := ⟨f.app U s.val,ideal_pull f i s.property⟩
    map_add' s t := Subtype.ext (map_add (f.app U) s.val t.val)
    map_smul' r s := Subtype.ext (map_mul (f.app U) r s.val) }
  natural j s := Subtype.ext (f.natural j s.val)

theorem pullIdeal_natural :
    pullIdeal f i ≫ (push f).map (X.inclusion W) = Y.inclusion Z ≫ unit f := rfl

theorem along_ideal {σ : X.FromFrob} {ψ : Y.FromFrob} (h : Along f σ ψ)
    (hw : Stable σ W) (hz : Stable ψ Z) :
    onIdeal hz ≫ pullIdeal f i =
      (push Y.absolute).map (pullIdeal f i) ≫ (exchange f).hom.app (X.idealModule W) ≫
        (push f).map (onIdeal hw) :=
  Modules.ext fun U s => Subtype.ext ((along_iff _ _ _).mp h U s.val)

theorem ideal_retract {σ : X.FromFrob} (h : unit X.absolute ≫ σ = 𝟙 X.structureModule)
    (hw : Stable σ W) :
    pullIdeal X.absolute (W := W) (Z := W) (fun _ hx => hx) ≫ onIdeal hw =
      𝟙 (X.idealModule W) :=
  Modules.ext fun U s => Subtype.ext ((retract_iff _).mp h U s.val)

#print axioms ideal_pull
#print axioms pullIdeal_natural
#print axioms along_ideal
#print axioms ideal_retract

end
end FrobBridge.Space
