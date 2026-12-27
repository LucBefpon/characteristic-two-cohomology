import FrobBridgeSpace

/-! Module sheaves, with all-open descent and actual linear maps.
Direct image along a morphism uses restriction of scalars along its
structure map on each open. -/
namespace FrobBridge.Space
open CategoryTheory TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

structure Modules (X : Space) where
  obj : Opens X.pts → Type
  [group : ∀ U, AddCommGroup (obj U)]
  [mod : ∀ U, Module (X.obj U) (obj U)]
  res : ∀ {U V}, V ≤ U → obj U →+ obj V
  res_id : ∀ U (s : obj U), res le_rfl s = s
  res_comp : ∀ {U V W} (i : V ≤ U) (j : W ≤ V) (s : obj U),
    res j (res i s) = res (j.trans i) s
  res_smul : ∀ {U V} (i : V ≤ U) (r : X.obj U) (s : obj U),
    res i (r • s) = X.res i r • res i s
  glue : ∀ {U : Opens X.pts} {ι : Type} (W : ι → Opens X.pts) (i : ∀ a, W a ≤ U),
    (∀ x : U, ∃ a, x.val ∈ W a) → ∀ s : ∀ a, obj (W a),
    (∀ a b, res (inf_le_left : W a ⊓ W b ≤ W a) (s a) = res inf_le_right (s b)) →
      ∃! t : obj U, ∀ a, res (i a) t = s a

attribute [instance] Modules.group Modules.mod

variable {X Y Z : Space}

namespace Modules

structure Hom (M N : Modules X) where
  app : ∀ U, M.obj U →ₗ[X.obj U] N.obj U
  natural : ∀ {U V} (i : V ≤ U) (s : M.obj U), N.res i (app U s) = app V (M.res i s)

instance : Category.{0} (Modules X) where
  Hom := Hom
  id _ := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨fun U => (g.app U).comp (f.app U), fun i s =>
    (g.natural i _).trans (congrArg (g.app _) (f.natural i s))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem ext {M N : Modules X} {f g : M ⟶ N} (h : ∀ U (s : M.obj U), f.app U s = g.app U s) :
    f = g := by
  have e : f.app = g.app := funext fun U => LinearMap.ext (h U)
  cases f
  cases g
  congr

theorem local_ext (M : Modules X) {U : Opens X.pts} {s t : M.obj U}
    (h : ∀ x : U, ∃ (V : Opens X.pts) (_ : x.val ∈ V) (i : V ≤ U), M.res i s = M.res i t) :
    s = t := by
  choose V hv i he using h
  have ha (a b : U) : M.res (inf_le_left : V a ⊓ V b ≤ V a) (M.res (i a) s) =
      M.res inf_le_right (M.res (i b) s) := by rw [M.res_comp, M.res_comp]
  exact (M.glue V i (fun x => ⟨x,hv x⟩) _ ha).unique (fun _ => rfl) (fun x => (he x).symm)

end Modules

def structureModule (X : Space) : Modules X where
  obj := X.obj
  group _ := inferInstance
  mod _ := inferInstance
  res i := (X.res i).toAddMonoidHom
  res_id := X.res_id
  res_comp := X.res_comp
  res_smul i r s := map_mul (X.res i) r s
  glue W i h := X.glue W i h

def directImage (f : X ⟶ Y) (M : Modules X) : Modules Y where
  obj U := M.obj (preimage f.cont U)
  group _ := inferInstance
  mod U := Module.compHom _ (f.app U)
  res i := M.res (preimage_le f.cont i)
  res_id _ := M.res_id _
  res_comp _ _ := M.res_comp _ _
  res_smul := by
    intro U V i r s
    change M.res (preimage_le f.cont i) (f.app U r • s) =
      f.app V (Y.res i r) • M.res (preimage_le f.cont i) s
    rw [M.res_smul, f.natural]
  glue W i h := M.glue (fun a => preimage f.cont (W a)) (fun a => preimage_le f.cont (i a))
    (fun x => h ⟨f.pt x.val, x.property⟩)

def pushMap (f : X ⟶ Y) {M N : Modules X} (l : M ⟶ N) : directImage f M ⟶ directImage f N where
  app U := {
    toAddHom := (l.app (preimage f.cont U)).toAddHom
    map_smul' r s := map_smul (l.app (preimage f.cont U)) (f.app U r)
      (show M.obj (preimage f.cont U) from s) }
  natural i s := l.natural (preimage_le f.cont i) s

def push (f : X ⟶ Y) : Modules X ⥤ Modules Y where
  obj := directImage f
  map := pushMap f
  map_id _ := rfl
  map_comp _ _ := rfl

def unit (f : X ⟶ Y) : Y.structureModule ⟶ (push f).obj X.structureModule where
  app U := {
    toAddHom := (f.app U).toAddMonoidHom.toAddHom
    map_smul' r s := map_mul (f.app U) r s }
  natural i s := f.natural i s

theorem push_smul (f : X ⟶ Y) (M : Modules X) (U : Opens Y.pts) (r : Y.obj U)
    (s : ((push f).obj M).obj U) :
    r • s = f.app U r • (show M.obj (preimage f.cont U) from s) := rfl

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) = push f ⋙ push g := rfl

#print axioms push
#print axioms push_smul
#print axioms push_comp
#print axioms unit

end
end FrobBridge.Space
