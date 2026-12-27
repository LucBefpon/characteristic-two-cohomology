import FrobBridgeSpace

/-! Locality in this category really is locality of the induced maps
of stalks. The proof uses representatives and equality near a point. -/
namespace FrobBridge.Space
open CategoryTheory TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

variable {X Y Z : Space} (f : X ⟶ Y) (x : X.pts)

theorem map_same_germ {U V : Opens Y.pts} (h : f.pt x ∈ U) (k : f.pt x ∈ V)
    (s : Y.obj U) (t : Y.obj V) (e : Y.germ h s = Y.germ k t) :
    X.germ (U := preimage f.cont U) (x := x) h (f.app U s) =
      X.germ (U := preimage f.cont V) (x := x) k (f.app V t) := by
  obtain ⟨W,hw,i,j,he⟩ := Y.eq_germ h k s t e
  rw [←X.germ_res (preimage_le f.cont i) (x := x) hw,
    ←X.germ_res (preimage_le f.cont j) (x := x) hw,f.natural i,f.natural j,he]

theorem stalk_exists :
    ∃! u : Y.stalk (f.pt x) →+* X.stalk x, ∀ (U : Opens Y.pts) (h : f.pt x ∈ U) (s : Y.obj U),
      u (Y.germ h s) = X.germ (U := preimage f.cont U) (x := x) h (f.app U s) := by
  choose W hw t ht using Y.rep (f.pt x)
  let v := fun a => X.germ (U := preimage f.cont (W a)) (x := x) (hw a) (f.app (W a) (t a))
  have hv (U : Opens Y.pts) (h : f.pt x ∈ U) (s : Y.obj U) :
      v (Y.germ h s) = X.germ (U := preimage f.cont U) (x := x) h (f.app U s) :=
    map_same_germ f x _ _ _ _ (ht _)
  have pair (a b : Y.stalk (f.pt x)) :
      ∃ (U : Opens Y.pts) (h : f.pt x ∈ U) (s t : Y.obj U),
        Y.germ h s = a ∧ Y.germ h t = b :=
    ⟨W a ⊓ W b,⟨hw a,hw b⟩,Y.res inf_le_left (t a),Y.res inf_le_right (t b),
      (Y.germ_res _ _ _).trans (ht a),(Y.germ_res _ _ _).trans (ht b)⟩
  let u : Y.stalk (f.pt x) →+* X.stalk x := {
    toFun := v
    map_zero' := by simpa only [map_zero] using hv ⊤ trivial 0
    map_one' := by simpa only [map_one] using hv ⊤ trivial 1
    map_add' := by
      intro a b
      obtain ⟨U,h,s,t,rfl,rfl⟩ := pair a b
      rw [← map_add,hv,map_add,map_add,hv,hv]
    map_mul' := by
      intro a b
      obtain ⟨U,h,s,t,rfl,rfl⟩ := pair a b
      rw [← map_mul,hv,map_mul,map_mul,hv,hv] }
  refine ⟨u,hv,fun l hl => RingHom.ext fun a => ?_⟩
  exact (congrArg l (ht a).symm).trans (hl _ _ _)

def stalkMap : Y.stalk (f.pt x) →+* X.stalk x := (stalk_exists f x).exists.choose

theorem stalkMap_germ {U : Opens Y.pts} (h : f.pt x ∈ U) (s : Y.obj U) :
    stalkMap f x (Y.germ h s) =
      X.germ (U := preimage f.cont U) (x := x) h (f.app U s) :=
  (stalk_exists f x).exists.choose_spec U h s

theorem stalkMap_local : IsLocalHom (stalkMap f x) := by
  constructor
  intro a ha
  obtain ⟨U,h,s,rfl⟩ := Y.rep (f.pt x) a
  rw [stalkMap_germ] at ha
  exact f.localOnGerms U x h s ha

theorem stalkMap_comp (g : Y ⟶ Z) :
    stalkMap (f ≫ g) x = (stalkMap f x).comp (stalkMap g (f.pt x)) :=
  (stalk_exists (f ≫ g) x).unique (stalk_exists _ _).exists.choose_spec
    (fun U h s => (congrArg (stalkMap f x) (stalkMap_germ g _ h s)).trans
      (stalkMap_germ f x (U := preimage g.cont U) h (g.app U s)))

theorem absolute_stalk (a : X.stalk x) : stalkMap X.absolute x a = a ^ 2 := by
  obtain ⟨U,h,s,rfl⟩ := X.rep x a
  exact (stalkMap_germ X.absolute x (U := U) h s).trans (absolute_germ X h s)

#print axioms stalk_exists
#print axioms stalkMap_germ
#print axioms stalkMap_local
#print axioms stalkMap_comp
#print axioms absolute_stalk

end
end FrobBridge.Space
