import Char2AtlasRingedMap

/-!
The underlying locally ringed category in characteristic two.  The atlas
uses K-algebra maps.  Absolute Frobenius instead acts on the underlying
commutative rings.  The representation and equality axioms for germs give
the usual stalks.  Allow the zero ring of sections on the empty open.
-/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

structure Space where
  pts : Type
  [top : TopologicalSpace pts]
  obj : Opens pts → Type
  [ring : ∀ U, CommRing (obj U)]
  res : ∀ {U V}, V ≤ U → obj U →+* obj V
  res_id : ∀ U (s : obj U), res le_rfl s = s
  res_comp : ∀ {U V W} (i : V ≤ U) (j : W ≤ V) (s : obj U),
    res j (res i s) = res (j.trans i) s
  glue : ∀ {U : Opens pts} {ι : Type} (W : ι → Opens pts) (i : ∀ a, W a ≤ U),
    (∀ x : U, ∃ a, x.val ∈ W a) → ∀ s : ∀ a, obj (W a),
    (∀ a b, res (inf_le_left : W a ⊓ W b ≤ W a) (s a) = res inf_le_right (s b)) →
      ∃! t : obj U, ∀ a, res (i a) t = s a
  two : ∀ U, (2 : obj U) = 0
  stalk : pts → Type
  [stalkRing : ∀ x, CommRing (stalk x)]
  [isLocal : ∀ x, IsLocalRing (stalk x)]
  germ : ∀ {U : Opens pts} {x : pts}, x ∈ U → obj U →+* stalk x
  germ_res : ∀ {U V : Opens pts} (i : V ≤ U) {x : pts} (hx : x ∈ V) (s : obj U),
    germ hx (res i s) = germ (i hx) s
  rep : ∀ x (a : stalk x), ∃ (U : Opens pts) (h : x ∈ U) (s : obj U), germ h s = a
  eq_germ : ∀ {U V : Opens pts} {x : pts} (h : x ∈ U) (k : x ∈ V) (s : obj U) (t : obj V),
    germ h s = germ k t → ∃ (W : Opens pts) (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V),
      res i s = res j t

attribute [instance] Space.top Space.ring Space.stalkRing Space.isLocal

namespace Space

structure Hom (X Y : Space) where
  pt : X.pts → Y.pts
  cont : Continuous pt
  app : ∀ U : Opens Y.pts, Y.obj U →+* X.obj (preimage cont U)
  natural : ∀ {U V} (i : V ≤ U) (s : Y.obj U),
    X.res (preimage_le cont i) (app U s) = app V (Y.res i s)
  localOnGerms : ∀ (U : Opens Y.pts) (x : X.pts) (h : pt x ∈ U) (s : Y.obj U),
    IsUnit (X.germ (U := preimage cont U) (x := x) h (app U s)) → IsUnit (Y.germ h s)

def ident (X : Space) : Hom X X where
  pt := id
  cont := continuous_id
  app U := RingHom.id (X.obj U)
  natural _ _ := rfl
  localOnGerms _ _ _ _ h := h

variable {X Y Z : Space}

def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  pt := g.pt ∘ f.pt
  cont := g.cont.comp f.cont
  app U := (f.app (preimage g.cont U)).comp (g.app U)
  natural i s := (f.natural (preimage_le g.cont i) (g.app _ s)).trans
    (congrArg (f.app _) (g.natural i s))
  localOnGerms U x h s k :=
    g.localOnGerms U (f.pt x) h s (f.localOnGerms _ x h _ k)

instance : Category.{0} Space where
  Hom := Hom
  id := ident
  comp := comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem hom_ext {f g : X ⟶ Y} (h : f.pt = g.pt) (e : HEq f.app g.app) : f = g := by
  cases f
  cases g
  cases h
  cases e
  rfl

/-- Every local section has the indicated square in the structure sheaf. -/
def square (X : Space) (U : Opens X.pts) : X.obj U →+* X.obj U where
  toFun s := s ^ 2
  map_zero' := zero_pow (by decide)
  map_one' := one_pow _
  map_add' s t := by rw [add_sq, X.two, zero_mul, zero_mul, add_zero]
  map_mul' s t := mul_pow s t 2

def absolute (X : Space) : X ⟶ X where
  pt := id
  cont := continuous_id
  app := X.square
  natural _ s := map_pow _ s 2
  localOnGerms U x h s hs := by
    change IsUnit (X.germ (x := x) (U := U) h (s ^ 2)) at hs
    rw [map_pow, isUnit_pow_iff (by decide : 2 ≠ 0)] at hs
    exact hs

theorem absolute_germ (X : Space) {U : Opens X.pts} {x : X.pts} (hx : x ∈ U) (s : X.obj U) :
    X.germ hx (X.absolute.app U s) = X.germ hx s ^ 2 := map_pow _ s 2

theorem absolute_natural (f : X ⟶ Y) : X.absolute ≫ f = f ≫ Y.absolute := by
  have he : (fun U => (X.square (preimage f.cont U)).comp (f.app U)) =
      (fun U => (f.app U).comp (Y.square U)) :=
    funext fun U => RingHom.ext fun s => (map_pow (f.app U) s 2).symm
  exact hom_ext rfl (heq_of_eq he)

#print axioms absolute_germ
#print axioms absolute_natural

end Space
end
end FrobBridge
