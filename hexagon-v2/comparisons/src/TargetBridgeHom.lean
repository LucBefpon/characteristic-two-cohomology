import TargetBridgeSpace
import Char2AtlasRingedMap

/-! A morphism may be given on stalks. Regularity asks precisely that the
images of sections be sections. We construct its actual sheaf pullback. -/
namespace TargetBridge.LRS
open TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

variable {K Y Z W : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W]

structure Hom (S : LRS K Z) (P : LRS K Y) where
  pt : Z → Y
  cont : Continuous pt
  map : ∀ z, P.stalk (pt z) →ₐ[K] S.stalk z
  loc : ∀ z, IsLocalHom (map z)
  regular : ∀ (U : Opens Y) (s : P.obj U), ∃ t : S.obj (preimage cont U),
    ∀ z : Z, ∀ h : pt z ∈ U, S.germ (U := preimage cont U) (y := z) h t = map z (P.germ h s)

namespace Hom
variable {P : LRS K Y} {S : LRS K Z} {T : LRS K W} (f : Hom S P) {U V : Opens Y}

def pull (U : Opens Y) : P.obj U →ₐ[K] S.obj (preimage f.cont U) where
  toFun s := (f.regular U s).choose
  map_zero' := by
    apply S.ext
    intro z h
    rw [(f.regular U 0).choose_spec z h, map_zero, map_zero, map_zero]
  map_one' := by
    apply S.ext
    intro z h
    rw [(f.regular U 1).choose_spec z h, map_one, map_one, map_one]
  map_add' := by
    intro s t
    apply S.ext
    intro z h
    rw [(f.regular U (s+t)).choose_spec z h, map_add, map_add, map_add,
      (f.regular U s).choose_spec z h, (f.regular U t).choose_spec z h]
  map_mul' := by
    intro s t
    apply S.ext
    intro z h
    rw [(f.regular U (s*t)).choose_spec z h, map_mul, map_mul, map_mul,
      (f.regular U s).choose_spec z h, (f.regular U t).choose_spec z h]
  commutes' := by
    intro k
    apply S.ext
    intro z h
    rw [(f.regular U _).choose_spec z h, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]

theorem pull_germ (z : Z) (h : f.pt z ∈ U) (s : P.obj U) :
    S.germ (U := preimage f.cont U) (y := z) h (f.pull U s) = f.map z (P.germ h s) :=
  (f.regular U s).choose_spec z h

theorem natural (i : V ≤ U) (s : P.obj U) :
    S.res (preimage_le f.cont i) (f.pull U s) = f.pull V (P.res i s) := by
  apply S.ext
  intro z h
  exact (S.germ_res _ h _).trans ((f.pull_germ z (i h) s).trans
    ((f.pull_germ z h (P.res i s)).trans (congrArg (f.map z) (P.germ_res i h s))).symm)

def ident (P : LRS K Y) : Hom P P where
  pt := fun y => y
  cont := continuous_id
  map y := AlgHom.id K (P.stalk y)
  loc _ := ⟨fun _ h => h⟩
  regular _ s := ⟨s, fun _ _ => rfl⟩

def comp (k : Hom T S) : Hom T P where
  pt w := f.pt (k.pt w)
  cont := f.cont.comp k.cont
  map w := (k.map w).comp (f.map (k.pt w))
  loc w := ⟨fun _ h => (f.loc _).map_nonunit _ ((k.loc w).map_nonunit _ h)⟩
  regular U s := by
    refine ⟨k.pull _ (f.pull U s), fun w h => ?_⟩
    exact (k.pull_germ w h _).trans (congrArg (k.map w) (f.pull_germ _ h s))

theorem ext {f k : Hom S P} (h : f.pt = k.pt)
    (e : ∀ z : Z, ∀ U : Opens Y, ∀ (hf : f.pt z ∈ U) (hk : k.pt z ∈ U) (s : P.obj U),
      f.map z (P.germ hf s) = k.map z (P.germ hk s)) : f = k := by
  obtain ⟨p, hp, a, ha, ra⟩ := f
  obtain ⟨q, hq, b, hb, rb⟩ := k
  change p = q at h
  subst q
  have ab : a = b := by
    funext z
    apply AlgHom.ext
    intro x
    obtain ⟨U, m, s, rfl⟩ := P.rep (p z) x
    exact e z U m m s
  subst b
  rfl

theorem of_eq {f k : Hom S P} (e : f = k) (z : Z) (hf : f.pt z ∈ U) (hk : k.pt z ∈ U)
    (s : P.obj U) : f.map z (P.germ hf s) = k.map z (P.germ hk s) := by subst k; rfl

theorem unit (z : Z) (a : P.stalk (f.pt z)) : IsUnit (f.map z a) ↔ IsUnit a :=
  ⟨(f.loc z).map_nonunit _, fun h => h.map _⟩

#print axioms pull
#print axioms natural
#print axioms comp
#print axioms ext

end Hom
end
end TargetBridge.LRS
