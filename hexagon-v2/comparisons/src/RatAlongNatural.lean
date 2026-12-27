import RatAlong
import RatUniversal

/-!
# Naturality and uniqueness of restriction

The whole family of maps with coefficient intertwiners is determined
by its effect on invariants and its compatibility with connecting maps.
No preservation of injectives under restriction is used.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {H : AffineGroup K B} {f : G.Hom H}

namespace Along
variable {X X' X'' : Rep H} {Y Y' Y'' : Rep G}
  {u : Along f X Y} {v : Along f X' Y'} {w : Along f X'' Y''}

def Square (u : Along f X Y) (v : Along f X' Y') (a : Mor X X') (b : Mor Y Y') : Prop :=
  ∀ x, v.map (a x) = b (u.map x)

variable [Module.Finite K A] [Module.Finite K B]
  {a : Mor X X'} {b : Mor Y Y'}

theorem Square.coind (e : Square u v a b) : Square u.coind v.coind (Emap a) (Emap b) := by
  intro x
  apply extE
  intro t
  rw [value_coind, value_Emap, value_Emap, value_coind, e _]

theorem Square.shifted (e : Square u v a b) :
    Square u.shifted v.shifted (shiftMap a) (shiftMap b) := by
  intro x
  obtain ⟨x, rfl⟩ := project_epi X x
  rw [shiftMap_project, shifted_project, shifted_project, shiftMap_project, e.coind _]

theorem Square.stage (e : Square u v a b) (n : ℕ) :
    Square (u.atStage n) (v.atStage n) (stageMap a n) (stageMap b n) := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih.shifted

theorem Square.onCochains (e : Square u v a b) (n : ℕ) (x : (cochains X).V n) :
    v.invMap.f n ((cochainMap a).f n x) = (cochainMap b).f n (u.invMap.f n x) :=
  Subtype.ext ((e.stage n).coind x.val)

def onDerived (u : Along f X Y) (n : ℕ) : (derived H).V n X →ₗ[K] (derived G).V n Y :=
  u.invMap.onH n

theorem onDerived_zero (u : Along f X Y) (x : fixed X) :
    u.onDerived 0 (degreeZero X x) = degreeZero Y (u.inv x) := by
  apply congrArg ((cochains Y).cls 0)
  exact Subtype.ext (Subtype.ext (u.coind_embed x.val))

theorem Square.onDerived (e : Square u v a b) (n : ℕ) (x : (derived H).V n X) :
    v.onDerived n ((derived H).map n a x) = (derived G).map n b (u.onDerived n x) := by
  obtain ⟨z, rfl⟩ := (cochains X).onto n x
  exact congrArg ((cochains Y').cls n)
    (show v.invMap.onZ n ((cochainMap a).onZ n z) = (cochainMap b).onZ n (u.invMap.onZ n z)
      from Subtype.ext (e.onCochains n z.val))

theorem onDerived_delta (s : Short X X' X'') (t : Short Y Y' Y'')
    (hi : Square u v s.i t.i) (hp : Square v w s.p t.p) (n : ℕ) (z : (derived H).V n X'') :
    u.onDerived (n+1) ((derived H).conn n s z) = (derived G).conn n t (w.onDerived n z) :=
  (cochainSES s).delta_natural (cochainSES t) u.invMap v.invMap w.invMap
    hi.onCochains hp.onCochains n z

/-- All choices of coefficient maps, including the identity of the
restricted coefficient object, are allowed. -/
def Compatible (f : G.Hom H)
    (r : ∀ n {X Y}, Along f X Y → ((derived H).V n X →ₗ[K] (derived G).V n Y)) : Prop :=
  (∀ {X Y} (u : Along f X Y) x, r 0 u (degreeZero X x) = degreeZero Y (u.inv x)) ∧
  ∀ n {X X' X'' Y Y' Y''} (s : Short X X' X'') (t : Short Y Y' Y'')
    (u : Along f X Y) (v : Along f X' Y') (w : Along f X'' Y''),
    Square u v s.i t.i → Square v w s.p t.p →
    ∀ z, r (n+1) u ((derived H).conn n s z) = (derived G).conn n t (r n w z)

theorem compatible (f : G.Hom H) : Compatible f (fun n _ _ u => u.onDerived n) :=
  ⟨fun u => u.onDerived_zero, fun n _ _ _ _ _ _ s t _ _ _ hi hp =>
    onDerived_delta s t hi hp n⟩

theorem unique (f : G.Hom H)
    (r : ∀ n {X Y}, Along f X Y → ((derived H).V n X →ₗ[K] (derived G).V n Y))
    (h : Compatible f r) (n : ℕ) {X : Rep H} {Y : Rep G} (u : Along f X Y) :
    r n u = u.onDerived n := by
  induction n generalizing X Y with
  | zero =>
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := (degreeZero X).surjective z
    exact (h.1 u x).trans (u.onDerived_zero x).symm
  | succ n ih =>
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := dimension_shift X n z
    have hi : Square u u.coind (standardShort X).i (standardShort Y).i := u.coind_embed
    have hp : Square u.coind u.shifted (standardShort X).p (standardShort Y).p :=
      u.shifted_project
    rw [h.2 n (standardShort X) (standardShort Y) u u.coind u.shifted hi hp x, ih,
      onDerived_delta _ _ hi hp n x]

theorem existsUnique (f : G.Hom H) :
    ∃! r : ∀ n {X Y}, Along f X Y → ((derived H).V n X →ₗ[K] (derived G).V n Y),
      Compatible f r := by
  refine ⟨fun n _ _ u => u.onDerived n, compatible f, ?_⟩
  intro r hr
  funext n X Y u
  exact unique f r hr n u

end Along
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.Along.existsUnique
#print axioms CharTwo.RatCoh.Along.onDerived_delta
