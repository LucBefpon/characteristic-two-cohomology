import RatFunctor
import CharTwo.BarComoduleRestriction

/-!
# Restriction on the functorial coinduced resolutions

Given f : G → H and an intertwiner u : X|G → Y of arbitrary coefficients,
the comparison of coinduced terms is h ↦ u ∘ h ∘ f_*. The quotient
step is induced from this map. Every degree is determined without
choosing a lift from the restricted resolution.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar Bar.Alternate Bar.FiniteGroup AffineGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {H : AffineGroup K B} {f : G.Hom H}

/-- The underlying linear map and equivariance along the given group map. -/
structure Along (f : G.Hom H) (X : Rep H) (Y : Rep G) where
  map : X.space →ₗ[K] Y.space
  act : ∀ (a : G.Dual) x, map (f.dual a • x) = a • map x

namespace Along
variable {X X' : Rep H} {Y Y' : Rep G} [Module.Finite K A] [Module.Finite K B]

omit [Module.Finite K B] in
theorem equivariant (u : Along f X Y) : (pullRep f X.rep).Intertwines Y.rep u.map := by
  apply (Comodule.intertwines_iff _ _ _).mpr
  intro a x
  rw [pullRep_action]
  exact (u.act a x).symm

def ofIntertwiner (v : X.space →ₗ[K] Y.space)
    (hv : (pullRep f X.rep).Intertwines Y.rep v) : Along f X Y where
  map := v
  act a x := by
    have h := (Comodule.intertwines_iff _ _ _).mp hv a x
    rw [pullRep_action] at h
    exact h.symm

def unit (f : G.Hom H) : Along f (unitRep H) (unitRep G) where
  map := LinearMap.id (R := K) (M := K)
  act a x := by
    change (Bar.FiniteGroup.trivial H).action (f.dual a) x =
      (Bar.FiniteGroup.trivial G).action a x
    exact (ofModule_action H (f.dual a)
      (show Resolution.Ground (Dual.augmentation H) from x)).trans
      ((congrArg (fun c => c * (show K from x)) (f.dual_aug a)).trans
        (ofModule_action G a (show Resolution.Ground (Dual.augmentation G) from x)).symm)

variable (u : Along f X Y)

def inv : fixed X →ₗ[K] fixed Y :=
  (u.map.comp (fixed X).subtype).codRestrict _ fun x => by
    apply (fixed_iff _ _).mpr
    intro a
    change a • u.map x.val = Dual.augmentation G a • u.map x.val
    rw [← u.act, (fixed_iff X _).mp x.property, f.dual_aug, map_smul]

def onE (x : (E X).space) : (E Y).space :=
  Coind.ofLin (u.map.comp ((Coind.lin (show Coind K H.Dual X.space from x)).comp f.dual.toLinearMap))

theorem value_onE (x : (E X).space) (a : G.Dual) :
    value (u.onE x) a = u.map (value x (f.dual a)) := rfl

def coind : Along f (E X) (E Y) where
  map := {
    toFun := u.onE
    map_add' := fun x y => extE fun a => map_add u.map (value x (f.dual a)) (value y (f.dual a))
    map_smul' := fun c x => extE fun a => map_smul u.map c (value x (f.dual a)) }
  act a x := by
    apply extE
    intro b
    change value (u.onE (f.dual a • x)) b = value (a • u.onE x) b
    rw [value_smul, value_onE, value_onE, value_smul, map_mul]

theorem value_coind (x : (E X).space) (a : G.Dual) :
    value (u.coind.map x) a = u.map (value x (f.dual a)) := rfl

theorem coind_embed (x : X.space) : u.coind.map (embed X x) = embed Y (u.map x) :=
  extE fun a => u.act a x

def quotientMap : (shift X).space →ₗ[K] (shift Y).space :=
  descend ((project X).restrictScalars K) (project_epi X)
    (((project Y).restrictScalars K).comp u.coind.map) (by
      intro x hx
      obtain ⟨z, rfl⟩ := (project_ker x).mp hx
      exact (congrArg (project Y) (u.coind_embed z)).trans (project_embed _))

theorem quotient_project (x : (E X).space) :
    u.quotientMap (project X x) = project Y (u.coind.map x) :=
  descend_apply _ _ _ _ x

def shifted : Along f (shift X) (shift Y) where
  map := u.quotientMap
  act a x := by
    obtain ⟨z, rfl⟩ := project_epi X x
    rw [← map_smul, quotient_project, quotient_project, u.coind.act, map_smul]

theorem shifted_project (x : (E X).space) :
    u.shifted.map (project X x) = project Y (u.coind.map x) := u.quotient_project x

def atStage : (n : ℕ) → Along f (stage X n) (stage Y n)
  | 0 => u
  | n+1 => (atStage n).shifted

def term (n : ℕ) := (u.atStage n).coind

theorem term_embed (x : X.space) : (u.term 0).map (embed X x) = embed Y (u.map x) :=
  u.coind_embed x

theorem term_comm (n : ℕ) (x : (E (stage X n)).space) :
    step Y n ((u.term n).map x) = (u.term (n+1)).map (step X n x) :=
  (congrArg (embed (shift (stage Y n))) ((u.atStage n).shifted_project x).symm).trans
    ((u.atStage n).shifted.coind_embed (project _ x)).symm

def invMap : Cpx.Map (cochains X) (cochains Y) where
  f n := (u.term n).inv
  comm n x := Subtype.ext (u.term_comm n x.val)

end Along
end CharTwo.RatCoh
