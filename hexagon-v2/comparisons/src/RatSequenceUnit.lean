import RatWindows
import RatBridge

/-!
# The actual Yoneda cocycle obtained by connecting the identity of k

We distinguish the scalar structure pulled back along k → D on an
abstract D-module from the ground module with its original scalar
structure. The two endpoint identifications are the identity on vectors.
-/

noncomputable section
namespace CharTwo.RatCoh.Strings
open AffineGroup Bar Bar.Alternate Bar.FiniteGroup Bar.Resolution
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower dualFinite
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
  [Module.Finite K A] {n : ℕ}
local notation "ε" => Dual.augmentation G

def original : (Yoneda.unitObj ε).V ≃ₗ[G.Dual] (unitRep G).space where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := (ofModule_action G a (show Ground ε from x)).symm

def endpoint : (bundle G (Yoneda.unitObj ε)).space ≃ₗ[G.Dual] (unitRep G).space :=
  (identify G _).symm.trans (original G)

def back : Mor (bundle G (Yoneda.unitObj ε)) (unitRep G) := (endpoint G).toLinearMap

def seed : fixed (bundle G (Yoneda.unitObj ε)) :=
  fixedMap (X := unitRep G) (Y := bundle G (Yoneda.unitObj ε))
    (endpoint G).symm.toLinearMap ⟨generator ε, unit_fixed G _⟩

theorem back_seed : back G (seed G).val = generator ε := rfl

/-- Apply the successive connecting morphisms to the identity of k. -/
def value {D : Delta G} (d : D.AtZero) (e : Yoneda.Self ε n) :
    D.V (n+1) (unitRep G) :=
  D.map (n+1) (back G) (iterate G D e (d.equiv _ (seed G)))

theorem value_natural {D T : Delta G} (d : D.AtZero) (t : T.AtZero)
    (hd : D.Universal) (ht : T.Universal) (e : Yoneda.Self ε n) :
    d.equivAt t hd ht (n+1) (unitRep G) (value G d e) = value G t e := by
  rw [value, d.equivAt_natural, value]
  apply congrArg (T.map _ _)
  exact (iterate_natural G (d.comparison t hd) e (d.equiv _ (seed G))).trans
    (congrArg (iterate G T e) (d.comparison_fixed t hd _ (seed G)))

variable [CharP K 2]

def representative (e : Yoneda.Self ε n) : (cochains (unitRep G)).Z (n+1) :=
  (cochainMap (back G)).onZ _ (lift G e (seed G))

theorem representative_cls (e : Yoneda.Self ε n) :
    (cochains (unitRep G)).cls (n+1) (representative G e) = value G (Delta.invZero G) e :=
  congrArg ((derived G).map _ (back G)) (lift_cls G e (seed G))

def windowMap (a : (trivialResolution G).model.Comparison (standard (Dual.augmentation G)))
    (i : ℕ) : (Term (bundle G (Yoneda.unitObj ε)) i).space →ₗ[G.Dual] I ε := by
  let f : Mor (Term (bundle G (Yoneda.unitObj ε)) i) ((trivialResolution G).obj i) :=
    onTerm (back G) i
  let g : ((trivialResolution G).obj i).space →ₗ[G.Dual] (trivialResolution G).model.space :=
    (trivialResolution G).terms.incl i
  exact a.map.comp (g.comp f)

def window (u : (trivialResolution G).model.Comparison (standard (Dual.augmentation G))) :
    Window G (Yoneda.unitObj ε) 0 where
  f := windowMap G u
  atTerm i x := by
    rw [Nat.zero_add]
    exact u.degree i _ ((trivialResolution G).terms.incl_mem i _)
  comm i x := (u.chain _).trans (congrArg u.map
    (((trivialResolution G).model_d i (onTerm (back G) i x)).trans
      (congrArg ((trivialResolution G).terms.incl (i+1)) (step_natural (back G) i x))))

theorem window_initial (u : (trivialResolution G).model.Comparison (standard (Dual.augmentation G))) : (window G u).initial = Yoneda.unitMap ε := by
  apply LinearMap.ext
  intro x
  exact (congrArg (fun m => u.map ((trivialResolution G).terms.incl 0 m))
    (embed_natural (back G) (identify G (Yoneda.unitObj ε) x))).trans (u.start x)

theorem checked (u : (trivialResolution G).model.Comparison (standard (Dual.augmentation G)))
    (e : Yoneda.Self ε n) :
    ∃ z : Yoneda.Cycle ε, (Yoneda.Extension.positive e).Checks z ∧
      u.map ((trivialResolution G).inclusion (n+1) (representative G e).val.val) =
        Yoneda.into ε z (generator ε) := by
  obtain ⟨v, hv, h⟩ := (window G u).diagram e
  rw [window_initial] at hv
  obtain ⟨z, _, hz⟩ := Yoneda.of_cocycle ε hv.right
  subst v
  exact ⟨z, hv, (h (seed G)).symm⟩

end CharTwo.RatCoh.Strings

#print axioms CharTwo.RatCoh.Strings.value_natural
#print axioms CharTwo.RatCoh.Strings.checked
