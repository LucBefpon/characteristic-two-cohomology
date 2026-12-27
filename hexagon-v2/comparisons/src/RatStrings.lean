import RatBoundary
import CharTwo.BarYoneda

/-!
# Iterating connecting maps on the release's actual Yoneda strings

A string indexed by n has n+1 short exact sequences. The iteration
starts at the right endpoint in degree zero, with the rightmost short
exact sequence applied first. The same definition works for every
cohomological delta-functor.
-/

noncomputable section
namespace CharTwo.RatCoh.Strings
open AffineGroup Bar.Alternate Bar.FiniteGroup
open Bar
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
  [Module.Finite K A] {X Y : Yoneda.Obj G.Dual} {n : ℕ}

def bundle (X : Yoneda.Obj G.Dual) : Rep G where
  space := X.V
  scalar := X.scalars G
  rep := X.rational G

def identify (X : Yoneda.Obj G.Dual) : X.V ≃ₗ[G.Dual] (bundle G X).space where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := (X.rational_action G a x).symm

def morphism (f : Yoneda.Hom X Y) : Mor (bundle G X) (bundle G Y) :=
  (identify G Y).toLinearMap.comp (f.comp (identify G X).symm.toLinearMap)

theorem morphism_apply (f : Yoneda.Hom X Y) (x : X.V) :
    morphism G f (identify G X x) = identify G Y (f x) := rfl

def short (s : Yoneda.Short X Y) : Short (bundle G X) (bundle G s.M) (bundle G Y) where
  i := morphism G s.i
  p := morphism G s.p
  mono := s.inj
  epi := s.surj
  exact := by
    ext y
    exact SetLike.ext_iff.mp s.exact y

def iterate (D : Delta G) {X Y : Yoneda.Obj G.Dual} {n : ℕ} (e : Yoneda.Seq X Y n) :
    D.V 0 (bundle G Y) →ₗ[K] D.V (n+1) (bundle G X) :=
  Yoneda.Seq.rec (motive := fun U V i _ =>
    D.V 0 (bundle G V) →ₗ[K] D.V (i+1) (bundle G U))
    (fun s => D.conn 0 (short G s))
    (fun s _ ih => (D.conn _ (short G s)).comp ih) e

theorem iterate_natural {D T : Delta G} (u : D.Hom T) (e : Yoneda.Seq X Y n)
    (v : D.V 0 (bundle G Y)) :
    (u.part (n+1)).app (bundle G X) (iterate G D e v) =
      iterate G T e ((u.part 0).app _ v) := by
  induction e with
  | one s => exact u.comm 0 (short G s) v
  | @cons X W Y n s t ih =>
    exact (u.comm (n+1) (short G s) (iterate G D t v)).trans
      (congrArg (T.conn (n+1) (short G s)) (ih v))

def zeroCycle (X : Rep G) (v : fixed X) : (cochains X).Z 0 :=
  ⟨fixedMap (embed X) v, LinearMap.mem_ker.mpr (Subtype.ext ((resolve X).dj v.val))⟩

variable [CharP K 2]

def lift {X Y : Yoneda.Obj G.Dual} {n : ℕ} (e : Yoneda.Seq X Y n)
    (v : fixed (bundle G Y)) : (cochains (bundle G X)).Z (n+1) :=
  Yoneda.Seq.rec (motive := fun U V i _ =>
    fixed (bundle G V) → (cochains (bundle G U)).Z (i+1))
    (fun s z => (short G s).boundaryCycle (zeroCycle G _ z))
    (fun s _ ih z => (short G s).boundaryCycle (ih z)) e v

theorem lift_cls (e : Yoneda.Seq X Y n) (v : fixed (bundle G Y)) :
    (cochains (bundle G X)).cls (n+1) (lift G e v) =
      iterate G (derived G) e (degreeZero _ v) := by
  induction e with
  | one s => exact (short G s).boundary_cls (zeroCycle G _ v)
  | @cons X W Y n s t ih =>
    exact ((short G s).boundary_cls (lift G t v)).trans
      (congrArg ((derived G).conn (n+1) (short G s)) (ih v))

end CharTwo.RatCoh.Strings

#print axioms CharTwo.RatCoh.Strings.iterate_natural
#print axioms CharTwo.RatCoh.Strings.lift_cls
