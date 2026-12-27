import RatAcyclic

/-!
# Cohomological delta-functors of rational modules

These are the vector-space formulas for the definitions in Stacks,
Homological Algebra, §12.12. The comparison uses all short exact sequences,
all morphisms of short exact sequences, and arbitrary target delta-functors.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

structure Delta (G : AffineGroup K A) where
  V : ℕ → Rep G → Type
  [group : ∀ n X, AddCommGroup (V n X)]
  [scalar : ∀ n X, Module K (V n X)]
  map : ∀ n {X Y}, Mor X Y → (V n X →ₗ[K] V n Y)
  map_id : ∀ n X, map n (LinearMap.id : Mor X X) = LinearMap.id
  map_comp : ∀ n {X Y Z} (g : Mor Y Z) (f : Mor X Y),
    map n (g.comp f) = (map n g).comp (map n f)
  map_add : ∀ n {X Y} (f g : Mor X Y), map n (f+g) = map n f + map n g
  conn : ∀ n {X Y Z}, Short X Y Z → (V n Z →ₗ[K] V (n+1) X)
  initial : ∀ {X Y Z} (s : Short X Y Z), Function.Injective (map 0 s.i)
  middle : ∀ n {X Y Z} (s : Short X Y Z) (y : V n Y),
    map n s.p y = 0 ↔ ∃ x, map n s.i x = y
  right : ∀ n {X Y Z} (s : Short X Y Z) (z : V n Z),
    conn n s z = 0 ↔ ∃ y, map n s.p y = z
  left : ∀ n {X Y Z} (s : Short X Y Z) (x : V (n+1) X),
    map (n+1) s.i x = 0 ↔ ∃ z, conn n s z = x
  natural : ∀ n {X Y Z X' Y' Z'} (s : Short X Y Z) (t : Short X' Y' Z')
    (a : Mor X X') (b : Mor Y Y') (c : Mor Z Z'),
    b.comp s.i = t.i.comp a → c.comp s.p = t.p.comp b →
    ∀ z, map (n+1) a (conn n s z) = conn n t (map n c z)

attribute [instance] Delta.group Delta.scalar

namespace Delta
variable (D T : Delta G)

structure NatAt (n : ℕ) where
  app : ∀ X, D.V n X →ₗ[K] T.V n X
  natural : ∀ {X Y} (f : Mor X Y) (x : D.V n X),
    app Y (D.map n f x) = T.map n f (app X x)

structure Hom where
  part : ∀ n, D.NatAt T n
  comm : ∀ n {X Y Z} (s : Short X Y Z) z,
    (part (n+1)).app X (D.conn n s z) = T.conn n s ((part n).app Z z)

def Universal : Prop :=
  ∀ (F : Delta G) (t : D.NatAt F 0), ∃! u : D.Hom F, u.part 0 = t

theorem natAt_ext {n : ℕ} {a b : D.NatAt T n}
    (e : ∀ X x, a.app X x = b.app X x) : a = b := by
  have h : a.app = b.app := funext fun X => LinearMap.ext (e X)
  cases a
  cases b
  congr

theorem hom_ext {a b : D.Hom T} (e : ∀ n, a.part n = b.part n) : a = b := by
  have h : a.part = b.part := funext e
  cases a
  cases b
  congr

end Delta

variable [Module.Finite K A]
  {X Y Z X' Y' Z' : Rep G}

/-- Rational fixed-vector cohomology for all coefficients. -/
def derived (G : AffineGroup K A) : Delta G where
  V n X := (cochains X).H n
  map n _ _ f := (cochainMap f).onH n
  map_id n X := Cpx.Map.onH_id _ (cochainMap_id X) n
  map_comp n _ _ _ g f := Cpx.Map.onH_comp _ _ _ (cochainMap_comp g f) n
  map_add n _ _ f g := Cpx.Map.onH_add _ _ _ (cochainMap_add f g) n
  conn n _ _ _ s := (cochainSES s).delta n
  initial s := (cochainSES s).mono_zero
  middle n _ _ _ s := (cochainSES s).exact_mid n
  right n _ _ _ s := (cochainSES s).exact_right n
  left n _ _ _ s := (cochainSES s).exact_left n
  natural n _ _ _ _ _ _ s t a b c hi hp :=
    (cochainSES s).delta_natural (cochainSES t) (cochainMap a) (cochainMap b) (cochainMap c)
      (fun m x => (cochainMap_comp b s.i m x).symm.trans
        ((congrArg (fun u => (cochainMap u).f m x) hi).trans (cochainMap_comp t.i a m x)))
      (fun m y => (cochainMap_comp c s.p m y).symm.trans
        ((congrArg (fun u => (cochainMap u).f m y) hp).trans (cochainMap_comp t.p b m y))) n

def degreeZero (X : Rep G) : fixed X ≃ₗ[K] (derived G).V 0 X := (resolve X).degreeZero

theorem degreeZero_natural (f : Mor X Y) (x : fixed X) :
    (derived G).map 0 f (degreeZero X x) = degreeZero Y (fixedMap f x) := zero_natural f x

theorem derived_acyclic (X : Rep G) (h : IsInjective G X.rep) (n : ℕ)
    (x : (derived G).V (n+1) X) : x = 0 := (resolve X).acyclic h n x

theorem dimension_shift (X : Rep G) (n : ℕ) :
    Function.Surjective ((derived G).conn n (standardShort X)) :=
  fun x => ((derived G).left n (standardShort X) x).mp (efface X n x)

end CharTwo.RatCoh
