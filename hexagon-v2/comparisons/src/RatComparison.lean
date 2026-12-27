import RatUniversal

/-!
# Canonical comparison with any universal derived-invariants convention

The proof uses only naturality, the connecting maps and universality.
Existence of a universal extension was proved independently in RatUniversal.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

namespace Delta
variable {D T U : Delta G}

def identity (D : Delta G) : D.Hom D where
  part _ := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  comm _ _ _ _ _ _ := rfl

def Hom.comp (b : T.Hom U) (a : D.Hom T) : D.Hom U where
  part n := {
    app X := ((b.part n).app X).comp ((a.part n).app X)
    natural := by
      intro X Y f x
      rw [LinearMap.comp_apply, (a.part n).natural, (b.part n).natural, LinearMap.comp_apply] }
  comm := by
    intro n X Y Z s z
    change (b.part (n+1)).app X ((a.part (n+1)).app X _) =
      U.conn n s ((b.part n).app Z ((a.part n).app Z z))
    rw [a.comm, b.comm]

theorem Universal.ext (h : D.Universal) {u v : D.Hom T} (e : u.part 0 = v.part 0) :
    u = v := (h T (v.part 0)).unique e rfl

/-- Any candidate degree-zero identification must commute with every
coefficient morphism. -/
structure AtZero (D : Delta G) [Module.Finite K A] where
  equiv : ∀ X, fixed X ≃ₗ[K] D.V 0 X
  natural : ∀ {X Y} (f : Mor X Y) (x : fixed X),
    D.map 0 f (equiv X x) = equiv Y (fixedMap f x)

variable [Module.Finite K A]

def invZero (G : AffineGroup K A) : AtZero (derived G) := ⟨degreeZero, degreeZero_natural⟩

namespace AtZero
variable (d : D.AtZero) (t : T.AtZero)

def changeZero : D.NatAt T 0 where
  app X := ((d.equiv X).symm.trans (t.equiv X)).toLinearMap
  natural := by
    intro X Y f x
    obtain ⟨v, rfl⟩ := (d.equiv X).surjective x
    change t.equiv Y ((d.equiv Y).symm (D.map 0 f (d.equiv X v))) =
      T.map 0 f (t.equiv X ((d.equiv X).symm (d.equiv X v)))
    rw [d.natural, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, t.natural]

def comparison (h : D.Universal) : D.Hom T := (h T (d.changeZero t)).exists.choose

theorem comparison_zero (h : D.Universal) : (d.comparison t h).part 0 = d.changeZero t :=
  (h T (d.changeZero t)).exists.choose_spec

theorem comparison_fixed (h : D.Universal) (X : Rep G) (x : fixed X) :
    ((d.comparison t h).part 0).app X (d.equiv X x) = t.equiv X x := by
  rw [d.comparison_zero]
  exact congrArg (t.equiv X) ((d.equiv X).symm_apply_apply x)

theorem inverse (h : D.Universal) (k : T.Universal) :
    (t.comparison d k).comp (d.comparison t h) = identity D := by
  apply h.ext
  apply D.natAt_ext D
  intro X x
  obtain ⟨v, rfl⟩ := (d.equiv X).surjective x
  change ((t.comparison d k).part 0).app X (((d.comparison t h).part 0).app X _) = d.equiv X v
  rw [d.comparison_fixed, t.comparison_fixed]

def equivAt (h : D.Universal) (k : T.Universal) (n : ℕ) (X : Rep G) :
    D.V n X ≃ₗ[K] T.V n X where
  toLinearMap := ((d.comparison t h).part n).app X
  invFun := ((t.comparison d k).part n).app X
  left_inv x := congrArg (fun u : D.Hom D => (u.part n).app X x) (d.inverse t h k)
  right_inv x := congrArg (fun u : T.Hom T => (u.part n).app X x) (t.inverse d k h)

theorem equivAt_natural (h : D.Universal) (k : T.Universal) (n : ℕ)
    {X Y : Rep G} (f : Mor X Y) (x : D.V n X) :
    d.equivAt t h k n Y (D.map n f x) = T.map n f (d.equivAt t h k n X x) :=
  ((d.comparison t h).part n).natural f x

theorem equivAt_conn (h : D.Universal) (k : T.Universal) (n : ℕ)
    {X Y Z : Rep G} (s : Short X Y Z) (z : D.V n Z) :
    d.equivAt t h k (n+1) X (D.conn n s z) = T.conn n s (d.equivAt t h k n Z z) :=
  (d.comparison t h).comm n s z

end AtZero
end Delta
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.Delta.AtZero.equivAt
#print axioms CharTwo.RatCoh.Delta.AtZero.equivAt_conn
