import RatDelta

/-!
# Universality of rational fixed-vector cohomology

For each coefficient X use 0 → X → E(X) → shift(X) → 0. The extension
in degree n+1 is forced by surjectivity of the connecting map. A map of
an arbitrary short exact sequence into this sequence proves compatibility
with every connecting map, not just the ones used for dimension shifting.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [Module.Finite K A] {X Y Z W : Rep G}

theorem to_standard (s : Short X Y Z) (a : Mor X W) :
    ∃ (b : Mor Y (E W)) (c : Mor Z (shift W)),
      b.comp s.i = (standardShort W).i.comp a ∧
      c.comp s.p = (standardShort W).p.comp b := by
  obtain ⟨b, hb⟩ := injModule _ (injE W) s.i s.mono ((embed W).comp a)
  have he : ∀ y, s.p y = 0 → ((project W).comp b) y = 0 := by
    intro y hy
    obtain ⟨x, rfl⟩ := (s.ker y).mp hy
    exact (congrArg (project W) (LinearMap.congr_fun hb x)).trans (project_embed _)
  exact ⟨b, descend s.p s.epi ((project W).comp b) he, hb,
    LinearMap.ext (descend_apply _ _ _ he)⟩

namespace Delta
variable {D T : Delta G} {n : ℕ}

def ShiftSurjective (D : Delta G) : Prop :=
  ∀ (X : Rep G) (n : ℕ), Function.Surjective (D.conn n (standardShort X))

namespace ShiftSurjective
variable (h : D.ShiftSurjective) (t : D.NatAt T n)
include h

def nextMap (X : Rep G) : D.V (n+1) X →ₗ[K] T.V (n+1) X :=
  descend (D.conn n (standardShort X)) (h X n)
    ((T.conn n (standardShort X)).comp (t.app (shift X))) (by
      intro z hz
      obtain ⟨y, rfl⟩ := (D.right n (standardShort X) z).mp hz
      apply (T.right n (standardShort X) _).mpr
      exact ⟨t.app (E X) y, (t.natural _ y).symm⟩)

theorem next_conn (X : Rep G) (z : D.V n (shift X)) :
    h.nextMap t X (D.conn n (standardShort X) z) =
      T.conn n (standardShort X) (t.app (shift X) z) := descend_apply _ _ _ _ _

theorem next_square (s : Short X Y Z) (a : Mor X W) (z : D.V n Z) :
    h.nextMap t W (D.map (n+1) a (D.conn n s z)) =
      T.map (n+1) a (T.conn n s (t.app Z z)) := by
  obtain ⟨b, c, hi, hp⟩ := to_standard s a
  rw [D.natural n s (standardShort W) a b c hi hp, h.next_conn,
    T.natural n s (standardShort W) a b c hi hp, t.natural]

def next : D.NatAt T (n+1) where
  app := h.nextMap t
  natural := by
    intro X Y a x
    obtain ⟨z, rfl⟩ := h X n x
    rw [h.next_square t (standardShort X), h.next_conn]

theorem next_all (s : Short X Y Z) (z : D.V n Z) :
    (h.next t).app X (D.conn n s z) = T.conn n s (t.app Z z) := by
  have e := h.next_square t s (LinearMap.id : Mor X X) z
  rw [D.map_id, T.map_id, LinearMap.id_apply, LinearMap.id_apply] at e
  exact e

variable (t₀ : D.NatAt T 0)

def parts : (n : ℕ) → D.NatAt T n
  | 0 => t₀
  | n+1 => h.next (parts n)

def extend : D.Hom T where
  part := h.parts t₀
  comm n _ _ _ s z := h.next_all (h.parts t₀ n) s z

theorem unique {u v : D.Hom T} (e : u.part 0 = v.part 0) : u = v := by
  apply D.hom_ext T
  intro n
  induction n with
  | zero => exact e
  | succ n ih =>
    apply D.natAt_ext T
    intro X x
    obtain ⟨z, rfl⟩ := h X n x
    rw [u.comm, v.comm, ih]

theorem universal : D.Universal := by
  intro F a
  exact ⟨h.extend a, rfl, fun u hu => h.unique hu⟩

end ShiftSurjective
end Delta

/-- A universal cohomological delta-functor extending the actual fixed vectors. -/
theorem derived_universal (G : AffineGroup K A) : (derived G).Universal :=
  Delta.ShiftSurjective.universal (D := derived G) dimension_shift

end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.derived
#print axioms CharTwo.RatCoh.degreeZero_natural
#print axioms CharTwo.RatCoh.derived_universal
