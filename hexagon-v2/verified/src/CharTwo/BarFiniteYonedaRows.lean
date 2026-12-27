import CharTwo.BarFiniteYonedaRational

/-!
# Exact sequences and comparison maps in the finite rational category

Each short row is exact as a sequence of vector spaces. Its maps and
each arrow in a row diagram satisfy the comodule intertwining identity.
A long sequence uses the same map on each shared kernel.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

variable {X Y U W Z : Rep G}

structure Row (X Y : Rep G) where
  M : Rep G
  i : Arrow X M
  p : Arrow M Y
  mono : Function.Injective i.val
  epi : Function.Surjective p.val
  exact : LinearMap.range i.val = LinearMap.ker p.val

namespace Row

def Maps (s : Row X Y) (t : Row U W) (a : Arrow X U) (b : Arrow Y W) : Prop :=
  ∃ f : Arrow s.M t.M, (∀ x, f.val (s.i.val x) = t.i.val (a.val x)) ∧
    (∀ m, t.p.val (f.val m) = b.val (s.p.val m))

variable [Module.Finite K A]

def toShort (s : Row X Y) : Short X.obj Y.obj where
  M := s.M.obj
  i := s.i.linear
  p := s.p.linear
  inj := s.mono
  surj := s.epi
  exact := by
    apply Submodule.ext
    intro m
    exact SetLike.ext_iff.mp s.exact m

/-- Present a given short exact sequence with its actual coactions.
The endpoint presentations may be specified independently. -/
def ofShort (s : Short X.obj Y.obj) (h : s.M.Finite) : Row X Y where
  M := Rep.ofObj G s.M h
  i := Arrow.ofLinear s.i
  p := Arrow.ofLinear s.p
  mono := s.inj
  epi := s.surj
  exact := by
    apply Submodule.ext
    intro m
    exact SetLike.ext_iff.mp s.exact m

theorem toShort_ofShort (s : Short X.obj Y.obj) (h : s.M.Finite) :
    (ofShort s h).toShort = s := rfl

theorem maps_iff (s : Row X Y) (t : Row U W) (a : Arrow X U) (b : Arrow Y W) :
    s.Maps t a b ↔ s.toShort.Maps t.toShort a.linear b.linear := by
  constructor
  · rintro ⟨f,hi,hp⟩
    exact ⟨f.linear,hi,hp⟩
  rintro ⟨f,hi,hp⟩
  exact ⟨Arrow.ofLinear f,hi,hp⟩

end Row

inductive Seq : Rep G → Rep G → ℕ → Type 1 where
  | one {X Y : Rep G} (s : Row X Y) : Seq X Y 0
  | cons {X Z Y : Rep G} {n : ℕ} (s : Row X Z) (tail : Seq Z Y n) : Seq X Y (n+1)

namespace Seq

inductive Maps : {X Y U W : Rep G} → {n : ℕ} → Seq X Y n → Seq U W n →
    Arrow X U → Arrow Y W → Prop where
  | one {X Y U W : Rep G} {e : Row X Y} {d : Row U W} {a : Arrow X U} {b : Arrow Y W}
      (h : e.Maps d a b) : Maps (.one e) (.one d) a b
  | cons {X S Y U T W : Rep G} {n : ℕ} {e : Row X S} {d : Row U T}
      {r : Seq S Y n} {t : Seq T W n} {a : Arrow X U} {b : Arrow S T} {c : Arrow Y W}
      (h : e.Maps d a b) (k : Maps r t b c) : Maps (.cons e r) (.cons d t) a c

variable [Module.Finite K A]

def toSeq : {X Y : Rep G} → {n : ℕ} → Seq X Y n → Yoneda.Seq X.obj Y.obj n
  | _,_,_,.one s => .one s.toShort
  | _,_,_,.cons s t => .cons s.toShort t.toSeq

theorem finite (e : Seq X Y n) : e.toSeq.FiniteTerms := by
  induction e with
  | one s => exact s.M.finite
  | cons s t ih => exact ⟨s.M.finite,ih⟩

theorem realize (e : Yoneda.Seq X.obj Y.obj n) (h : e.FiniteTerms) :
    ∃ t : Seq X Y n, t.toSeq = e := by
  induction n generalizing X Y with
  | zero =>
    cases e with
    | one s => exact ⟨.one (Row.ofShort s h),rfl⟩
  | succ n ih =>
    cases e with
    | @cons _ S _ _ s t =>
      let U := Rep.ofObj G S (s.finite_right h.1)
      obtain ⟨r,hr⟩ := ih (X := U) (Y := Y) t h.2
      exact ⟨.cons (Row.ofShort (Y := U) s h.1) r,congrArg (Yoneda.Seq.cons s) hr⟩

theorem Maps.forget {e : Seq X Y n} {d : Seq U W n} {a : Arrow X U} {b : Arrow Y W}
    (h : e.Maps d a b) : e.toSeq.Maps d.toSeq a.linear b.linear := by
  induction h with
  | one h => exact .one ((Row.maps_iff _ _ _ _).mp h)
  | cons h _ ih => exact .cons ((Row.maps_iff _ _ _ _).mp h) ih

theorem maps_iff (e : Seq X Y n) (d : Seq U W n) (a : Arrow X U) (b : Arrow Y W) :
    e.Maps d a b ↔ e.toSeq.Maps d.toSeq a.linear b.linear := by
  refine ⟨Maps.forget,?_⟩
  induction e generalizing U W with
  | one s =>
    cases d with
    | one t =>
      intro h
      cases h with
      | one h => exact .one ((s.maps_iff t a b).mpr h)
  | @cons X S Y n s r ih =>
    cases d with
    | @cons U T W _ t l =>
      intro h
      cases h with
      | @cons _ _ _ _ _ _ _ _ _ _ _ _ g _ h k =>
        let c : Arrow S T := Arrow.ofLinear g
        exact .cons ((s.maps_iff t a c).mpr h) (ih l c b k)

end Seq

end
end CharTwo.Bar.Yoneda.Rational
