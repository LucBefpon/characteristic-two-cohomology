import CharTwo.BarFiniteYonedaLongClasses
import CharTwo.BarFiniteYonedaRationalProduct

/-!
# Successive maps of finite rational representations

Every displayed arrow, including every vertical comparison, is a
linear map intertwining coactions. Exactness is checked over the
field. There are no chosen kernel spaces in these data.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}


variable {X X' M M' Y Y' Z : Rep G}

namespace Long

inductive Tail : Rep G → Rep G → ℕ → Type 1 where
  | last {M Y : Rep G} (p : Arrow M Y) : Tail M Y 0
  | more {M N Y : Rep G} {n : ℕ} (d : Arrow M N) (t : Tail N Y n) : Tail M Y (n+1)

namespace Tail

def kernel : {M : Rep G} → {n : ℕ} → Tail M Y n → Submodule K M.V
  | _,_,.last p => LinearMap.ker p.val
  | _,_,.more d _ => LinearMap.ker d.val

def Exact : {M : Rep G} → {n : ℕ} → Tail M Y n → Prop
  | _,_,.last p => Function.Surjective p.val
  | _,_,.more d t => LinearMap.range d.val = t.kernel ∧ t.Exact

inductive Maps : {M M' Y Y' : Rep G} → {n : ℕ} → Tail M Y n → Tail M' Y' n →
    Arrow M M' → Arrow Y Y' → Prop where
  | last {M M' Y Y' : Rep G} {p : Arrow M Y} {q : Arrow M' Y'}
      {a : Arrow M M'} {b : Arrow Y Y'} (h : ∀ m, q.val (a.val m) = b.val (p.val m)) :
      Maps (.last p) (.last q) a b
  | more {M M' N N' Y Y' : Rep G} {n : ℕ} {d : Arrow M N} {e : Arrow M' N'}
      {t : Tail N Y n} {s : Tail N' Y' n} {a : Arrow M M'} {b : Arrow N N'} {c : Arrow Y Y'}
      (h : ∀ m, b.val (d.val m) = e.val (a.val m)) (k : Maps t s b c) :
      Maps (.more d t) (.more e s) a c

variable [Module.Finite K A]

def toTail : {M : Rep G} → {n : ℕ} → Tail M Y n → Yoneda.Long.Tail M.obj Y.obj n
  | _,_,.last p => .last p.linear
  | _,_,.more d t => .more d.linear t.toTail

theorem finite (t : Tail M Y n) : t.toTail.FiniteTerms := by
  induction t with
  | @last M Y p => exact M.finite
  | @more M N Y n d t ih => exact ⟨M.finite,ih⟩

theorem kernel_iff (t : Tail M Y n) (x : M.V) : x ∈ t.toTail.kernel ↔ x ∈ t.kernel := by
  cases t <;> exact Iff.rfl

theorem exact_at (i : Arrow X M) (t : Tail M Y n) :
    LinearMap.range i.linear = t.toTail.kernel ↔ LinearMap.range i.val = t.kernel := by
  rw [SetLike.ext_iff,SetLike.ext_iff]
  exact forall_congr' fun x => iff_congr Iff.rfl (t.kernel_iff x)

theorem exact_iff (t : Tail M Y n) : t.toTail.Exact ↔ t.Exact := by
  induction t with
  | last => exact Iff.rfl
  | more d t ih => exact and_congr (exact_at d t) ih

theorem realize (t : Yoneda.Long.Tail M.obj Y.obj n) (h : t.FiniteTerms) :
    ∃ T : Tail M Y n, T.toTail = t := by
  induction n generalizing M with
  | zero =>
    cases t with
    | last π => exact ⟨.last (Arrow.ofLinear π),rfl⟩
  | succ n ih =>
    cases t with
    | @more _ N _ _ d t =>
      have hN : N.Finite := by
        have ht := h.2
        cases t with
        | last => exact ht
        | more => exact ht.1
      let W := Rep.ofObj G N hN
      obtain ⟨r,hr⟩ := ih (M := W) t h.2
      exact ⟨.more (Arrow.ofLinear (X := M) (Y := W) d) r,congrArg (Yoneda.Long.Tail.more d) hr⟩

theorem Maps.forget {t : Tail M Y n} {s : Tail M' Y' n} {a : Arrow M M'} {b : Arrow Y Y'}
    (h : t.Maps s a b) : t.toTail.Maps s.toTail a.linear b.linear := by
  induction h with
  | last h => exact .last h
  | @more _ _ _ _ _ _ _ _ _ _ _ _ b _ h _ ih => exact .more (b := b.linear) h ih

theorem maps_iff (t : Tail M Y n) (s : Tail M' Y' n) (a : Arrow M M') (b : Arrow Y Y') :
    t.Maps s a b ↔ t.toTail.Maps s.toTail a.linear b.linear := by
  refine ⟨Maps.forget,?_⟩
  induction t generalizing M' Y' with
  | last p =>
    cases s with
    | last q =>
      intro h
      cases h with
      | last h => exact .last h
  | more d t ih =>
    cases s with
    | more e s =>
      intro h
      cases h with
      | @more _ _ _ _ _ _ _ _ _ _ _ _ c _ h k =>
        exact .more (b := Arrow.ofLinear c) h (ih s _ _ k)

end Tail
end Long

structure Long (X Y : Rep G) (n : ℕ) where
  M : Rep G
  i : Arrow X M
  tail : Long.Tail M Y n
  inj : Function.Injective i.val
  exact : LinearMap.range i.val = tail.kernel
  rest : tail.Exact

namespace Long

def Maps (e : Long X Y n) (d : Long X' Y' n) (a : Arrow X X') (b : Arrow Y Y') : Prop :=
  ∃ f : Arrow e.M d.M, (∀ x, f.val (e.i.val x) = d.i.val (a.val x)) ∧ e.tail.Maps d.tail f b

variable [Module.Finite K A]

def toLong (e : Long X Y n) : Yoneda.Long X.obj Y.obj n :=
  ⟨e.M.obj,e.i.linear,e.tail.toTail,e.inj,(e.tail.exact_at e.i).mpr e.exact,e.tail.exact_iff.mpr e.rest⟩

def toFinite (e : Long X Y n) : FiniteLong X.obj Y.obj n := ⟨e.toLong,e.tail.finite⟩

theorem maps_iff (e : Long X Y n) (d : Long X' Y' n) (a : Arrow X X') (b : Arrow Y Y') :
    e.Maps d a b ↔ e.toLong.Maps d.toLong a.linear b.linear := by
  constructor
  · rintro ⟨f,hf,ht⟩
    exact ⟨f.linear,hf,(e.tail.maps_iff _ _ _).mp ht⟩
  rintro ⟨f,hf,ht⟩
  exact ⟨Arrow.ofLinear f,hf,(e.tail.maps_iff _ _ _).mpr ht⟩

theorem toFinite_surjective :
    Function.Surjective (toFinite (X := X) (Y := Y) (n := n)) := by
  rintro ⟨⟨M,i,t,hi,he,ht⟩,h⟩
  have hM : M.Finite := by
    cases t with
    | last => exact h
    | more => exact h.1
  let U := Rep.ofObj G M hM
  obtain ⟨r,hr⟩ := Tail.realize (M := U) (Y := Y) t h
  subst t
  let j : Arrow X U := Arrow.ofLinear i
  exact ⟨⟨U,j,r,hi,(r.exact_at j).mp he,r.exact_iff.mp ht⟩,rfl⟩

end Long

end
end CharTwo.Bar.Yoneda.Rational
