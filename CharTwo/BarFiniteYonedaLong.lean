import CharTwo.BarFiniteYonedaTerms

/-!
# Unsegmented exact sequences

These data specify a long exact sequence by its successive arrows,
with neither chosen images nor chosen splittings at the joins. In
degree n+1 there are n+1 middle terms. A diagram similarly has arrows
only on the displayed modules.
-/

namespace CharTwo.Bar.Yoneda
noncomputable section
set_option autoImplicit false

variable {A : Type} [Ring A]
    {X X' Y Y' M M' N N' W W' Z : Obj A} {n p q : ℕ}


namespace Long

inductive Tail : Obj A → Obj A → ℕ → Type 1 where
  | last {M Y : Obj A} (p : Hom M Y) : Tail M Y 0
  | more {M N Y : Obj A} {n : ℕ} (d : Hom M N) (t : Tail N Y n) : Tail M Y (n+1)

namespace Tail

def kernel : {M : Obj A} → {n : ℕ} → Tail M Y n → Submodule A M.V
  | _,_,.last p => LinearMap.ker p
  | _,_,.more d _ => LinearMap.ker d

def Exact : {M : Obj A} → {n : ℕ} → Tail M Y n → Prop
  | _,_,.last p => Function.Surjective p
  | _,_,.more d t => LinearMap.range d = t.kernel ∧ t.Exact

def FiniteTerms : {M : Obj A} → {n : ℕ} → Tail M Y n → Prop
  | M,_,.last _ => M.Finite
  | M,_,.more _ t => M.Finite ∧ t.FiniteTerms

inductive Maps : {M M' Y Y' : Obj A} → {n : ℕ} → Tail M Y n → Tail M' Y' n →
    Hom M M' → Hom Y Y' → Prop where
  | last {M M' Y Y' : Obj A} {p : Hom M Y} {q : Hom M' Y'}
      {a : Hom M M'} {b : Hom Y Y'} (h : ∀ m, q (a m) = b (p m)) :
      Maps (.last p) (.last q) a b
  | more {M M' N N' Y Y' : Obj A} {n : ℕ} {d : Hom M N} {e : Hom M' N'}
      {t : Tail N Y n} {s : Tail N' Y' n} {a : Hom M M'} {b : Hom N N'} {c : Hom Y Y'}
      (h : ∀ m, b (d m) = e (a m)) (k : Maps t s b c) :
      Maps (.more d t) (.more e s) a c

end Tail
end Long

structure Long (X Y : Obj A) (n : ℕ) where
  M : Obj A
  i : Hom X M
  tail : Long.Tail M Y n
  inj : Function.Injective i
  exact : LinearMap.range i = tail.kernel
  rest : tail.Exact

namespace Long

def FiniteTerms (e : Long X Y n) : Prop := e.tail.FiniteTerms

def Maps (e : Long X Y n) (d : Long X' Y' n) (a : Hom X X') (b : Hom Y Y') : Prop :=
  ∃ f : Hom e.M d.M, (∀ x, f (e.i x) = d.i (a x)) ∧ e.tail.Maps d.tail f b

def Step (e d : Long X Y n) : Prop := e.Maps d LinearMap.id LinearMap.id

def Same (e d : Long X Y n) : Prop := Relation.EqvGen Step e d

instance setoid (X Y : Obj A) (n : ℕ) : Setoid (Long X Y n) := Relation.EqvGen.setoid Step

abbrev Classes (X Y : Obj A) (n : ℕ) := Quotient (setoid X Y n)

def project (e : Long X Y n) : Classes X Y n := Quotient.mk _ e

theorem project_eq {e d : Long X Y n} : e.project = d.project ↔ e.Same d :=
  ⟨Quotient.exact,fun h => Quotient.sound (a := e) (b := d) h⟩

def single (s : Short X Y) : Long X Y 0 :=
  ⟨s.M,s.i,.last s.p,s.inj,s.exact,s.surj⟩

namespace Tail

/-- Compose the last epimorphism and the first monomorphism. -/
def join {M : Obj A} {p : ℕ} (t : Tail M Y p) (e : Long Y Z q) : Tail M Z (q+p+1) :=
  match t with
  | .last π => .more (e.i.comp π) e.tail
  | .more d r => .more d (join r e)

theorem kernel_join (t : Tail M Y p) (e : Long Y Z q) :
    (t.join e).kernel = t.kernel := by
  cases t with
  | last π =>
    apply Submodule.ext
    intro m
    change e.i (π m) = 0 ↔ π m = 0
    exact map_eq_zero_iff _ e.inj
  | more => rfl

theorem exact_join (t : Tail M Y p) (h : t.Exact) (e : Long Y Z q) : (t.join e).Exact := by
  induction t with
  | last π =>
    refine ⟨?_,e.rest⟩
    change LinearMap.range (e.i.comp π) = e.tail.kernel
    rw [← e.exact]
    apply Submodule.ext
    intro z
    constructor
    · rintro ⟨m,rfl⟩
      exact ⟨π m,rfl⟩
    rintro ⟨y,rfl⟩
    obtain ⟨m,rfl⟩ := (show Function.Surjective π from h) y
    exact ⟨m,rfl⟩
  | more d t ih => exact ⟨h.1.trans (t.kernel_join e).symm,ih h.2 e⟩

theorem finite_join (t : Tail M Y p) (e : Long Y Z q) :
    (t.join e).FiniteTerms ↔ t.FiniteTerms ∧ e.FiniteTerms := by
  induction t with
  | last => rfl
  | @more M N Y p d t ih =>
    change M.Finite ∧ (t.join e).FiniteTerms ↔ (M.Finite ∧ t.FiniteTerms) ∧ e.FiniteTerms
    rw [ih,and_assoc]

end Tail

def splice (e : Long X Y p) (d : Long Y Z q) : Long X Z (q+p+1) where
  M := e.M
  i := e.i
  tail := e.tail.join d
  inj := e.inj
  exact := e.exact.trans (e.tail.kernel_join d).symm
  rest := e.tail.exact_join e.rest d

theorem finite_splice (e : Long X Y p) (d : Long Y Z q) :
    (e.splice d).FiniteTerms ↔ e.FiniteTerms ∧ d.FiniteTerms := e.tail.finite_join d

end Long

end
end CharTwo.Bar.Yoneda
