import Frontier.TateRing
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-!
# Tate classes with an order condition on representatives

The Tate ring is the quotient in `Frontier.Tate`. The filtration is defined
by an existential quantifier over *fixed* representatives in the indicated
ideal power. No order is assigned to an arbitrary lift.
-/

namespace CharTwo.Symbol
open Frontier.Tate
set_option autoImplicit false
noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Decreasing multiplicative ideal filtration starting at the entire ring. -/
class Filtration (W : ℕ → Ideal A) : Prop where
  zero : W 0 = ⊤
  down : Antitone W
  mul : ∀ p q, W p * W q ≤ W (p + q)

theorem mem_zero (W : ℕ → Ideal A) [Filtration W] (a : A) : a ∈ W 0 := by
  rw [Filtration.zero (W := W)]
  exact Submodule.mem_top

theorem mul_mem {W : ℕ → Ideal A} [Filtration W] {p q : ℕ} {x y : A}
    (hx : x ∈ W p) (hy : y ∈ W q) : x * y ∈ W (p + q) :=
  Filtration.mul p q (Ideal.mul_mem_mul hx hy)

/-- The adic filtration. -/
abbrev adic (m : Ideal A) (q : ℕ) : Ideal A := m ^ q

instance (m : Ideal A) : Filtration (adic m) where
  zero := by simp [adic]
  down _ _ h := Ideal.pow_le_pow_right h
  mul p q := by simp [adic, pow_add]

theorem mul_pow_mem {m : Ideal A} {p q : ℕ} {x y : A}
    (hx : x ∈ m ^ p) (hy : y ∈ m ^ q) : x * y ∈ m ^ (p + q) :=
  mul_mem (W := adic m) hx hy

theorem pow_mem_pow {m : Ideal A} {x : A} {p : ℕ}
    (hx : x ∈ m ^ p) (n : ℕ) : x ^ n ∈ m ^ (p * n) := by
  rw [pow_mul]
  exact Ideal.pow_mem_pow hx n

/-- The Tate quotient by additive norms, inside the ring fixed by `s`. -/
abbrev Tate (s : A →+* A) := ↥(fixedRing s) ⧸ normIdeal s

/-- Class of a fixed representative. -/
abbrev cls (s : A →+* A) : fixedRing s →+* Tate s :=
  Ideal.Quotient.mk (normIdeal s)

theorem cls_surjective (s : A →+* A) : Function.Surjective (cls s) :=
  Ideal.Quotient.mk_surjective

theorem cls_eq_zero_iff {s : A →+* A} (a : fixedRing s) :
    cls s a = 0 ↔ ∃ b, b + s b = a.val :=
  Ideal.Quotient.eq_zero_iff_mem

theorem cls_eq_iff {s : A →+* A} (a b : fixedRing s) :
    cls s a = cls s b ↔ ∃ c, c + s c = a.val - b.val :=
  Ideal.Quotient.eq

/-- Order at the identity *modulo transfers*, using fixed representatives. -/
def F (s : A →+* A) (m : Ideal A) (q : ℕ) : Ideal (Tate s) where
  carrier := {x | ∃ a : fixedRing s, a.val ∈ m ^ q ∧ cls s a = x}
  zero_mem' := ⟨0, (m ^ q).zero_mem, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, (m ^ q).add_mem ha hb, map_add _ _ _⟩
  smul_mem' := by
    rintro x _ ⟨a, ha, rfl⟩
    obtain ⟨b, rfl⟩ := cls_surjective s x
    exact ⟨b * a, (m ^ q).mul_mem_left b.val ha, map_mul _ _ _⟩

theorem mem_F {s : A →+* A} {m : Ideal A} {q : ℕ} {x : Tate s} :
    x ∈ F s m q ↔ ∃ a : fixedRing s, a.val ∈ m ^ q ∧ cls s a = x :=
  Iff.rfl

theorem cls_mem_F {s : A →+* A} {m : Ideal A} {q : ℕ} {a : fixedRing s}
    (ha : a.val ∈ m ^ q) : cls s a ∈ F s m q := ⟨a, ha, rfl⟩

instance (s : A →+* A) (m : Ideal A) : Filtration (F s m) where
  zero := by
    apply top_unique
    intro x _
    obtain ⟨a, rfl⟩ := cls_surjective s x
    exact cls_mem_F (mem_zero (adic m) a.val)
  down := by
    rintro p q h _ ⟨a, ha, rfl⟩
    exact cls_mem_F (Ideal.pow_le_pow_right h ha)
  mul p q := by
    apply Ideal.mul_le.mpr
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_pow_mem ha hb, map_mul _ _ _⟩

theorem F_zero (s : A →+* A) (m : Ideal A) : F s m 0 = ⊤ :=
  Filtration.zero

theorem F_antitone (s : A →+* A) (m : Ideal A) : Antitone (F s m) :=
  Filtration.down

theorem F_mul (s : A →+* A) (m : Ideal A) (p q : ℕ) :
    F s m p * F s m q ≤ F s m (p + q) :=
  Filtration.mul p q

theorem F_square_norm {s : A →+* A} (hs : Function.Involutive s)
    {m : Ideal A} {q : ℕ} {x : Tate s} (hx : x ∈ F s m q) :
    ∃ a ∈ m ^ q, normMap s hs a = x ^ 2 := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a.val, ha, norm_fixed_square s hs a⟩

/-- A map commuting with the involutions acts on fixed representatives. -/
def mapFixed {s : A →+* A} {t : B →+* B} (f : A →+* B)
    (hf : ∀ a, f (s a) = t (f a)) : fixedRing s →+* fixedRing t :=
  (f.comp (fixedRing s).subtype).codRestrict _ fun a => by
    change t (f a.val) = f a.val
    rw [← hf, fixedRing_eq a]

/-- Functoriality of the Tate ring. -/
def mapTate {s : A →+* A} {t : B →+* B} (f : A →+* B)
    (hf : ∀ a, f (s a) = t (f a)) : Tate s →+* Tate t :=
  Ideal.Quotient.lift (normIdeal s) ((cls t).comp (mapFixed f hf)) (by
    rintro a ⟨b, hb⟩
    apply (cls_eq_zero_iff _).mpr
    refine ⟨f b, ?_⟩
    change f b + t (f b) = f a.val
    rw [← hf, ← map_add, hb])

@[simp] theorem mapTate_cls {s : A →+* A} {t : B →+* B} (f : A →+* B)
    (hf : ∀ a, f (s a) = t (f a)) (a : fixedRing s) :
    mapTate f hf (cls s a) = cls t (mapFixed f hf a) := rfl

theorem map_pow_mem {m : Ideal A} {n : Ideal B} (f : A →+* B)
    (hf : ∀ x ∈ m, f x ∈ n) {a : A} {q : ℕ} (ha : a ∈ m ^ q) :
    f a ∈ n ^ q := by
  have h : Ideal.map f m ≤ n := Ideal.map_le_iff_le_comap.mpr (fun _ h => hf _ h)
  have h' : Ideal.map f (m ^ q) ≤ n ^ q := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' h _
  exact h' (Ideal.mem_map_of_mem f ha)

theorem mapTate_mem_F {s : A →+* A} {t : B →+* B} {m : Ideal A} {n : Ideal B}
    (f : A →+* B) (hf : ∀ a, f (s a) = t (f a)) (hm : ∀ a ∈ m, f a ∈ n)
    {x : Tate s} {q : ℕ} (hx : x ∈ F s m q) : mapTate f hf x ∈ F t n q := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨mapFixed f hf a, map_pow_mem f hm ha, rfl⟩

section Transfer
variable {s : A →+* A}

def transfer (s : A →+* A) : A →+ A := AddMonoidHom.id A + s.toAddMonoidHom

theorem transfer_apply (s : A →+* A) (a : A) : transfer s a = a + s a := rfl

theorem transfer_fixed (hs : Function.Involutive s) (a : A) :
    s (transfer s a) = transfer s a := by
  rw [transfer_apply, map_add, hs a, add_comm]

def transferRep (hs : Function.Involutive s) (a : A) : fixedRing s :=
  ⟨transfer s a, transfer_fixed hs a⟩

@[simp] theorem cls_transfer (hs : Function.Involutive s) (a : A) :
    cls s (transferRep hs a) = 0 := (cls_eq_zero_iff _).mpr ⟨a, rfl⟩

theorem transfer_sq [CharP A 2] (hs : Function.Involutive s) (a : A) :
    transfer s (transfer s a) = 0 := by
  rw [transfer_apply s (transfer s a), transfer_fixed hs, CharTwo.add_self_eq_zero]

theorem transfer_mul [CharP A 2] (s : A →+* A) (a b : A) :
    transfer s (a * b) = a * transfer s b + b * transfer s a + transfer s a * transfer s b := by
  simp only [transfer_apply, map_mul]
  have h : a * (b + s b) + b * (a + s a) + (a + s a) * (b + s b) =
      a * b + s a * s b + ((a * b + a * s b + b * s a) + (a * b + a * s b + b * s a)) := by
    ring
  rw [h, CharTwo.add_self_eq_zero, add_zero]

end Transfer
end
end CharTwo.Symbol
