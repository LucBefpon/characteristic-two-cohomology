import CharTwo.SymbolClasses
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div

/-!
# Order along a polynomial family

A family fixed by inversion and based at the identity induces an evaluation
on the Tate quotient. The coefficients of the same family on the augmentation
ideal induce evaluation of the associated-graded cochains. All the maps in
this file are constructed from that single family.
-/

namespace CharTwo.Symbol
open Polynomial Frontier.Tate
set_option autoImplicit false
noncomputable section

section Leading

variable {A B : Type} [CommRing A] [CommRing B]
variable {W : ℕ → Ideal A} [Filtration W]

theorem coeff_divisible_mul {p q : B[X]} {i j : ℕ} (hp : X ^ i ∣ p) (hq : X ^ j ∣ q) :
    (p * q).coeff (i+j) = p.coeff i * q.coeff j := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  rw [mul_mul_mul_comm, ← pow_add, coeff_X_pow_mul', coeff_X_pow_mul',
    coeff_X_pow_mul', ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_left le_rfl,
    Nat.sub_self, Nat.sub_self, Nat.sub_self]
  exact map_mul (constantCoeff) a b

theorem divisible_succ_iff {p : B[X]} {i : ℕ} (hp : X ^ i ∣ p) :
    X ^ (i+1) ∣ p ↔ p.coeff i = 0 := by
  rw [X_pow_dvd_iff]
  constructor
  · exact fun h => h i (Nat.lt_succ_self i)
  · intro h j hj
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)) with hlt | rfl
    · exact X_pow_dvd_iff.mp hp j hlt
    · exact h

/-- A polynomial family respecting a filtration. -/
def FilteredFamily (W : ℕ → Ideal A) (e : A →+* B[X]) : Prop :=
  ∀ n a, a ∈ W n → X ^ n ∣ e a

variable {e : A →+* B[X]} (he : FilteredFamily W e)

def leadPieces : OnPieces W B where
  val i a _ := (e a).coeff i
  add i a b _ _ := by rw [map_add, coeff_add]
  kill i a _ ha := X_pow_dvd_iff.mp (he _ a ha) i (Nat.lt_succ_self i)

/-- Leading coefficients form a ring map from the associated graded. -/
def lead : Gr W →+* B := ringOfTerms (leadPieces he).lift
  (by
    rw [← term_one W (mem_zero W 1), OnPieces.lift_term]
    change (e 1).coeff 0 = 1
    simp)
  (by
    intro i j a b ha hb
    rw [term_mul, OnPieces.lift_term, OnPieces.lift_term, OnPieces.lift_term]
    change (e (a*b)).coeff (i+j) = (e a).coeff i * (e b).coeff j
    rw [map_mul]
    exact coeff_divisible_mul (he _ _ ha) (he _ _ hb))

theorem lead_term {n : ℕ} {x : A} (hx : x ∈ W n) :
    lead he (term W n x hx) = (e x).coeff n :=
  OnPieces.lift_term (leadPieces he) n x hx

/-- Order filtration defined by divisibility by the parameter. -/
def along (e : A →+* B[X]) (n : ℕ) : Ideal A :=
  Ideal.comap e (Ideal.span {X ^ n})

theorem mem_along {n : ℕ} {a : A} : a ∈ along e n ↔ X ^ n ∣ e a :=
  Ideal.mem_span_singleton

theorem filtered_along (e : A →+* B[X]) : FilteredFamily (along e) e :=
  fun _ _ hx => mem_along.mp hx

instance (e : A →+* B[X]) : Filtration (along e) where
  zero := by
    apply top_unique
    intro a _
    rw [mem_along, pow_zero]
    exact one_dvd _
  down := by
    intro i j hij a ha
    exact mem_along.mpr (dvd_trans (pow_dvd_pow X hij) (mem_along.mp ha))
  mul i j := by
    apply Ideal.mul_le.mpr
    intro a ha b hb
    rw [mem_along, map_mul, pow_add]
    exact mul_dvd_mul (mem_along.mp ha) (mem_along.mp hb)

theorem along_separated (inj : Function.Injective e) {a : A}
    (ha : ∀ n, a ∈ along e n) : a = 0 := by
  apply inj
  rw [map_zero]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [coeff_zero]
  exact X_pow_dvd_iff.mp (mem_along.mp (ha (n+1))) n (Nat.lt_succ_self _)

theorem adic_filtered {m : Ideal A} (hc : ∀ a ∈ m, (e a).coeff 0 = 0) :
    FilteredFamily (adic m) e := by
  intro n a ha
  have h₁ : ∀ b ∈ m, e b ∈ Ideal.span {(X : B[X])} :=
    fun b hb => Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr (hc b hb))
  have h₂ := map_pow_mem e h₁ ha
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h₂

end Leading

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- A family of involutions, expressed on coordinate algebras. -/
structure Curve (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    (s : A →+* A) (m : Ideal A) (B : Type) [CommRing B] [Algebra K B] where
  family : A →ₐ[K] B[X]
  invariant : ∀ a, family (s a) = family a
  center : ∀ a ∈ m, (family a).coeff 0 = 0

namespace Curve
variable {s : A →+* A} {m : Ideal A} (c : Curve K s m B)

theorem filtered : FilteredFamily (adic m) c.family.toRingHom :=
  adic_filtered c.center

variable [CharP A 2]

theorem kills_transfer (a : A) : c.family (transfer s a) = 0 := by
  rw [transfer_apply, map_add, c.invariant, ← map_add, CharTwo.add_self_eq_zero a, map_zero]

/-- Family evaluation on the Tate quotient. -/
def E : Tate s →+* B[X] :=
  Ideal.Quotient.lift (normIdeal s)
    (c.family.toRingHom.comp (fixedRing s).subtype) (by
      rintro a ⟨b, hb⟩
      change c.family a.val = 0
      rw [← hb]
      exact c.kills_transfer b)

theorem E_cls (a : fixedRing s) : c.E (cls s a) = c.family a.val := rfl

/-- Evaluation at the single parameter value 1 suffices for separation. -/
theorem E_injective
    (detect : ∀ a : fixedRing s, (c.family a.val).eval 1 = 0 →
        ∃ b, b + s b = a.val) : Function.Injective c.E := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, rfl⟩ := cls_surjective s x
  rw [E_cls] at hx
  exact (cls_eq_zero_iff _).mpr (detect a (by rw [hx, eval_zero]))

abbrev V : ℕ → Ideal (Tate s) := along c.E

theorem mem_V {i : ℕ} {x : Tate s} : x ∈ c.V i ↔ X ^ i ∣ c.E x :=
  mem_along

theorem F_le_V (i : ℕ) : F s m i ≤ c.V i := by
  rintro _ ⟨a, ha, rfl⟩
  exact c.mem_V.mpr (c.filtered _ _ ha)

theorem V_separated (hinj : Function.Injective c.E) {x : Tate s} (hx : ∀ i, x ∈ c.V i) :
    x = 0 := along_separated hinj hx

theorem F_separated (hinj : Function.Injective c.E) {x : Tate s} (hx : ∀ i, x ∈ F s m i) :
    x = 0 := c.V_separated hinj (fun i => c.F_le_V i (hx i))

/-- Map of associated graded cochains obtained by taking coefficients along
the family. In matrix coordinates this evaluates on the velocity at zero. -/
def velocity : Gr (adic m) →ₐ[K] B where
  __ := lead c.filtered
  commutes' k := by
    change lead c.filtered (algebraMap K (Gr (adic m)) k) = algebraMap K B k
    rw [gr_algebraMap, lead_term]
    change (c.family (algebraMap K A k)).coeff 0 = _
    rw [AlgHom.commutes]
    exact coeff_C_zero

omit [CharP A 2] in
theorem velocity_term {i : ℕ} {a : A} (ha : a ∈ m ^ i) :
    c.velocity (term (adic m) i a ha) = (c.family a).coeff i :=
  lead_term c.filtered ha

variable [Fixes K s] (h : Tangent s m)

theorem velocity_kill (x : Gr (adic m)) : c.velocity ((h.differential K).d x) = 0 := by
  induction x using gr_induction (adic m) with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hom n a ha => rw [h.differential_term K, velocity_term, kills_transfer, coeff_zero]

/-- Evaluation of cohomology classes on the velocity family. -/
def ev : (h.differential K).H →ₐ[K] B :=
  (h.differential K).descend c.velocity (c.velocity_kill h)

theorem ev_cls (z : (h.differential K).cycles) :
    c.ev h ((h.differential K).cls z) = c.velocity z.val := rfl

theorem ev_symbol {n : ℕ} (a : fixedRing s) (ha : a.val ∈ m ^ n) :
    c.ev h (h.symbol K a ha) = (c.E (cls s a)).coeff n := c.velocity_term ha

end Curve
end
end CharTwo.Symbol
