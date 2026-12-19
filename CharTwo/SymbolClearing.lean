import CharTwo.SymbolCurve

/-!
# Raising order and clearing with a multiplicative norm

These arguments only require injectivity of the velocity evaluation in
sufficiently high homogeneous degrees. In particular they do not use the
injectivity of the map from cohomology to the puncture.
-/

namespace CharTwo.Symbol
open Polynomial Frontier.Tate
set_option autoImplicit false
noncomputable section

variable {A B K : Type} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [CharP A 2]
  {s : A →+* A} {m : Ideal A} [Fixes K s]

omit [CharP A 2] in
theorem pow_mem_grade {W : ℕ → Ideal A} [Filtration W] {q : ℕ} {a : A}
    (ha : a ∈ W q) (n : ℕ) : a ^ n ∈ W (q * n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact mem_zero W _
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mul_mem ih ha

theorem coeff_divisible_pow {p : B[X]} {i : ℕ} (hp : X ^ i ∣ p) (n : ℕ) :
    (p ^ n).coeff (i*n) = (p.coeff i) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : X ^ (i*n) ∣ p ^ n := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hp n
    rw [pow_succ, Nat.mul_succ, coeff_divisible_mul hx hp, ih, pow_succ]

namespace Tangent
variable (h : Tangent s m)

omit [CharP A 2] in
theorem norm_order {z : A} (hz : z ∈ m) :
    (multiplicative s h.involutive z).val ∈ m ^ 2 := by
  rw [pow_two]
  exact Ideal.mul_mem_mul hz (h.stable z hz)

omit [CharP A 2] in
theorem norm_mem_F {z : A} (hz : z ∈ m) : normMap s h.involutive z ∈ F s m 2 :=
  cls_mem_F (h.norm_order hz)

/-- The degree-two class of the norm of a linear representative. -/
def normClass (K : Type) [Field K] [Algebra K A] [Fixes K s]
    {z : A} (hz : z ∈ m) : (h.differential K).H :=
  h.symbol K (multiplicative s h.involutive z) (h.norm_order hz)

theorem normClass_mem {z : A} (hz : z ∈ m) : h.normClass K hz ∈ h.piece K 2 :=
  h.symbol_mem K _ _

/-- The norm denominator is the square of the linear symbol on cochains. -/
theorem norm_cycle_val (K : Type) [Field K] [Algebra K A] [Fixes K s]
    {z : A} (hz : z ∈ m) :
    (h.cycle K (multiplicative s h.involutive z) (h.norm_order hz)).val =
      term (adic m) 1 z (by simpa only [adic, pow_one]) ^ 2 := by
  have h₁ : z ∈ m ^ 1 := by simpa only [pow_one]
  have hz₂ : z * s z ∈ m ^ 2 := h.norm_order hz
  change term (adic m) 2 (z * s z) hz₂ = _
  rw [pow_two, term_mul, term_eq_iff]
  change z * s z - z * z ∈ m ^ 3
  have he : s z - z = transfer s z := by
    rw [transfer_apply, add_comm, sub_eq_add_neg]
    have hz' : -z = z := neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero z)
    rw [hz']
  rw [← mul_sub, he]
  exact mul_pow_mem (p := 1) (q := 2) h₁ (h.first z hz)

end Tangent

namespace Curve

variable (c : Curve K s m B) (h : Tangent s m)

/-- Only homogeneous cohomology in degrees at least `r` must be detected. -/
def DetectFrom (r : ℕ) : Prop :=
  ∀ n ≥ r, ∀ y ∈ h.piece K n, c.ev h y = 0 → y = 0

theorem detects_all (hinj : Function.Injective (c.ev h)) : c.DetectFrom h 0 := by
  intro _ _ _ _ hy
  exact hinj (hy.trans (map_zero _).symm)

theorem raise_once {r n : ℕ} (det : c.DetectFrom h r) (hr : r ≤ n)
    {x : Tate s} (hx : x ∈ F s m n) (hv : x ∈ c.V (n+1)) :
    x ∈ F s m (n+1) := by
  obtain ⟨a, ha, rfl⟩ := hx
  apply h.correct K a ha
  apply det n hr _ (h.symbol_mem K a ha)
  rw [c.ev_symbol]
  exact X_pow_dvd_iff.mp (c.mem_V.mp hv) n (Nat.lt_succ_self _)

/-- Repeated correction in an arbitrary finite range of detected degrees. -/
theorem raise_to {r j q : ℕ} (det : c.DetectFrom h r) (hr : r ≤ j)
    {x : Tate s} (hx : x ∈ F s m j) (hv : x ∈ c.V q) :
    x ∈ F s m q := by
  rcases le_total q j with hq | hq
  · exact F_antitone _ _ hq hx
  · induction q, hq using Nat.le_induction with
    | base => exact hx
    | succ n hn ih =>
      have hV : x ∈ c.V n := Filtration.down (Nat.le_succ _) hv
      exact c.raise_once h det (hr.trans hn) (ih hV) hv

theorem F_eq_V (det : c.DetectFrom h 0) : F s m = c.V := by
  funext n
  exact le_antisymm (c.F_le_V n) fun x hx =>
    c.raise_to h det le_rfl (mem_zero (F s m) x) hx

omit [Fixes K s] in
theorem E_norm (z : A) :
    c.E (normMap s h.involutive z) = c.family z ^ 2 := by
  change c.family (z * s z) = _
  rw [map_mul, invariant, pow_two]

theorem ev_normClass {z : A} (hz : z ∈ m) :
    c.ev h (h.normClass K hz) = (c.family z).coeff 1 ^ 2 := by
  rw [Tangent.normClass, c.ev_symbol]
  change (c.E (normMap s h.involutive z)).coeff 2 = _
  rw [c.E_norm h]
  exact coeff_divisible_pow (i := 1) (c.filtered 1 z (by simpa only [adic, pow_one])) 2

/-- The coefficient after clearing by any high-order Tate multiplier is an
actual homogeneous cohomology class. -/
theorem clear_by {r q j : ℕ} (det : c.DetectFrom h r) (hr : r ≤ j)
    {x y : Tate s} (hx : x ∈ c.V q) (hy : y ∈ F s m j) :
    ∃ u ∈ h.piece K (q+j), c.ev h u = (c.E x).coeff q * (c.E y).coeff j := by
  have hV := c.F_le_V j hy
  have hxy : x * y ∈ F s m (q+j) :=
    c.raise_to h det hr ((F s m j).mul_mem_left x hy) (mul_mem hx hV)
  obtain ⟨a, ha, he⟩ := hxy
  refine ⟨h.symbol K a ha, h.symbol_mem K a ha, ?_⟩
  rw [c.ev_symbol, he, map_mul, coeff_divisible_mul (c.mem_V.mp hx) (c.mem_V.mp hV)]

/-- Equation (clearing) of the puncture argument. It works for all linear
representatives, including those whose evaluated symbol vanishes. -/
theorem clear_norm {r q M : ℕ} (det : c.DetectFrom h r) (hr : r ≤ 2*M)
    {x : Tate s} (hx : x ∈ c.V q) {z : A} (hz : z ∈ m) :
    ∃ u ∈ h.piece K (q+2*M),
      c.ev h u = (c.E x).coeff q * (c.ev h (h.normClass K hz)) ^ M := by
  have hy := h.norm_mem_F hz
  obtain ⟨u, hu, he⟩ := c.clear_by h det hr hx (pow_mem_grade hy M)
  refine ⟨u, hu, ?_⟩
  rw [he, map_pow, coeff_divisible_pow (c.mem_V.mp (c.F_le_V 2 hy))]
  rw [Tangent.normClass, c.ev_symbol]
  rfl

theorem clear_linear {r q M : ℕ} (det : c.DetectFrom h r) (hr : r ≤ 2*M)
    {x : Tate s} (hx : x ∈ c.V q) {z : A} (hz : z ∈ m) :
    ∃ u ∈ h.piece K (q+2*M),
      c.ev h u = (c.E x).coeff q * (c.family z).coeff 1 ^ (2*M) := by
  obtain ⟨u, hu, he⟩ := c.clear_norm h det hr hx hz
  exact ⟨u, hu, by rw [he, c.ev_normClass h, pow_mul]⟩

end Curve
end
end CharTwo.Symbol
