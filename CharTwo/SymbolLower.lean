import CharTwo.SymbolIndependent

/-!
# Embedding the curve-graded ring in the punctured section ring

The target is the equalizer in the actual product of localizations. Uniform
clearing constructs the map and one nonzero denominator suffices for
injectivity. No comparison between the identity and curve filtrations,
or between the cohomology ring and the puncture, is assumed.
-/

namespace CharTwo.Symbol
open Polynomial Vertex.Cover
set_option autoImplicit false
noncomputable section

variable {K R B T ι : Type} [Field K] [CommRing R] [CommRing B] [CommRing T]
  [Algebra K R] [Algebra K B] [Algebra K T]

/-- A single exponent clears every coefficient of the given curve family.
`Curve.clearing` below constructs these data from the high-degree theorem. -/
structure Clearing (P : Charts K R B ι) (e : T →+* B[X]) where
  exponent : ℕ
  high : P.threshold ≤ 2*exponent
  clear : ∀ n x, x ∈ along e n → ∀ i, ∃ a ∈ P.g.piece (n + 2*exponent),
    P.ev a = (e x).coeff n * P.ev (P.d i) ^ exponent
  scalar : ∀ c : K, (e (algebraMap K T c)).coeff 0 = algebraMap K B c

namespace Clearing
variable [DecidableEq ι] {P : Charts K R B ι} {e : T →+* B[X]} (L : Clearing P e)

def value (n : ℕ) (x : T) (hx : x ∈ along e n) : sections P.d :=
  Classical.choose (P.glue L.high (L.clear n x hx))

theorem represents (n : ℕ) (x : T) (hx : x ∈ along e n) :
    P.Represents n L.exponent ((e x).coeff n) (L.value n x hx) :=
  Classical.choose_spec (P.glue L.high (L.clear n x hx))

theorem value_eq_res {n : ℕ} {x : T} (hx : x ∈ along e n) {a : R}
    (ha : a ∈ P.g.piece n) (he : P.ev a = (e x).coeff n) :
    L.value n x hx = res P.d a := by
  apply P.unique L.high (L.represents n x hx)
  rw [← he]
  exact P.represents_res ha 0

def onPieces : OnPieces (along e) (↥(sections P.d)) where
  val := L.value
  add n x y hx hy := by
    apply P.unique L.high (L.represents n (x+y) _)
    rw [map_add, coeff_add]
    exact P.represents_add (L.represents n x hx) (L.represents n y hy)
  kill n x hx hy := by
    apply P.unique L.high (L.represents n x hx)
    rw [X_pow_dvd_iff.mp (mem_along.mp hy) n (Nat.lt_succ_self _)]
    exact P.represents_zero n L.exponent

theorem lift_term {n : ℕ} {x : T} (hx : x ∈ along e n) :
    L.onPieces.lift (term (along e) n x hx) = L.value n x hx :=
  OnPieces.lift_term L.onPieces _ _ _

def lowerRing : Gr (along e) →+* sections P.d :=
  ringOfTerms L.onPieces.lift
    (by
      rw [← term_one (along e) (mem_zero _ _), L.lift_term,
        L.value_eq_res _ P.g.one (by simp), map_one])
    (by
      intro n m x y hx hy
      rw [term_mul, L.lift_term, L.lift_term, L.lift_term]
      apply P.unique L.high (L.represents _ _ _)
      rw [map_mul, coeff_divisible_mul (mem_along.mp hx) (mem_along.mp hy)]
      exact P.represents_mul (L.represents n x hx) (L.represents m y hy))

theorem lowerRing_term {n : ℕ} {x : T} (hx : x ∈ along e n) :
    L.lowerRing (term (along e) n x hx) = L.value n x hx := L.lift_term hx

/-- The map to the actual punctured sections, linear over the ground field. -/
def lower : Gr (along e) →ₐ[K] sections P.d where
  __ := L.lowerRing
  commutes' c := by
    change L.lowerRing (algebraMap K (Gr (along e)) c) = algebraMap K (sections P.d) c
    have hc : algebraMap K R c ∈ P.g.piece 0 := by
      have hs := (P.g.piece 0).smul_mem c P.g.one
      rwa [Algebra.smul_def, mul_one] at hs
    rw [gr_algebraMap, L.lowerRing_term, L.value_eq_res _ hc (by rw [L.scalar, AlgHom.commutes])]
    exact (IsScalarTower.algebraMap_apply K R (sections P.d) c).symm

theorem lower_term {n : ℕ} {x : T} (hx : x ∈ along e n) :
    L.lower (term (along e) n x hx) = L.value n x hx := L.lift_term hx

theorem lower_term_rep {n : ℕ} {x : T} (hx : x ∈ along e n) :
    P.Represents n L.exponent ((e x).coeff n) (L.lower (term (along e) n x hx)) := by
  rw [L.lower_term]
  exact L.represents _ _ _

/-- An arbitrary finite sum of classes is detected, not only a single degree. -/
theorem lower_injective [IsDomain B] {i : ι} (hi : P.ev (P.d i) ≠ 0) :
    Function.Injective L.lower := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨p, rfl⟩ := grMk_surjective (along e) x
  rw [← sum_term (along e) p, map_sum] at hx
  have hrep (n : ℕ) := L.lower_term_rep (coeff_mem (along e) p n)
  have hzero := P.independent hi hrep hx
  apply (grMk_eq_zero_iff _ _).mpr
  intro n
  by_cases hn : n ∈ p.val.support
  · rw [mem_along, divisible_succ_iff (mem_along.mp (coeff_mem (along e) p n))]
    exact hzero n hn
  · rw [notMem_support_iff.mp hn]
    exact (along e _).zero_mem

end Clearing

namespace Curve

variable {A : Type} [CommRing A] [CharP A 2] [Algebra K A]
  {s : A →+* A} {m : Ideal A} [Fixes K s] (c : Curve K s m B) (h : Tangent s m)
  {r : ℕ} (det : c.DetectFrom h r) (z : ι → A) (hz : ∀ i, z i ∈ m)

/-- The cover on the cohomology algebra by principal opens of squares of
linear symbols. The denominators are represented by the actual norms. -/
def charts (det : c.DetectFrom h r) (z : ι → A) (hz : ∀ i, z i ∈ m) :
    Charts K (h.differential K).H B ι where
  g := h.grading K
  d i := h.normClass K (hz i)
  deg i := h.normClass_mem (hz i)
  ev := c.ev h
  threshold := r
  detect := det

/-- High-degree detection alone supplies the uniform clearing data. -/
def clearing (det : c.DetectFrom h r) (z : ι → A) (hz : ∀ i, z i ∈ m) :
    Clearing (c.charts h det z hz) c.E where
  exponent := r
  high := by change r ≤ 2 * r; omega
  clear n x hx i := c.clear_norm h det (by omega : r ≤ 2*r) hx (hz i)
  scalar k := by
    rw [tate_algebraMap, E_cls]
    change (c.family (algebraMap K A k)).coeff 0 = _
    rw [AlgHom.commutes]
    exact coeff_C_zero

variable [DecidableEq ι]

/-- Proposition (lower) with its coefficient formula and the actual Čech
section ring. A direction with nonzero velocity is needed for injectivity. -/
theorem lower_injective [IsDomain B] {i : ι} (hi : (c.family (z i)).coeff 1 ≠ 0) :
    Function.Injective (c.clearing h det z hz).lower := by
  apply Clearing.lower_injective (i := i)
  change c.ev h (h.normClass K (hz i)) ≠ 0
  rw [c.ev_normClass]
  exact pow_ne_zero _ hi

theorem lower_symbol {n : ℕ} (a : Frontier.Tate.fixedRing s) (ha : a.val ∈ m ^ n) :
    (c.clearing h det z hz).lower (term c.V n (cls s a) (c.F_le_V n (cls_mem_F ha))) =
      res (c.charts h det z hz).d (h.symbol K a ha) := by
  rw [Clearing.lower_term]
  exact Clearing.value_eq_res _ _ (h.symbol_mem K a ha) (c.ev_symbol h a ha)

/-- The kernel at the vertex is the only obstruction to detection of low
degrees. The equality `F = V` follows without a cokernel hypothesis. -/
theorem detect_of_vertex (inj : Function.Injective (res (c.charts h det z hz).d)) :
    c.DetectFrom h 0 := by
  intro _ _ _ ha he
  exact (c.charts h det z hz).detect_all inj ha he

end Curve
end
end CharTwo.Symbol
