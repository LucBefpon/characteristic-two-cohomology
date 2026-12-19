import CharTwo.SymbolClearing
import CharTwo.VertexCover

/-!
# Homogeneous fractions on the actual principal-open cover

Let `R` be a graded algebra evaluated in a ring `B`. Assume only that the
evaluation detects homogeneous elements from a specified degree onward.
After clearing by a common power of degree-two denominators, agreement in
`B` then implies *literal* agreement of cross products in `R`. This
constructs compatible fractions in the equalizer of the localizations.
-/

namespace CharTwo.Symbol
open Vertex.Cover
set_option autoImplicit false
noncomputable section

variable {K R B ι : Type} [Field K] [CommRing R] [CommRing B]
  [Algebra K R] [Algebra K B]

/-- The grading operations used by the fraction argument. -/
structure Grading (K R : Type) [Field K] [CommRing R] [Algebra K R] where
  piece : ℕ → Submodule K R
  one : 1 ∈ piece 0
  mul : ∀ {n m a b}, a ∈ piece n → b ∈ piece m → a * b ∈ piece (n+m)
  proj : ℕ → R →+ R
  project : ∀ q {n x}, x ∈ piece n → proj q x = if q = n then x else 0

namespace Grading
variable (g : Grading K R)

theorem pow {q : ℕ} {x : R} (hx : x ∈ g.piece q) (n : ℕ) :
    x ^ n ∈ g.piece (q*n) := by
  induction n with
  | zero => rw [pow_zero, Nat.mul_zero]; exact g.one
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact g.mul ih hx

end Grading

namespace Tangent
variable {A : Type} [CommRing A] [Algebra K A] [CharP A 2]
  {s : A →+* A} {m : Ideal A} [Fixes K s] (h : Tangent s m)

theorem piece_mul {i j : ℕ} {a b : (h.differential K).H}
    (ha : a ∈ h.piece K i) (hb : b ∈ h.piece K j) : a * b ∈ h.piece K (i+j) := by
  obtain ⟨x, hx, rfl⟩ := (h.mem_piece K).mp ha
  obtain ⟨y, hy, rfl⟩ := (h.mem_piece K).mp hb
  obtain ⟨u, hu, eu⟩ := (mem_grade K _).mp hx
  obtain ⟨v, hv, ev⟩ := (mem_grade K _).mp hy
  apply (h.mem_piece K).mpr
  refine ⟨x * y, (mem_grade K _).mpr ?_, map_mul _ _ _⟩
  exact ⟨_, _, (term_mul _ hu hv).symm.trans (congrArg₂ (· * ·) eu ev)⟩

def grading (K : Type) [Field K] [Algebra K A] [Fixes K s] :
    Grading K (h.differential K).H where
  piece := h.piece K
  one := (h.symbol_one K) ▸ h.symbol_mem K 1 (mem_zero (adic m) _)
  mul := h.piece_mul
  proj := h.classProj K
  project := h.classProj_piece K

end Tangent

/-- Data for the graded puncture, including high-degree detection. -/
structure Charts (K R B ι : Type) [Field K] [CommRing R] [CommRing B]
    [Algebra K R] [Algebra K B] where
  g : Grading K R
  d : ι → R
  deg : ∀ i, d i ∈ g.piece 2
  ev : R →ₐ[K] B
  threshold : ℕ
  detect : ∀ n ≥ threshold, ∀ a ∈ g.piece n, ev a = 0 → a = 0

namespace Charts
variable (P : Charts K R B ι)

theorem detect_eq {n : ℕ} (hn : P.threshold ≤ n) {a b : R}
    (ha : a ∈ P.g.piece n) (hb : b ∈ P.g.piece n) (he : P.ev a = P.ev b) : a = b := by
  apply sub_eq_zero.mp
  exact P.detect n hn _ ((P.g.piece n).sub_mem ha hb) (by rw [map_sub, he, sub_self])

theorem denom_pow (i : ι) (n : ℕ) : P.d i ^ n ∈ P.g.piece (2*n) :=
  P.g.pow (P.deg i) n

theorem single_unit (i : ι) : IsUnit (loc P.d {i} (P.d i)) := by
  exact isUnit_of_dvd_unit (map_dvd (loc P.d {i}) (by rw [Finset.prod_singleton]))
    (chart_unit P.d {i})

theorem overlap_unit {i : ι} {s : Finset ι} (hi : i ∈ s) :
    IsUnit (loc P.d s (P.d i)) := by
  have h := unit_of_subset P.d (Finset.singleton_subset_iff.mpr hi)
  rwa [Finset.prod_singleton] at h

/-- Cross-products of cleared numerators agree already in the original
ring. There is no assumption that the `d i` are regular. -/
theorem cross {n M N : ℕ} (hM : P.threshold ≤ 2*M) (i j : ι) {a b : R} {f : B}
    (ha : a ∈ P.g.piece (n + 2*M)) (hb : b ∈ P.g.piece (n + 2*N))
    (ea : P.ev a = f * P.ev (P.d i) ^ M)
    (eb : P.ev b = f * P.ev (P.d j) ^ N) : a * P.d j ^ N = b * P.d i ^ M := by
  have h₁ := P.g.mul ha (P.denom_pow j N)
  have h₂ := P.g.mul hb (P.denom_pow i M)
  rw [show n + 2*N + 2*M = n + 2*M + 2*N by omega] at h₂
  apply P.detect_eq (by omega) h₁ h₂
  rw [map_mul, map_mul, map_pow, map_pow, ea, eb, mul_right_comm]

variable [DecidableEq ι]

/-- The section `y` represents the prescribed coefficient `f` in degree `n`,
with a common clearing power `M`. -/
def Represents (n M : ℕ) (f : B) (y : sections P.d) : Prop :=
  ∀ i, ∃ a ∈ P.g.piece (n+2*M),
    y.val i * loc P.d {i} (P.d i) ^ M = loc P.d {i} a ∧
    P.ev a = f * P.ev (P.d i) ^ M

theorem ratio_eq {C : Type} [CommRing C] (l : R →+* C) {u v a b : R} {x y : C}
    {M N : ℕ} (hu : IsUnit (l u)) (hv : IsUnit (l v))
    (hx : x * l u ^ M = l a) (hy : y * l v ^ N = l b) (he : a * v ^ N = b * u ^ M) :
    x = y := by
  apply (hv.pow N).mul_right_cancel
  apply (hu.pow M).mul_right_cancel
  rw [mul_right_comm, hx, hy, ← map_pow, ← map_pow, ← map_mul, ← map_mul, he]

omit [DecidableEq ι] in
theorem fraction (i : ι) (a : R) (M : ℕ) : ∃ y : Chart P.d {i},
    y * loc P.d {i} (P.d i) ^ M = loc P.d {i} a := by
  obtain ⟨u, hu⟩ := (P.single_unit i).pow M
  exact ⟨loc P.d {i} a * (↑u⁻¹ : Chart P.d {i}), by
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]⟩

omit [DecidableEq ι] in
theorem fraction_change {i : ι} {s : Finset ι} (hi : {i} ⊆ s)
    {y : Chart P.d {i}} {a : R} {M : ℕ}
    (hy : y * loc P.d {i} (P.d i) ^ M = loc P.d {i} a) :
    Vertex.Cover.change P.d (s := {i}) (t := s) hi y * loc P.d s (P.d i) ^ M = loc P.d s a := by
  have he := congrArg (Vertex.Cover.change P.d (s := {i}) (t := s) hi) hy
  rwa [map_mul, map_pow, change_loc, change_loc] at he

theorem glue {n M : ℕ} (hM : P.threshold ≤ 2*M) {f : B}
    (h : ∀ i, ∃ a ∈ P.g.piece (n+2*M), P.ev a = f * P.ev (P.d i) ^ M) :
    ∃ y : sections P.d, P.Represents n M f y := by
  choose a ha ea using h
  let y : ∀ i, Chart P.d {i} := fun i => Classical.choose (P.fraction i (a i) M)
  have hy (i : ι) : y i * loc P.d {i} (P.d i) ^ M = loc P.d {i} (a i) :=
    Classical.choose_spec (P.fraction i (a i) M)
  have agree : Compatible P.d y := by
    intro i j
    have hi : i ∈ ({i,j} : Finset ι) := by simp
    have hj : j ∈ ({i,j} : Finset ι) := by simp
    exact ratio_eq (loc P.d {i,j}) (P.overlap_unit hi) (P.overlap_unit hj)
      (P.fraction_change (i := i) (s := {i,j}) (Finset.singleton_subset_iff.mpr hi) (hy i))
      (P.fraction_change (i := j) (s := {i,j}) (Finset.singleton_subset_iff.mpr hj) (hy j))
      (P.cross hM i j (ha i) (ha j) (ea i) (ea j))
  exact ⟨⟨y, agree⟩, fun i => ⟨a i, ha i, hy i, ea i⟩⟩

theorem unique {n M N : ℕ} (hM : P.threshold ≤ 2*M) {f : B} {y z : sections P.d}
    (hy : P.Represents n M f y) (hz : P.Represents n N f z) : y = z := by
  apply Subtype.ext
  funext i
  obtain ⟨a, ha, hya, ea⟩ := hy i
  obtain ⟨b, hb, hzb, eb⟩ := hz i
  exact ratio_eq (loc P.d {i}) (P.single_unit i) (P.single_unit i) hya hzb
    (P.cross hM i i ha hb ea eb)

theorem represents_res {n : ℕ} {a : R} (ha : a ∈ P.g.piece n) (M : ℕ) :
    P.Represents n M (P.ev a) (res P.d a) := by
  intro i
  refine ⟨_, P.g.mul ha (P.denom_pow i M), ?_, ?_⟩
  · rw [res_apply, map_mul, map_pow]
  · rw [map_mul, map_pow]

theorem represents_zero (n M : ℕ) : P.Represents n M 0 0 := by
  intro i
  refine ⟨0, (P.g.piece _).zero_mem, ?_, ?_⟩
  · change (0 : Chart P.d {i}) * _ = _
    rw [zero_mul, map_zero]
  · rw [map_zero, zero_mul]

theorem represents_add {n M : ℕ} {f g : B} {y z : sections P.d}
    (hy : P.Represents n M f y) (hz : P.Represents n M g z) :
    P.Represents n M (f+g) (y+z) := by
  intro i
  obtain ⟨a, ha, hya, ea⟩ := hy i
  obtain ⟨b, hb, hzb, eb⟩ := hz i
  refine ⟨a+b, (P.g.piece _).add_mem ha hb, ?_, ?_⟩
  · change (y.val i + z.val i) * _ = _
    rw [add_mul, hya, hzb, map_add]
  · rw [map_add, ea, eb, add_mul]

theorem represents_mul {n m M N : ℕ} {f g : B} {y z : sections P.d}
    (hy : P.Represents n M f y) (hz : P.Represents m N g z) :
    P.Represents (n+m) (M+N) (f*g) (y*z) := by
  intro i
  obtain ⟨a, ha, hya, ea⟩ := hy i
  obtain ⟨b, hb, hzb, eb⟩ := hz i
  refine ⟨a*b, ?_, ?_, ?_⟩
  · rw [show n+m+2*(M+N) = n+2*M+(m+2*N) by omega]
    exact P.g.mul ha hb
  · change (y.val i * z.val i) * _ = _
    rw [pow_add, mul_mul_mul_comm, hya, hzb, map_mul]
  · rw [map_mul, ea, eb, pow_add, mul_mul_mul_comm]

end Charts
end
end CharTwo.Symbol
