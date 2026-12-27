import CharTwo.SymbolSections

/-!
# Independence of coefficients after gluing

For a finite homogeneous sum of cleared sections, one nonempty principal
open suffices to recover *all* its coefficients. No reducedness of the
ambient cohomology ring is used.
-/

namespace CharTwo.Symbol
open Vertex.Cover
set_option autoImplicit false
noncomputable section

variable {K R B ι : Type} [Field K] [CommRing R] [CommRing B]
  [Algebra K R] [Algebra K B]

namespace Grading
variable (g : Grading K R)

/-- Distinct homogeneous summands remain independent after a common shift. -/
theorem sum_zero {S : Finset ℕ} {a : ℕ → R} {m : ℕ}
    (ha : ∀ n, a n ∈ g.piece (n+m)) (h : ∑ n ∈ S, a n = 0) :
    ∀ n ∈ S, a n = 0 := by
  intro n hn
  have e := congrArg (g.proj (n+m)) h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem n hn, g.project _ (ha n),
    ite_eq_left rfl] at e
  · exact e
  · intro j _ hj
    rw [g.project _ (ha j), ite_eq_right (by omega)]

end Grading

namespace Charts
variable [DecidableEq ι] (P : Charts K R B ι)

def atPoint (i : ι) : sections P.d →+* Chart P.d {i} :=
  (Pi.evalRingHom (fun j => Chart P.d {j}) i).comp (sections P.d).val.toRingHom

theorem atPoint_apply (i : ι) (y : sections P.d) : P.atPoint i y = y.val i := rfl

theorem clear_sum_zero (i : ι) {S : Finset ℕ} {y : ℕ → sections P.d}
    {a : ℕ → R} {M : ℕ}
    (ha : ∀ n, (y n).val i * loc P.d {i} (P.d i) ^ M = loc P.d {i} (a n))
    (h : ∑ n ∈ S, y n = 0) : ∃ t : ℕ, P.d i ^ t * ∑ n ∈ S, a n = 0 := by
  have hc : loc P.d {i} (∑ n ∈ S, a n) = 0 := by
    rw [map_sum]
    have hs := congrArg (P.atPoint i) h
    rw [map_sum, map_zero] at hs
    simp only [← ha, ← atPoint_apply, ← Finset.sum_mul, hs, zero_mul]
  have hz := (zero_iff P.d {i} _).mp hc
  rwa [Finset.prod_singleton] at hz


/-- The coefficients of a zero sum are all zero. -/
theorem independent [IsDomain B] {i : ι} (hi : P.ev (P.d i) ≠ 0)
    {S : Finset ℕ} {M : ℕ} {y : ℕ → sections P.d} {f : ℕ → B}
    (hy : ∀ n, P.Represents n M (f n) (y n)) (h : ∑ n ∈ S, y n = 0) :
    ∀ n ∈ S, f n = 0 := by
  choose a ha ea ef using fun n => hy n i
  obtain ⟨t, ht⟩ := P.clear_sum_zero i ea h
  rw [mul_comm, Finset.sum_mul] at ht
  have hdeg (n : ℕ) : a n * P.d i ^ t ∈ P.g.piece (n + (2*M+2*t)) := by
    rw [← Nat.add_assoc]
    exact P.g.mul (ha n) (P.denom_pow i t)
  intro n hn
  have hz := congrArg P.ev (P.g.sum_zero hdeg ht n hn)
  rw [map_mul, map_pow, ef n, map_zero] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (pow_ne_zero _ hi))).resolve_right (pow_ne_zero _ hi)

/-- The only possible kernel of evaluation on a homogeneous class is
supported at the vertex, without imposing a degree bound on that class. -/
theorem kernel_vertex {a : R} {n : ℕ} (ha : a ∈ P.g.piece n) (he : P.ev a = 0) :
    res P.d a = 0 := by
  apply (res_ker P.d a).mpr
  intro i
  refine ⟨P.threshold, ?_⟩
  rw [mul_comm]
  apply P.detect _ (by omega) _ (P.g.mul ha (P.denom_pow i P.threshold))
  rw [map_mul, he, zero_mul]

theorem detect_all (inj : Function.Injective (res P.d)) {a : R} {n : ℕ}
    (ha : a ∈ P.g.piece n) (he : P.ev a = 0) : a = 0 :=
  inj ((P.kernel_vertex ha he).trans (map_zero _).symm)

end Charts
end
end CharTwo.Symbol
