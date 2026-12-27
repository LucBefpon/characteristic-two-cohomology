import CharTwo.VertexOrbitOpenBase
import Mathlib.Order.PiLex
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite leading exponents and a well-founded monomial order

A lexicographic extension of componentwise comparison in finitely many
natural coordinates is well founded. Componentwise comparison gives a
finite coinitial subset of any family of exponents.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
variable {I A B : Type} [Fintype I] [LinearOrder I] [CommRing A] [CommRing B] [Algebra B A]

theorem exponent_wf :
    WellFounded (fun x y : I → ℕ => toLex x < toLex y) := by
  let : WellQuasiOrderedLE (Lex (I → ℕ)) := ⟨by
    intro f
    obtain ⟨m,n,hm,h⟩ := WellQuasiOrderedLE.wqo (fun n => ofLex (f n))
    exact ⟨m,n,hm,Pi.toLex_monotone h⟩⟩
  exact InvImage.wf toLex wellFounded_lt

omit [LinearOrder I] in
theorem finite_leading (P : (I → ℕ) → Prop) :
    ∃ J : Finset (I → ℕ), (∀ i ∈ J, P i) ∧ ∀ j, P j → ∃ i ∈ J, i ≤ j := by
  classical
  let S := {x | P x ∧ ∀ y, P y → y ≤ x → x ≤ y}
  have ha : IsAntichain (· ≤ ·) S := by
    intro x hx y hy hn hxy
    exact hn (le_antisymm hxy (hy.2 _ hx.1 hxy))
  let h := WellQuasiOrderedLE.finite_of_isAntichain ha
  refine ⟨h.toFinset,(fun x hx => (h.mem_toFinset.mp hx).1),?_⟩
  intro j hj
  let T := {x | P x ∧ x ≤ j}
  have ht : T.Nonempty := ⟨j,hj,le_rfl⟩
  let i := wellFounded_lt.min T ht
  have hi : i ∈ T := wellFounded_lt.min_mem _ _
  refine ⟨i,h.mem_toFinset.mpr ⟨hi.1,?_⟩,hi.2⟩
  intro y hy hyi
  by_contra hn
  exact wellFounded_lt.not_lt_min T (x := y) ⟨hy,hyi.trans hi.2⟩
    (lt_of_le_not_ge hyi hn)

omit [LinearOrder I] in
def monomial (v : I → A) (e : I → ℕ) : A := ∏ i, v i ^ e i

omit [LinearOrder I] in
theorem monomial_add (v : I → A) (e f : I → ℕ) :
    monomial v (e+f) = monomial v e * monomial v f := by
  simp only [monomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

omit [LinearOrder I] in
theorem monomial_single [DecidableEq I] (v : I → A) (i : I) :
    monomial v (Pi.single i 1) = v i := by
  rw [monomial,Finset.prod_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same,pow_one]
  exact fun j _ hji => by rw [Pi.single_eq_of_ne hji,pow_zero]

omit [LinearOrder I] in
theorem monomial_span (v : I → A) (h : Function.Surjective (MvPolynomial.aeval (R := B) v)) :
    Submodule.span B (Set.range (monomial v)) = ⊤ := by
  classical
  let M := Submodule.span B (Set.range (monomial v))
  apply eq_top_iff.mpr
  intro x hx
  clear hx
  obtain ⟨p,rfl⟩ := h x
  change MvPolynomial.aeval v p ∈ M
  induction p using MvPolynomial.induction_on with
  | C b =>
    rw [MvPolynomial.aeval_C]
    have h_one : (1 : A) ∈ M := Submodule.subset_span ⟨0,by simp [monomial]⟩
    simpa only [Algebra.smul_def,mul_one] using M.smul_mem b h_one
  | add p q hp hq => rw [map_add]; exact M.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.aeval_X,←monomial_single v i]
    generalize MvPolynomial.aeval v p = y at hp ⊢
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e,rfl⟩ := hx
      rw [←monomial_add]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => rw [zero_mul]; exact M.zero_mem
    | add _ _ _ _ hm hn => rw [add_mul]; exact M.add_mem hm hn
    | smul c _ _ hx => rw [smul_mul_assoc]; exact M.smul_mem c hx

end
end CharTwo.OrbitOpen
