import CharTwo.VertexParameters

/-!
# Vanishing by a shifted parameter basis

A sufficiently high homogeneous piece is contained in the ideal of any
fixed powers of the parameters. Therefore the other coordinates really
are redundant. Combining this with the Koszul stage calculation gives a
primitive on the original principal cover.
-/

noncomputable section
namespace CharTwo.Vertex.Stage

open MvPolynomial Cover
set_option autoImplicit false
variable {ι K B R : Type} [Field K] [CommRing R] {r : ι → R}
    {H : ℤ → R → Prop} {J : Finset ι} {m p : ℕ} {q : ℤ}

theorem DegreeRules.pow (h : DegreeRules r H) (i : ι) (n : ℕ) :
    H (2 * (n : ℤ)) (r i ^ n) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    rw [pow_succ,show 2 * ((n+1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega]
    exact h.mul ih (h.coord i)

namespace Parameters

variable (A : Parameters K B r H J)

include A in
theorem twice [CharP K 2] (x : R) : x + x = 0 := by
  let : CharP (Poly ↥J K) 2 := charP_of_injective_ringHom (C_injective ↥J K) 2
  apply A.coord.injective
  rw [map_add,map_zero]
  exact funext fun b => CharTwo.add_self_eq_zero _

section
variable [DecidableEq B]

/-- The inclusion of a single polynomial coordinate. -/
def place (b : B) : Poly ↥J K →+ R :=
  AddMonoidHom.mk' (fun f => A.coord.symm (fun j => if j = b then f else 0)) (by
    intro f g
    rw [← map_add]
    apply congrArg A.coord.symm
    funext j
    rw [Pi.add_apply]
    split <;> simp)

theorem place_apply (b j : B) (f : Poly ↥J K) :
    A.coord (A.place b f) j = if j = b then f else 0 := by
  change A.coord (A.coord.symm _) j = _
  rw [A.coord.apply_symm_apply]

theorem place_pow (b : B) (i : ↥J) (n : ℕ) (f : Poly ↥J K) :
    A.place b (X i ^ n * f) = r i ^ n * A.place b f := by
  apply A.coord.injective
  funext j
  rw [A.times_pow,A.place_apply,A.place_apply]
  split <;> simp

theorem place_large (b : B) (a : ↥J →₀ ℕ) (c : K) (i : ↥J) (ha : 2*m ≤ a i) :
    A.place b (monomial a c) ∈ Ideal.span (powers r m '' (J : Set ι)) := by
  have hle := Finsupp.single_le_iff.mpr ha
  have he : monomial a c = X i ^ (2*m) * monomial (a - Finsupp.single i (2*m)) c := by
    rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul,add_tsub_cancel_of_le hle]
  rw [he,A.place_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.val,i.property,rfl⟩)

theorem sum_place [Fintype B] (x : R) :
    ∑ b, A.place b (A.coord x b) = x := by
  apply A.coord.injective
  rw [map_sum]
  funext j
  rw [Finset.sum_apply]
  simp only [A.place_apply, Fintype.sum_ite_eq]

end

variable [Fintype B]
include A

/-- All monomials in a sufficiently high degree have a large parameter
exponent. This also covers zero parameters, in which case the positive
pieces are zero. -/
theorem high_degree_mem {x : R} (hx : H q x)
    (hq : 2 * (J.card : ℤ) * (2*m - 1) + J.card < q) :
    x ∈ Ideal.span (powers r m '' (J : Set ι)) := by
  classical
  rw [← A.sum_place x]
  apply Ideal.sum_mem
  intro b _
  rw [(A.coord x b).as_sum,map_sum]
  apply Ideal.sum_mem
  intro a ha
  have hp : ∃ i : ↥J, 2*m ≤ a i := by
    by_contra hn
    have hsmall := small_degree (m := m) (a := a) (fun i => lt_of_not_ge (fun he => hn ⟨i,he⟩))
    rw [Fintype.card_coe] at hsmall
    have he := A.graded hx b a (mem_support_iff.mp ha)
    have hw : (A.weight b : ℤ) ≤ J.card := Int.ofNat_le.mpr (A.bound b)
    linarith
  obtain ⟨i,hi⟩ := hp
  exact A.place_large _ _ _ i hi

theorem redundant (h : DegreeRules r H) : Redundant r J := by
  intro m
  refine ⟨m * J.card + 1,?_⟩
  intro i _
  apply A.high_degree_mem (h.pow i (2 * (m * J.card + 1)))
  push_cast
  have : 0 ≤ (J.card : ℤ) := by omega
  linarith

theorem primitive [CharP K 2] [Fintype ι] [DecidableEq ι] (h : DegreeRules r H)
    (hq : 0 < ((p+1 : ℕ) : ℤ) + q) {a : Family r}
    (ha : Homogeneous r (ChartDegree r H) (p+1) q a) (hz : coboundary r a = 0) :
    ∃ b, (∀ s : Finset ι, s.card ≠ p → b s = 0) ∧ a = coboundary r b :=
  solve A.twice h (A.redundant h) ha hz fun _ _ => A.core hq

end Parameters
end CharTwo.Vertex.Stage
