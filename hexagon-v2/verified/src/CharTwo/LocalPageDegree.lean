import CharTwo.LocalWeighted

/-!
# The second-page identification is graded

The outer variables have degree two. A coefficient of a monomial of
outer exponent a must have cohomological degree n - 2|a|, and it must
vanish entirely when 2|a| exceeds n.
-/

namespace CharTwo.Local
noncomputable section
open MvPolynomial
variable {I J K κ : Type} [Field K] [CharP K 2]

theorem Split.inDegree_sum {ι : Type} [Finite ι] (P : Split ι K) (n : ℕ)
    (s : Finset κ) (f : κ → P.E₂) (hf : ∀ i ∈ s, P.InDegree n (f i)) :
    P.InDegree n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0, isHomogeneous_zero _ _ _, P.closed_zero, P.pageClass_zero⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, hc, he⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨y, hy, hd, hh⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨x+y, hx.add hy, P.closed_add hc hd, ?_⟩
    rw [P.pageClass_add hc hd, he, hh, Finset.sum_insert hi]

/-- The grading on the polynomial algebra over cohomology with the
new indeterminates assigned degree two. -/
def Weighted (D : Differential K (Q J K)) (n : ℕ) (p : MvPolynomial I D.H) : Prop :=
  ∀ a, p.coeff a ≠ 0 → ∃ k, 2 * Finsupp.degree a + k = n ∧
    p.coeff a ∈ D.piece (homogeneousSubmodule J K k)

namespace Pairs.Model
variable {P : Split (Slots I J) K} {D : Differential K (Q J K)} (M : Model P D)
    [Finite I] [Finite J]

omit [Finite J] in
theorem weighted_of_degree {n : ℕ} {x : P.E₂} (hx : P.InDegree n x) :
    Weighted D n (M.equiv x) := by
  obtain ⟨f, hf, hc, rfl⟩ := hx
  rw [P.pageClass_eq hc]
  intro a ha
  let z := Polynomial.coefficientCycle I D (M.representative f hc) a
  have hcoe : z.val = (restrict f).coeff (a+a) := by
    rw [← M.representative_restrict f hc, double_coeff]
    rfl
  have hne : (restrict f).coeff (a+a) ≠ 0 := by
    intro hz
    have he : z = 0 := Subtype.ext (hcoe.trans hz)
    exact ha ((M.equiv_coeff f hc a).trans ((congrArg D.cls he).trans (map_zero _)))
  obtain ⟨k, hk, hh⟩ := restrict_coeff_homogeneous hf (a+a) hne
  rw [map_add, ← two_mul] at hk
  exact ⟨k, hk, D.mem_piece.mpr
    ⟨z, (mem_homogeneousSubmodule _ _).mpr (hcoe.symm ▸ hh), (M.equiv_coeff f hc a).symm⟩⟩

include M in
omit [Finite J] in
theorem closed_of_poly (p : Rep I J K) (hp : p ∈ (Polynomial.extension I D).cycles) :
    P.Closed (embed p) := by
  apply (P.closed_iff (d_embed M.toPaired p)).mpr
  change P.induced.d (M.firstEquiv p) = 0
  rw [M.first_chain, (Differential.mem_cycles _ _).mp hp, map_zero]

omit [Finite J] in
theorem mono_degree (a : I →₀ ℕ) {k : ℕ} {c : D.H}
    (hc : c ∈ D.piece (homogeneousSubmodule J K k)) :
    P.InDegree (2 * Finsupp.degree a + k) (M.equiv.symm (monomial a c)) := by
  classical
  obtain ⟨z, hz, rfl⟩ := D.mem_piece.mp hc
  let p : Rep I J K := monomial a z.val
  have hp : p ∈ (Polynomial.extension I D).cycles := by
    rw [Differential.mem_cycles, Polynomial.extension_monomial, D.d_cycle, map_zero]
  have he := M.closed_of_poly p hp
  refine ⟨embed p, embed_homogeneous _ ((mem_homogeneousSubmodule _ _).mp hz), he, ?_⟩
  rw [P.pageClass_eq he, AlgEquiv.eq_symm_apply]
  have hval : (M.representative (embed p) he).val = p :=
    double_injective ((M.representative_restrict _ he).trans (restrict_embed p))
  apply MvPolynomial.ext
  intro b
  rw [M.equiv_coeff, coeff_monomial]
  let w := Polynomial.coefficientCycle I D (M.representative (embed p) he) b
  have hw : w.val = if a = b then z.val else 0 := by
    rw [Polynomial.coefficientCycle_val, hval, coeff_monomial]
  split
  next h =>
    rw [ite_eq_left h] at hw
    exact congrArg D.cls (Subtype.ext hw)
  next h =>
    rw [ite_eq_right h] at hw
    exact (congrArg D.cls (show w = 0 from Subtype.ext hw)).trans (map_zero _)

theorem degree_of_weighted {n : ℕ} {p : MvPolynomial I D.H} (hp : Weighted D n p) :
    P.InDegree n (M.equiv.symm p) := by
  rw [p.as_sum, map_sum]
  apply P.inDegree_sum
  intro a ha
  obtain ⟨k, hk, h⟩ := hp a (mem_support_iff.mp ha)
  rw [← hk]
  exact M.mono_degree a h

theorem degree_iff (n : ℕ) (x : P.E₂) :
    P.InDegree n x ↔ Weighted D n (M.equiv x) :=
  ⟨M.weighted_of_degree, fun h => (M.equiv.symm_apply_apply x) ▸ M.degree_of_weighted h⟩

end Pairs.Model
end
end CharTwo.Local
