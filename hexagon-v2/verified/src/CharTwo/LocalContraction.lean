import CharTwo.LocalPairs

/-!
# Contract one linear pair

For a linear cycle f put e = f + u ∂ᵤf and set v = 0 in e.
Then e = e₀ + vg and the cycle equation gives d₀g = ∂ᵤf.
Consequently f differs from e₀ by the exact term d₀(ug).
This argument keeps all remaining pairs as parameters.
-/

namespace CharTwo.Local.Pairs
noncomputable section
open MvPolynomial
variable {I J K : Type} [Field K] [CharP K 2]
local notation "A" => Q (Slots I J) K

def evenPart (i : I) : Q (Slots I J) K →ₗ[K] Q (Slots I J) K :=
  LinearMap.id + (LinearMap.mulLeft K (X (u i))).comp (pderiv (u i)).toLinearMap

def project (i : I) : Q (Slots I J) K →ₗ[K] Q (Slots I J) K :=
  (reset i).toLinearMap.comp (evenPart i)

omit [CharP K 2] in
theorem evenPart_apply (i : I) (f : A) :
    evenPart i f = f + X (u i) * pderiv (u i) f := rfl

omit [CharP K 2] in
theorem project_apply (i : I) (f : A) :
    project i f = reset i (evenPart i f) := rfl

theorem partial_even (i : I) (f : A) : pderiv (u i) (evenPart i f) = 0 := by
  rw [evenPart_apply, map_add, Derivation.leibniz, partial_sq, pderiv_X_self,
    smul_zero, smul_eq_mul, mul_one, zero_add, twice K]

variable {P : Split (Slots I J) K} (h : Paired P)
include h

omit [CharP K 2] in
theorem even_d (i : I) {f : A} (hf : P.d₀ f = 0) :
    P.d₀ (evenPart i f) = X (v i) * pderiv (u i) f := by
  rw [evenPart_apply, map_add, Derivation.leibniz, ← commutes h, hf, map_zero, h.du,
    smul_zero, zero_add, zero_add, smul_eq_mul, mul_comm]

theorem project_cycle (i : I) {f : A} (hf : P.d₀ f = 0) : P.d₀ (project i f) = 0 := by
  rw [project_apply, reset_d h, even_d h i hf, partial_even, map_mul, reset_v, zero_mul,
    map_zero, mul_zero, add_zero]

theorem project_exact (i : I) {f : A} (hf : P.d₀ f = 0) :
    ∃ y, P.d₀ y = f - project i f := by
  obtain ⟨g, hg⟩ := reset_div i (evenPart i f)
  change evenPart i f = project i f + X (v i) * g at hg
  have hd := congrArg P.d₀ hg
  rw [even_d h i hf, map_add, project_cycle h i hf, zero_add, Derivation.leibniz, h.dv,
    smul_zero, add_zero, smul_eq_mul] at hd
  have he := mul_left_cancel₀ (X_ne_zero _) hd
  refine ⟨X (u i) * g, ?_⟩
  rw [Derivation.leibniz, h.du, smul_eq_mul, smul_eq_mul, ← he, mul_comm g, eq_sub_iff_add_eq,
    add_assoc, add_comm (X (v i) * g), ← hg, evenPart_apply, add_left_comm, twice K, add_zero]

omit h

/-- The monomial passes the projection exactly when v is absent and
the exponent of u is even. -/
def Good (i : I) (a : Slots I J →₀ ℕ) : Prop := a (v i) = 0 ∧ Even (a (u i))

theorem evenPart_monomial (i : I) (a : Slots I J →₀ ℕ) (c : K) :
    evenPart i (monomial a c) =
      if Even (a (u i)) then monomial a c else 0 := by
  rw [evenPart_apply, pderiv_monomial, CharP.cast_eq_mod K 2]
  split
  next he =>
    rw [Nat.even_iff.mp he, Nat.cast_zero, mul_zero, map_zero, mul_zero, add_zero]
  next he =>
    have ha : a (u i) % 2 = 1 := by rw [Nat.even_iff] at he; omega
    have hb : Finsupp.single (u i) 1 ≤ a := Finsupp.single_le_iff.mpr (by omega)
    rw [ha, Nat.cast_one, mul_one, X, monomial_mul_monomial, add_tsub_cancel_of_le hb,
      one_mul, twice K]

omit [CharP K 2] in
theorem reset_monomial (i : I) (a : Slots I J →₀ ℕ) (c : K) :
    reset i (monomial a c) =
      if a (v i) = 0 then monomial a c else 0 := by
  split
  next hv =>
    rw [monomial_eq, map_mul, reset_C]
    congr 1
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_congr rfl fun j hj => by
      have hne : j ≠ v i := fun h => Finsupp.mem_support_iff.mp hj (h ▸ hv)
      rw [map_pow, reset_other _ hne]
  next hv =>
    have hb : Finsupp.single (v i) 1 ≤ a := Finsupp.single_le_iff.mpr (by omega)
    have he : monomial a c = X (v i) * monomial (a - Finsupp.single (v i) 1) c := by
      rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hb]
    rw [he, map_mul, reset_v, zero_mul]

open Classical in
theorem project_monomial (i : I) (a : Slots I J →₀ ℕ) (c : K) :
    project i (monomial a c) = if Good i a then monomial a c else 0 := by
  rw [project_apply, evenPart_monomial]
  split
  next he => simp only [reset_monomial, Good, he, and_true]
  next he => simp only [map_zero, Good, he, and_false, ite_false]

end
end CharTwo.Local.Pairs
