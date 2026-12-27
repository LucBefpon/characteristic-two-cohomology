import SchemeMarkedPolynomial

/-!
# The full polynomial tangent ring at the localized origin

The algebra equivalence is induced by the projection and the affine
coordinates. All orders refer to ordinary maximal ideals in local rings.
-/
namespace SchemeMarked
noncomputable section
open CharTwo.Symbol PhaseTwo.Multiplicity PhaseTwo.Manuscript.Local
open MvPolynomial IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable (x : R →ₐ[K] K) (n : ℕ)
local notation "Poly" => MvPolynomial (Fin n) R
local notation "Dg" => (Fin n →₀ ℕ)
local notation "m" => RingHom.ker x
local notation "M" => RingHom.ker (origin x n)
local notation "J" => maximalIdeal (Stalk x)
local notation "L" => maximalIdeal (Stalk (origin x n))

private theorem hit_exact (d : Dg) {a : R} {q j : ℕ} (ha : a ∈ adic m j)
    (he : j + d.degree = q) :
    ∃ h : monomial d a ∈ adic M q, term (adic M) q (monomial d a) h ∈ (extendSymbols x n).range := by
  subst q
  obtain ⟨h, e⟩ := extendSymbols_monomial x n d ha
  exact ⟨h, _, e⟩

private theorem hit_monomial (d : Dg) {a : R} {q : ℕ} (ha : a ∈ adic m (q - d.degree)) :
    ∃ h : monomial d a ∈ adic M q, term (adic M) q (monomial d a) h ∈ (extendSymbols x n).range := by
  by_cases hd : d.degree ≤ q
  · exact hit_exact x n d ha (Nat.sub_add_cancel hd)
  obtain ⟨h, _⟩ := extendSymbols_monomial x n d ha
  have ht : monomial d a ∈ adic M (q + 1) :=
    Ideal.pow_le_pow_right (show q + 1 ≤ q - d.degree + d.degree by omega) h
  have hq : monomial d a ∈ adic M q := Ideal.pow_le_pow_right (Nat.le_succ q) ht
  refine ⟨hq, ?_⟩
  rw [(term_eq_zero_iff (adic M) hq).mpr ht]
  exact Subalgebra.zero_mem _

theorem extendSymbols_surjective : Function.Surjective (extendSymbols x n) := by
  intro z
  change z ∈ (extendSymbols x n).range
  induction z using gr_induction _ with
  | zero => exact Subalgebra.zero_mem _
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb
  | hom q p hp =>
    let P (b : Poly) := ∃ h : b ∈ adic M q, term (adic M) q b h ∈ (extendSymbols x n).range
    have h0 : P 0 := by
      refine ⟨Ideal.zero_mem _, ?_⟩
      rw [term_zero]
      exact Subalgebra.zero_mem _
    have hAdd : ∀ a b, P a → P b → P (a+b) := by
      rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
      exact ⟨_, term_add _ ha hb ▸ Subalgebra.add_mem _ ea eb⟩
    have h : P p := by
      rw [p.as_sum]
      exact Finset.sum_induction _ P hAdd h0 fun d _ =>
        hit_monomial x n d (Formal.order_coeff hp d)
    exact h.choose_spec

def affineSymbols : MvPolynomial (Fin n) (Tangent m) ≃ₐ[K] Tangent M :=
  AlgEquiv.ofBijective _ ⟨extendSymbols_injective x n, extendSymbols_surjective x n⟩

def affineCone : MvPolynomial (Fin n) (Tangent J) ≃ₐ[K] Tangent L :=
  (MvPolynomial.mapAlgEquiv (Fin n) (coneAt x).symm).trans
    ((affineSymbols x n).trans (coneAt (origin x n)))

theorem affineCone_apply (p : MvPolynomial (Fin n) (Tangent m)) :
    affineCone x n (MvPolynomial.mapAlgEquiv (Fin n) (coneAt x) p) =
      coneAt (origin x n) (extendSymbols x n p) := by
  rw [affineCone, AlgEquiv.trans_apply, ← MvPolynomial.mapAlgEquiv_symm,
    AlgEquiv.symm_apply_apply]
  rfl

theorem affineCone_X (i : Fin n) :
    ∃ h : Germ.η (origin x n) (X i) ∈ adic L 1,
      affineCone x n (X i) = term (adic L) 1 (Germ.η (origin x n) (X i)) h := by
  have he := affineCone_apply x n (X i)
  rw [MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_X, extendSymbols_X, symbolX,
    coneAt_term] at he
  exact ⟨_, he⟩

theorem affineCone_C (z : Tangent J) :
    affineCone x n (C z) = localized (gradedArrow (pointed_constant x n)) z := by
  obtain ⟨a, rfl⟩ := (coneAt x).surjective z
  have he := affineCone_apply x n (C a)
  rw [MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_C, extendSymbols_C] at he
  exact he.trans (localized_square (u := gradedArrow (pointed_constant x n)) a).symm

theorem affineCone_monomial (d : Dg) {q : ℕ} {a : R} (ha : a ∈ adic m q) :
    ∃ h : Germ.η (origin x n) (monomial d a) ∈ adic L (q + d.degree),
      affineCone x n (monomial d (coneAt x (term (adic m) q a ha))) =
        term (adic L) (q + d.degree) (Germ.η (origin x n) (monomial d a)) h := by
  have he := affineCone_apply x n (monomial d (term (adic m) q a ha))
  obtain ⟨h, hb⟩ := extendSymbols_monomial x n d ha
  rw [MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_monomial, hb, coneAt_term (origin x n)] at he
  exact ⟨_, he⟩

end
end SchemeMarked

#print axioms SchemeMarked.extendSymbols_surjective
#print axioms SchemeMarked.affineCone
#print axioms SchemeMarked.affineCone_apply
#print axioms SchemeMarked.affineCone_X
#print axioms SchemeMarked.affineCone_C
#print axioms SchemeMarked.affineCone_monomial
