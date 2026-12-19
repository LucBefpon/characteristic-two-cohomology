import CharTwo.VertexRegular
import CharTwo.VertexDirections
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Clearing denominators in a finite module over a polynomial ring

The polynomial intersection calculation uses two variables. First clear
the denominators of the finite module itself into a free lattice. On that
lattice ordinary monomial divisibility applies coordinate by coordinate.
The resulting multiplier is uniform over all pairs of denominator powers.
-/

noncomputable section
namespace CharTwo.Vertex.Normalize

open MvPolynomial
set_option autoImplicit false

variable {σ K M A : Type} [Field K] {i j : σ}

theorem strip_X (hij : i ≠ j) (n : ℕ) (p : Poly σ K)
    (h : ∀ a : σ →₀ ℕ, a i = 0 → (X j ^ n * p).coeff a = 0) :
    ∀ a : σ →₀ ℕ, a i = 0 → p.coeff a = 0 := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ n ih =>
    apply ih
    intro a ha
    have hx := h (Finsupp.single j 1 + a) (by
      rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hij,ha,zero_add])
    rwa [pow_succ',mul_assoc,coeff_X_mul] at hx

theorem variable_dvd (hij : i ≠ j) {n m : ℕ} {p q : Poly σ K}
    (he : X j ^ n * p = X i ^ m * q) : X i ^ m ∣ p := by
  classical
  induction m generalizing p with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ m ih =>
    rw [pow_succ',mul_assoc] at he
    have hz : ∀ a : σ →₀ ℕ, a i = 0 → p.coeff a = 0 := by
      apply strip_X hij n
      intro a ha
      rw [he,coeff_X_mul',ite_eq_right (Finsupp.notMem_support_iff.mpr ha)]
    have hp : p = X i * Regular.divide i p := by
      apply sub_eq_zero.mp
      apply MvPolynomial.ext
      intro a
      change (Regular.remainder i p).coeff a = 0
      rw [Regular.remainder_coeff]
      split
      · exact hz _ (by assumption)
      rfl
    rw [hp,mul_left_comm] at he
    obtain ⟨u,hu⟩ := ih (mul_left_cancel₀ (X_ne_zero i) he)
    exact ⟨u,by rw [hp,hu,pow_succ',mul_assoc]⟩

theorem finite_lattice (R M : Type) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (B : Type) (_ : Fintype B) (v : B → M) (c : R), c ≠ 0 ∧ LinearIndependent R v ∧
      ∀ x : M, ∃ a : B → R, (∑ b, a b • v b) = c • x := by
  classical
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨s,hs,c,hc,h⟩ := exists_linearIndepOn_smul_mem_span hg
  let := Fintype.ofFinite ↥s
  refine ⟨↥s,inferInstance,_,c,hc,hs.linearIndependent,?_⟩
  intro x
  have hm := h x
  rw [Set.image_eq_range] at hm
  exact (Submodule.mem_span_range_iff_exists_fun R).mp hm

variable [AddCommGroup M] [Module (Poly σ K) M] [Module.Finite (Poly σ K) M]

/-- Uniform multiplier for the intersection of two principal localizations
of a finite module. -/
theorem uniform_multiplier (M : Type) [AddCommGroup M] [Module (Poly σ K) M]
    [Module.Finite (Poly σ K) M] (hij : i ≠ j) :
    ∃ c : Poly σ K, c ≠ 0 ∧ ∀ (m n : ℕ) (x y : M),
      (X j : Poly σ K)^n • x = (X i : Poly σ K)^m • y →
      ∃ z : M, c • x = (X i : Poly σ K)^m • z := by
  obtain ⟨B,hB,v,c,hc,hv,h⟩ := finite_lattice (Poly σ K) M
  refine ⟨c,hc,?_⟩
  intro m n x y he
  obtain ⟨p,hp⟩ := h x
  obtain ⟨q,hq⟩ := h y
  have hs (r : Poly σ K) (u : B → Poly σ K) :
      Fintype.linearCombination (Poly σ K) v (fun b => r * u b) =
        r • ∑ b, u b • v b := by
    simp only [Fintype.linearCombination_apply,Finset.smul_sum,smul_smul]
  have hcoord : (fun b => X j ^ n * p b) = (fun b => X i ^ m * q b) := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mp hv
    rw [hs,hs,hp,hq,smul_comm (X j ^ n) c,smul_comm (X i ^ m) c,he]
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice fun b => variable_dvd hij (congrFun hcoord b)
  refine ⟨∑ b, u b • v b,?_⟩
  rw [← hp,Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [hu b,smul_smul]

variable [CommRing A] [Algebra K A] {L : Submodule K A} {w : σ → A}

/-- After normalization the multiplier is an actual nonzero element of
the ambient algebra, independent of the section. -/
theorem Normalized.multiplier (h : Normalized L w) (hij : i ≠ j) :
    ∃ c : A, c ≠ 0 ∧ ∀ (m n : ℕ) (x y : A), w j ^ n * x = w i ^ m * y →
      ∃ z : A, c * x = w i ^ m * z := by
  let f := aeval (R := K) w
  let := f.toRingHom.toAlgebra
  let : Module.Finite (Poly σ K) A := h.2.2
  obtain ⟨c,hc,hu⟩ := uniform_multiplier (K := K) A hij
  refine ⟨f c,(map_ne_zero_iff f h.2.1).mpr hc,?_⟩
  intro m n x y he
  have hm (i : σ) (m : ℕ) (x : A) : (X i : Poly σ K)^m • x = w i ^ m * x := by
    rw [Algebra.smul_def]
    change f (X i ^ m) * x = _
    rw [map_pow,aeval_X]
  obtain ⟨z,hz⟩ := hu m n x y (by rwa [hm,hm])
  rw [hm,Algebra.smul_def] at hz
  exact ⟨z,hz⟩

end CharTwo.Vertex.Normalize
