import CharTwo.VertexCharacters
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The top coefficient on a translated line

The coefficient of degree `n` in `f(u + c T)` is `fₙ(c)` when every
monomial of `f` has degree at most `n`. The intercepts can lie in any
algebra over the base field. Over an algebraically closed field a direction
can be chosen so this coefficient and any specified coordinate are nonzero.
-/

noncomputable section
namespace CharTwo.Vertex.Normalize

open MvPolynomial
set_option autoImplicit false

variable {ι K B : Type} [Field K] [CommRing B] [Algebra K B]

/-- Polynomial substitution for the affine line with intercept `u`
and direction `c`. -/
def line (u : ι → B) (c : ι → K) (i : ι) : Polynomial B :=
  Polynomial.C (u i) + Polynomial.C (algebraMap K B (c i)) * Polynomial.X

theorem line_degree (u : ι → B) (c : ι → K) (i : ι) :
    (line u c i).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  rw [Polynomial.natDegree_C]
  exact max_le (Nat.zero_le _) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)

theorem line_mul (u : ι → B) (c : ι → K) (i : ι) {p : Polynomial B} {n : ℕ}
    (hp : p.natDegree ≤ n) :
    (p * line u c i).natDegree ≤ n+1 ∧
    (p * line u c i).coeff (n+1) = p.coeff n * algebraMap K B (c i) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp (line_degree _ _ _)),?_⟩
  rw [mul_comm,line,add_mul,mul_assoc,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,
    Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1 by omega),
    mul_zero,zero_add,mul_comm]

theorem line_monomial (u : ι → B) (c : ι → K) (a : ι →₀ ℕ) (r : K) :
    (aeval (line u c) (monomial a r)).natDegree ≤ Finsupp.degree a ∧
    (aeval (line u c) (monomial a r)).coeff (Finsupp.degree a) =
      algebraMap K B (aeval c (monomial a r)) := by
  induction a using Finsupp.induction₂ with
  | zero =>
    rw [monomial_zero',aeval_C,aeval_C,Polynomial.algebraMap_apply,map_zero,
      Polynomial.natDegree_C,Polynomial.coeff_C_zero]
    exact ⟨le_rfl,rfl⟩
  | add_single i k a _ hk ih =>
    clear hk
    induction k with
    | zero => simpa only [Finsupp.single_zero,add_zero] using ih
    | succ k hk =>
      rw [Finsupp.single_add,← add_assoc,monomial_add_single,pow_one,
          map_mul,map_mul,aeval_X,aeval_X,map_mul,map_add,Finsupp.degree_single]
      have ht := line_mul u c i hk.1
      rw [hk.2] at ht
      exact ht

theorem line_top (u : ι → B) (c : ι → K) (f : Poly ι K) (n : ℕ)
    (hn : ∀ a ∈ f.support, Finsupp.degree a ≤ n) :
    (aeval (line u c) f).natDegree ≤ n ∧
    (aeval (line u c) f).coeff n =
      algebraMap K B (aeval c (homogeneousComponent n f)) := by
  have he : aeval (line u c) f =
      ∑ a ∈ f.support, aeval (line u c) (monomial a (f.coeff a)) :=
    (congrArg (aeval (line u c)) f.as_sum).trans (map_sum _ _ _)
  rw [he]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _
    (fun a ha => (line_monomial _ _ _ _).1.trans (hn a ha)),?_⟩
  rw [Polynomial.finsetSum_coeff,homogeneousComponent_apply,map_sum,map_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hh := line_monomial u c a (f.coeff a)
  by_cases heq : Finsupp.degree a = n
  · rw [ite_eq_left heq,← heq,hh.2]
  rw [ite_eq_right heq]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1
    (lt_of_le_of_ne (hn a ha) heq))

theorem top_nonzero {f : Poly ι K} (hf : f ≠ 0) :
    ∃ n : ℕ, (∀ a ∈ f.support, Finsupp.degree a ≤ n) ∧ homogeneousComponent n f ≠ 0 := by
  classical
  let d : (ι →₀ ℕ) → ℕ := Finsupp.degree
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf) d
  refine ⟨f.support.sup d,fun _ h => Finset.le_sup (f := d) h,?_⟩
  intro h
  have hz : (homogeneousComponent (f.support.sup d) f).coeff a = 0 := by rw [h];rfl
  rw [coeff_homogeneousComponent,ite_eq_left he.symm] at hz
  exact mem_support_iff.mp ha hz

variable {A : Type} [CommRing A] [Algebra K A] [Algebra B A] [IsScalarTower K B A]

theorem line_value (v : ι → A) (u : ι → B) (c : ι → K) (t : A)
    (hv : ∀ i, v i = algebraMap B A (u i) + c i • t) (f : Poly ι K) :
    Polynomial.aeval t (aeval (line u c) f) = aeval v f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C,Polynomial.algebraMap_apply,Polynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf,aeval_X,aeval_X,line,map_add,map_mul,
      Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_X,
      ← IsScalarTower.algebraMap_apply,hv i,Algebra.smul_def]

theorem integral_line (v : ι → A) (u : ι → B) (c : ι → K) (t : A)
    (hv : ∀ i, v i = algebraMap B A (u i) + c i • t)
    {f : Poly ι K} (hf : aeval v f = 0) {n : ℕ} (hn : ∀ a ∈ f.support, Finsupp.degree a ≤ n)
    (hgood : aeval c (homogeneousComponent n f) ≠ 0) : IsIntegral B t := by
  let b := aeval c (homogeneousComponent n f)
  let g := aeval (line u c) f
  obtain ⟨hd,hc⟩ := line_top u c f n hn
  refine ⟨Polynomial.C (algebraMap K B b⁻¹) * g,
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
      ((Polynomial.natDegree_C_mul_le _ _).trans hd) ?_,?_⟩
  · rw [Polynomial.coeff_C_mul,hc,← map_mul,inv_mul_cancel₀ hgood,map_one]
  change Polynomial.aeval t _ = 0
  rw [map_mul,line_value v u c t hv,hf,mul_zero]

variable [Finite ι] [IsAlgClosed K]

theorem nonzero_value {f : Poly ι K} (hf : f ≠ 0) : ∃ c : ι → K, aeval c f ≠ 0 := by
  by_contra h
  have hn : IsNilpotent f := by
    apply (vanishes_iff_radical (R := Poly ι K) K ⊥ f).mp
    intro g _
    rw [aeval_unique g]
    exact by_contra fun he => h ⟨_,he⟩
  exact hf hn.eq_zero

theorem good_direction (i : ι) {f : Poly ι K} (hf : f ≠ 0) :
    ∃ (n : ℕ) (c : ι → K), (∀ a ∈ f.support, Finsupp.degree a ≤ n) ∧
      c i ≠ 0 ∧ aeval c (homogeneousComponent n f) ≠ 0 := by
  obtain ⟨n,hn,he⟩ := top_nonzero hf
  obtain ⟨c,hc⟩ := nonzero_value (mul_ne_zero (X_ne_zero i) he)
  rw [map_mul,aeval_X] at hc
  exact ⟨n,c,hn,(mul_ne_zero_iff.mp hc).1,(mul_ne_zero_iff.mp hc).2⟩

end CharTwo.Vertex.Normalize
