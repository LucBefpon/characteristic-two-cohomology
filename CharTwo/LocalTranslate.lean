import CharTwo.LocalSplit
import CharTwo.VertexPoint
import Mathlib.Tactic.Ring

/-!
# Translation to a zero of a quadratic vector field

For a homogeneous quadratic differential and any rational zero, the
translated differential has a linear part and the original quadratic
part. All identities are polynomial identities.
-/

namespace CharTwo.Local
noncomputable section
open MvPolynomial

variable {ι K : Type} [Field K]

theorem decompose_degree {a : ι →₀ ℕ} {n : ℕ} (h : Finsupp.degree a = n+1) :
    ∃ i b, a = Finsupp.single i 1 + b ∧ Finsupp.degree b = n := by
  have ha : a ≠ 0 := by intro he; rw [he, map_zero] at h; omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hle : Finsupp.single i 1 ≤ a :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  obtain ⟨b, hb⟩ := exists_add_of_le hle
  refine ⟨i, b, hb, ?_⟩
  rw [hb, map_add, Finsupp.degree_single] at h
  omega

theorem quadratic_monomial {a : ι →₀ ℕ} (h : Finsupp.degree a = 2) (r : K) :
    ∃ i j, monomial a r = X i * X j * C r := by
  obtain ⟨i, b, hb, hg⟩ := decompose_degree (n := 1) h
  obtain ⟨j, c, hc, h0⟩ := decompose_degree (n := 0) hg
  have hz := (Finsupp.degree_eq_zero_iff c).mp h0
  refine ⟨i, j, ?_⟩
  rw [hb, hc, hz, add_zero, X, X, ← monomial_zero', monomial_mul_monomial,
    monomial_mul_monomial, add_zero, one_mul, one_mul]

variable (x : ι → K)

/-- Translate polynomial functions by x. -/
def translate : Q ι K →ₐ[K] Q ι K := aeval (fun i => X i + C (x i))

theorem translate_X (i : ι) : translate x (X i) = X i + C (x i) := aeval_X _ _

theorem translate_C (c : K) : translate x (C c) = C c := aeval_C _ _

theorem translate_origin (p : Q ι K) : aeval (0 : ι → K) (translate x p) = aeval x p := by
  have h : (aeval (0 : ι → K)).comp (translate x) = aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, translate_X, map_add, aeval_X, aeval_C, aeval_X,
      Algebra.algebraMap_self_apply, Pi.zero_apply, zero_add]
  exact DFunLike.congr_fun h p

theorem linear_part {p : Q ι K} (hp : p.IsHomogeneous 2) :
    (translate x p - p - C (aeval x p)).IsHomogeneous 1 := by
  rw [p.as_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply IsHomogeneous.sum
  intro a ha
  have hg : Finsupp.degree a = 2 :=
    Int.natCast_inj.mp (Vertex.hom_nat.mpr hp (mem_support_iff.mp ha))
  obtain ⟨i, j, he⟩ := quadratic_monomial hg (p.coeff a)
  rw [he, map_mul, map_mul, translate_X, translate_X, translate_C, map_mul (aeval x), map_mul (aeval x),
    aeval_X, aeval_X, aeval_C, Algebra.algebraMap_self_apply, map_mul, map_mul]
  have e :
      (X i + C (x i)) * (X j + C (x j)) * C (p.coeff a) - X i * X j * C (p.coeff a) -
        C (x i) * C (x j) * C (p.coeff a) =
      (X i * C (x j) + X j * C (x i)) * C (p.coeff a) := by ring
  rw [e]
  exact (((isHomogeneous_X K i).mul (isHomogeneous_C _ _)).add
    ((isHomogeneous_X K j).mul (isHomogeneous_C _ _))).mul (isHomogeneous_C _ _)

variable [CharP K 2]

theorem translate_twice (p : Q ι K) : translate x (translate x p) = p := by
  have h : (translate x).comp (translate x) = AlgHom.id K (Q ι K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, translate_X, map_add, translate_X, translate_C,
      add_assoc, twice K, add_zero, AlgHom.id_apply]
  exact DFunLike.congr_fun h p

def coordinateChange : Q ι K ≃ₐ[K] Q ι K :=
  AlgEquiv.ofBijective (translate x)
    ⟨Function.LeftInverse.injective (translate_twice x), Function.RightInverse.surjective (translate_twice x)⟩

variable (D : Differential K (Q ι K))

/-- The linearization at the chosen zero. -/
def linearize : Der ι K :=
  mkDerivation K (fun i => translate x (D.d (X i)) - D.d (X i))

omit [CharP K 2] in
theorem linearize_X (i : ι) :
    linearize x D (X i) = translate x (D.d (X i)) - D.d (X i) := mkDerivation_X _ _ _

omit [CharP K 2] in
theorem total_translate (p : Q ι K) :
    (linearize x D + D.d) (translate x p) = translate x (D.d p) := by
  let d := linearize x D + D.d
  have hv (i : ι) : d (translate x (X i)) = translate x (D.d (X i)) := by
    rw [translate_X, map_add, C_eq_algebraMap, Derivation.map_algebraMap, add_zero]
    change linearize x D (X i) + D.d (X i) = _
    rw [linearize_X, sub_add_cancel]
  change d _ = _
  induction p using MvPolynomial.induction_on with
  | C c => rw [translate_C, C_eq_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, hv, D.product, map_add, map_mul, map_mul,
      smul_eq_mul, smul_eq_mul]

variable {x D}

def centered (h : Vertex.Quadratic D) (hx : Vertex.ZeroOf D x) : Split ι K where
  d₀ := linearize x D
  d₁ := D.d
  linear i := by
    have he := linear_part x (h i)
    rw [hx i, map_zero, sub_zero] at he
    rw [linearize_X]
    exact he
  quadratic := h
  square p := by
    obtain ⟨y, rfl⟩ := Function.RightInverse.surjective (translate_twice x) p
    rw [total_translate, total_translate, D.sq, map_zero]

theorem centered_chain (h : Vertex.Quadratic D) (hx : Vertex.ZeroOf D x) (p : Q ι K) :
    (centered h hx).D.d (translate x p) = translate x (D.d p) := total_translate x D p

end
end CharTwo.Local
