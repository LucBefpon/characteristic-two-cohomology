import CharTwo.ExampleG2SL4Lie
import CharTwo.PolynomialComparison
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Polynomial DGA of a restricted Lie algebra and central toral line cohomology invariance

We establish:
1. For any finite-dimensional characteristic-two restricted Lie algebra `RL : RestrictedLie K L`
   with a `Fin n`-basis `b`, the intrinsic quadratic polynomial differential `RL.polyD b` on
   `MvPolynomial (Fin n) K`, proved to satisfy `d² = 0` directly from `RL.jacobi` and `RL.ad_rsq`.
2. Equality `(restrictedLieOfGroup G).polyD G.lieBasis = G.polyD` on the nose for every
   finite-type `AffineGroup K A`.
3. Full functoriality (`pullQ`, `pullH`, `pullCone`) for any `RestrictedLie.Hom`, with automatic
   preservation of total-degree grading and compatibility with `eval` and point evaluations;
   `RestrictedLie.Equiv` yields graded `K`-algebra isomorphisms on `H` and `Cone`.
4. General central toral line cohomology invariance:
   - First on `Polynomial Q` with `dExt f = polyMapD D f + f.derivative * (X^2 + C c)` (`D.d c = 0`),
     proving `Polynomial.C` induces `D.H ≃ₐ[K] (polyExtD D c hc).H`.
   - Second for any central toral element `z₀ ≠ 0` (`[z₀, -] = 0`, `z₀^{[2]} = z₀`) in a
     finite-dimensional restricted Lie algebra `L` with quotient `L̄ = L ⧸ K · z₀`:
     pullback along `L → L̄` induces a graded `K`-algebra isomorphism on cohomology, and for any
     linear section `s : L̄ →ₗ[K] L` the `z₀`-coordinate `u` satisfies `u² = pullCone c` and
     generates the cone of `L` over the cone of `L̄` as a module with generators `{1, u}`.
5. Concrete graded isomorphisms `H(g₂) ≃ₐ[K] H(psl₄) ≃ₐ[K] H_{SL₄} ≃ₐ[K] FirstExt_{SL₄}`
   over any field of characteristic two.
-/

namespace CharTwo.G2SL4
noncomputable section
set_option autoImplicit false
open MvPolynomial

/-! ### Intrinsic polynomial differential of a restricted Lie algebra -/

section PolyD
variable {K L L₁ L₂ L₃ : Type} [Field K] [CharP K 2]
  [AddCommGroup L] [Module K L]
  [AddCommGroup L₁] [Module K L₁]
  [AddCommGroup L₂] [Module K L₂]
  [AddCommGroup L₃] [Module K L₃]

theorem RestrictedLie.Hom.ext {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    {f g : RestrictedLie.Hom RL₁ RL₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Sum formula for the restricted square of a finite sum indexed by `Fin n`. -/
theorem RestrictedLie.rsq_fin_sum (RL : RestrictedLie K L) {n : ℕ} (v : Fin n → L) :
    RL.rsq (∑ i : Fin n, v i) =
      (∑ i : Fin n, RL.rsq (v i)) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then RL.bracket (v i) (v j) else 0 := by
  induction n with
  | zero => simp [RL.rsq_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, RL.rsq_add, ih (fun i => v i.castSucc)]
    have hbr : RL.bracket (∑ i : Fin m, v i.castSucc) (v (Fin.last m)) =
        ∑ i : Fin m, RL.bracket (v i.castSucc) (v (Fin.last m)) := by
      simp only [map_sum, LinearMap.sum_apply]
    rw [hbr]
    have hdiag : ∑ i : Fin (m + 1), RL.rsq (v i) =
        (∑ i : Fin m, RL.rsq (v i.castSucc)) + RL.rsq (v (Fin.last m)) :=
      Fin.sum_univ_castSucc _
    have hpair :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then RL.bracket (v i) (v j) else 0) =
        (∑ i : Fin m, ∑ j : Fin m, if i < j then RL.bracket (v i.castSucc) (v j.castSucc) else 0) +
          ∑ i : Fin m, RL.bracket (v i.castSucc) (v (Fin.last m)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (∑ j : Fin (m + 1), if Fin.last m < j then RL.bracket (v (Fin.last m)) (v j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr (Fin.le_last j))
      rw [hlast, add_zero]
      have hsplit : ∀ i : Fin m,
          (∑ j : Fin (m + 1), if i.castSucc < j then RL.bracket (v i.castSucc) (v j) else 0) =
            (∑ j : Fin m, if i < j then RL.bracket (v i.castSucc) (v j.castSucc) else 0) +
              RL.bracket (v i.castSucc) (v (Fin.last m)) := by
        intro i
        rw [Fin.sum_univ_castSucc, ite_eq_left (Fin.castSucc_lt_last i)]
        rfl
      simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hdiag, hpair]
    abel

namespace RestrictedLie
variable {n m l : ℕ}

/-- Linear polynomial associated to a functional `f : L →ₗ[K] K` in basis `b`. -/
def polyLinear (b : Module.Basis (Fin n) K L) (f : L →ₗ[K] K) : MvPolynomial (Fin n) K :=
  ∑ i : Fin n, X i * C (f (b i))

/-- Point evaluation on `MvPolynomial (Fin n) K` at a vector `x : L`. -/
def polyAtVector (b : Module.Basis (Fin n) K L) (x : L) : MvPolynomial (Fin n) K →ₐ[K] K :=
  aeval (b.repr x)

omit [CharP K 2] in
@[simp] theorem polyAtVector_X (b : Module.Basis (Fin n) K L) (x : L) (i : Fin n) :
    polyAtVector b x (X i) = b.repr x i := aeval_X _ _

omit [CharP K 2] in
@[simp] theorem polyAtVector_C (b : Module.Basis (Fin n) K L) (x : L) (a : K) :
    polyAtVector b x (C a) = a := aeval_C _ _

omit [CharP K 2] in
@[simp] theorem polyAtVector_linear (b : Module.Basis (Fin n) K L) (f : L →ₗ[K] K) (x : L) :
    polyAtVector b x (polyLinear b f) = f x := by
  simpa only [polyLinear, map_sum, map_mul, polyAtVector_X, polyAtVector_C, map_smul, smul_eq_mul]
    using congrArg f (b.sum_repr x)

omit [CharP K 2] in
@[simp] theorem polyLinear_coord (b : Module.Basis (Fin n) K L) (k : Fin n) :
    polyLinear b (b.coord k) = X k := by
  rw [polyLinear, Finset.sum_eq_single k]
  · simp [Module.Basis.coord_apply]
  · intro i _ hik; simp [Module.Basis.coord_apply, hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

omit [CharP K 2] in
theorem polyLinear_homogeneous (b : Module.Basis (Fin n) K L) (f : L →ₗ[K] K) :
    (polyLinear b f).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X K i).mul (isHomogeneous_C _ _)

/-- Quadratic polynomial representing `x ↦ f (RL.rsq x)` in basis `b`. -/
def polyQuad (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) (f : L →ₗ[K] K) :
    MvPolynomial (Fin n) K :=
  (∑ i : Fin n, X i ^ 2 * C (f (RL.rsq (b i)))) +
    ∑ i : Fin n, ∑ j : Fin n, if i < j then X i * X j * C (f (RL.bracket (b i) (b j))) else 0

theorem polyQuad_homogeneous (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L)
    (f : L →ₗ[K] K) : (RL.polyQuad b f).IsHomogeneous 2 := by
  apply IsHomogeneous.add
  · apply IsHomogeneous.sum; intro i _
    have hx2 : ((X i : MvPolynomial (Fin n) K) ^ 2).IsHomogeneous 2 := by
      rw [pow_two]; exact (isHomogeneous_X K i).mul (isHomogeneous_X K i)
    exact hx2.mul (isHomogeneous_C _ _)
  · apply IsHomogeneous.sum; intro i _
    apply IsHomogeneous.sum; intro j _
    split_ifs
    · exact ((isHomogeneous_X K i).mul (isHomogeneous_X K j)).mul (isHomogeneous_C _ _)
    · exact isHomogeneous_zero _ _ _

theorem polyAtVector_polyQuad (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L)
    (f : L →ₗ[K] K) (x : L) :
    polyAtVector b x (RL.polyQuad b f) = f (RL.rsq x) := by
  have hx : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
  conv_rhs => rw [hx, RL.rsq_fin_sum]
  rw [map_add, map_sum, map_sum]
  simp only [polyQuad, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, polyAtVector_X, polyAtVector_C, RL.rsq_smul, map_smul, smul_eq_mul]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true, map_mul, polyAtVector_X, polyAtVector_C,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp [hij]

/-- The polynomial derivation associated to `(RL, b)`. -/
def polyDer (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) :
    Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
  mkDerivation K fun k => RL.polyQuad b (b.coord k)

@[simp] theorem polyDer_X (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) (k : Fin n) :
    RL.polyDer b (X k) = RL.polyQuad b (b.coord k) :=
  mkDerivation_X K _ k

@[simp] theorem polyDer_C (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) (a : K) :
    RL.polyDer b (C a) = 0 := by
  rw [C_eq_algebraMap, Derivation.map_algebraMap]

theorem polyDer_mul (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L)
    (p q : MvPolynomial (Fin n) K) :
    RL.polyDer b (p * q) = p * RL.polyDer b q + q * RL.polyDer b p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem polyDer_sq_var (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) (i : Fin n) :
    RL.polyDer b (X i ^ 2) = 0 := by
  rw [pow_two, RL.polyDer_mul]
  exact CharTwo.twice K _

theorem polyDer_linear (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) (f : L →ₗ[K] K) :
    RL.polyDer b (polyLinear b f) = RL.polyQuad b f := by
  have hexp (y : L) : ∑ k : Fin n, b.coord k y * f (b k) = f y := by
    simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] using
      congrArg f (b.sum_repr y)
  rw [polyLinear, map_sum]
  have h1 : ∑ k : Fin n, RL.polyDer b (X k * C (f (b k))) =
      ∑ k : Fin n, RL.polyQuad b (b.coord k) * C (f (b k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RL.polyDer_mul, RL.polyDer_C, mul_zero, zero_add, RL.polyDer_X, mul_comm]
  rw [h1]
  simp only [polyQuad, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, hexp]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true, mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, hexp]
    · simp [hij]

private theorem sum_lt_symm_pair {M : Type} [AddCommMonoid M] {r : ℕ}
    (g : Fin r → Fin r → M) (hdiag : ∀ i, g i i = 0) :
    (∑ i : Fin r, ∑ j : Fin r, if i < j then g i j + g j i else 0) =
      ∑ i : Fin r, ∑ j : Fin r, g i j := by
  have hsplit : ∀ i j : Fin r,
      g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [hdiag]
    · simp [h, not_lt.mpr h.le]
  calc
    (∑ i : Fin r, ∑ j : Fin r, if i < j then g i j + g j i else 0)
        = (∑ i : Fin r, ∑ j : Fin r, if i < j then g i j else 0) +
          (∑ i : Fin r, ∑ j : Fin r, if i < j then g j i else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = (∑ i : Fin r, ∑ j : Fin r, if i < j then g i j else 0) +
        (∑ i : Fin r, ∑ j : Fin r, if j < i then g i j else 0) := by
          congr 1; exact Finset.sum_comm
    _ = ∑ i : Fin r, ∑ j : Fin r, g i j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => (hsplit i j).symm

private theorem triple_split_lt {M : Type} [AddCommMonoid M] {r : ℕ}
    (J : Fin r → Fin r → Fin r → M) :
    (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
      if i = j ∨ i = k then 0 else if j < k then J i j k else 0) =
    (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, if i < j ∧ j < k then J i j k else 0) +
    (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, if j < i ∧ i < k then J i j k else 0) +
    (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, if j < k ∧ k < i then J i j k else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hjk : j < k
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 : ¬ (i = j ∨ i = k) := by
        rintro (rfl | rfl)
        · exact lt_irrefl _ hij
        · exact lt_irrefl _ (hij.trans hjk)
      have h2 : ¬ (j < i ∧ i < k) := fun h => not_lt.mpr hij.le h.1
      have h3 : ¬ (j < k ∧ k < i) := fun h => not_lt.mpr (hij.trans hjk).le h.2
      rw [ite_eq_right h1, ite_eq_left hjk, ite_eq_left ⟨hij, hjk⟩,
        ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
    · have h2 : ¬ (i < i ∧ i < k) := fun h => lt_irrefl _ h.1
      have h3 : ¬ (i < k ∧ k < i) := fun h => not_lt.mpr h.1.le h.2
      rw [ite_eq_left (Or.inl rfl), ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
    · rcases lt_trichotomy i k with hik | rfl | hki
      · have h1 : ¬ (i = j ∨ i = k) := by
          rintro (rfl | rfl)
          · exact lt_irrefl _ hji
          · exact lt_irrefl _ hik
        have h2 : ¬ (i < j ∧ j < k) := fun h => not_lt.mpr hji.le h.1
        have h3 : ¬ (j < k ∧ k < i) := fun h => not_lt.mpr hik.le h.2
        rw [ite_eq_right h1, ite_eq_left hjk, ite_eq_right h2,
          ite_eq_left ⟨hji, hik⟩, ite_eq_right h3, zero_add, add_zero]
      · have h2 : ¬ (i < j ∧ j < i) := fun h => not_lt.mpr h.1.le h.2
        have h3 : ¬ (j < i ∧ i < i) := fun h => lt_irrefl _ h.2
        rw [ite_eq_left (Or.inr rfl), ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
      · have h1 : ¬ (i = j ∨ i = k) := by
          rintro (rfl | rfl)
          · exact lt_irrefl _ hji
          · exact lt_irrefl _ hki
        have h2 : ¬ (i < j ∧ j < k) := fun h => not_lt.mpr hji.le h.1
        have h3 : ¬ (j < i ∧ i < k) := fun h => not_lt.mpr hki.le h.2
        rw [ite_eq_right h1, ite_eq_left hjk, ite_eq_right h2, ite_eq_right h3,
          ite_eq_left ⟨hjk, hki⟩, zero_add, zero_add]
  · have h1 : ¬ (i < j ∧ j < k) := fun h => hjk h.2
    have h2 : ¬ (j < i ∧ i < k) := fun h => hjk (h.1.trans h.2)
    have h3 : ¬ (j < k ∧ k < i) := fun h => hjk h.1
    rw [ite_eq_right hjk, ite_self, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      add_zero, add_zero]

private theorem polyDer_polyQuad_step1 (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L)
    (f : L →ₗ[K] K) :
    RL.polyDer b (RL.polyQuad b f) =
      ∑ i : Fin n, X i * RL.polyQuad b (f.comp (RL.bracket (b i))) := by
  rw [polyQuad, map_add, map_sum, map_sum]
  have hsq0 : ∑ i : Fin n, RL.polyDer b (X i ^ 2 * C (f (RL.rsq (b i)))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [RL.polyDer_mul, RL.polyDer_C, RL.polyDer_sq_var, mul_zero, mul_zero, add_zero]
  rw [hsq0, zero_add]
  have hlt : ∑ i : Fin n, RL.polyDer b
        (∑ j : Fin n, if i < j then X i * X j * C (f (RL.bracket (b i) (b j))) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          X i * RL.polyDer b (X j) * C (f (RL.bracket (b i) (b j))) +
          X j * RL.polyDer b (X i) * C (f (RL.bracket (b j) (b i)))
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left hij, RL.polyDer_mul, RL.polyDer_C, mul_zero, zero_add,
        RL.polyDer_mul, mul_add, RL.bracket_comm (b j) (b i)]
      ring
    · rw [ite_eq_right hij, ite_eq_right hij, map_zero]
  rw [hlt, sum_lt_symm_pair (fun i j => X i * RL.polyDer b (X j) * C (f (RL.bracket (b i) (b j))))
    (fun i => by rw [RL.bracket_self, map_zero, map_zero, mul_zero])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← RL.polyDer_linear b (f.comp (RL.bracket (b i))), polyLinear, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RL.polyDer_mul, RL.polyDer_C, mul_zero, zero_add, LinearMap.comp_apply]
  ring

private theorem polyDer_polyQuad_part1 (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L)
    (f : L →ₗ[K] K) :
    (∑ i : Fin n, ∑ j : Fin n, X i * (X j ^ 2 * C (f (RL.bracket (b i) (RL.rsq (b j)))))) +
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i = j ∨ i = k then
        (if j < k then X i * (X j * X k * C (f (RL.bracket (b i) (RL.bracket (b j) (b k))))) else 0)
      else 0) = 0 := by
  let J (u v w : Fin n) : MvPolynomial (Fin n) K :=
    X u * (X v * X w * C (f (RL.bracket (b u) (RL.bracket (b v) (b w)))))
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = j ∨ i = k then (if j < k then J i j k else 0) else 0) =
      ∑ j : Fin n, ∑ k : Fin n,
        if j < k then
          X k * (X j ^ 2 * C (f (RL.bracket (b k) (RL.rsq (b j))))) +
          X j * (X k ^ 2 * C (f (RL.bracket (b j) (RL.rsq (b k)))))
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : j < k
    · have hne : j ≠ k := ne_of_lt hjk
      have hsub :
          (∑ i : Fin n, if i = j ∨ i = k then (if j < k then J i j k else 0) else 0) =
          ∑ i ∈ ({j, k} : Finset (Fin n)),
            if i = j ∨ i = k then (if j < k then J i j k else 0) else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [ite_eq_right (not_or.mpr hi)]
      rw [hsub, Finset.sum_pair hne, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl),
        ite_eq_left hjk, ite_eq_left hjk, ite_eq_left hjk]
      simp only [J]
      rw [RL.bracket_comm (b k) (RL.rsq (b j)), RL.ad_rsq,
        RL.bracket_comm (b j) (RL.rsq (b k)), RL.ad_rsq, RL.bracket_comm (b j) (b k)]
      ring
    · rw [ite_eq_right hjk]
      exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right hjk, ite_self]
  have hdiag_eq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = j ∨ i = k then (if j < k then J i j k else 0) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, X i * (X j ^ 2 * C (f (RL.bracket (b i) (RL.rsq (b j))))) := by
    rw [hswap, sum_lt_symm_pair (fun j k => X k * (X j ^ 2 * C (f (RL.bracket (b k) (RL.rsq (b j))))))
      (fun j => by rw [RL.bracket_comm, RL.ad_rsq, RL.bracket_self, map_zero, map_zero, map_zero, mul_zero, mul_zero])]
    exact Finset.sum_comm
  change _ + (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i = j ∨ i = k then (if j < k then J i j k else 0) else 0) = 0
  rw [hdiag_eq]
  exact CharTwo.twice K _

private theorem polyDer_polyQuad_part2 (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L)
    (f : L →ₗ[K] K) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i = j ∨ i = k then 0 else
        if j < k then X i * (X j * X k * C (f (RL.bracket (b i) (RL.bracket (b j) (b k))))) else 0) = 0 := by
  let J (u v w : Fin n) : MvPolynomial (Fin n) K :=
    X u * (X v * X w * C (f (RL.bracket (b u) (RL.bracket (b v) (b w)))))
  change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i = j ∨ i = k then 0 else if j < k then J i j k else 0) = 0
  rw [triple_split_lt J]
  have hsum2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if j < i ∧ i < k then J i j k else 0) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if u < v ∧ v < w then J v u w else 0 := by
    rw [Finset.sum_comm]
  have hsum3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if j < k ∧ k < i then J i j k else 0) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if u < v ∧ v < w then J w u v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
  rw [hsum2, hsum3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases huvw : u < v ∧ v < w
  · rw [ite_eq_left huvw, ite_eq_left huvw, ite_eq_left huvw]
    simp only [J]
    have hjac : RL.bracket (b u) (RL.bracket (b v) (b w)) +
        RL.bracket (b v) (RL.bracket (b u) (b w)) +
        RL.bracket (b w) (RL.bracket (b u) (b v)) = 0 := by
      rw [RL.bracket_comm (b u) (b w)]
      exact RL.jacobi (b u) (b v) (b w)
    have hfac :
        X u * (X v * X w * C (f (RL.bracket (b u) (RL.bracket (b v) (b w))))) +
        X v * (X u * X w * C (f (RL.bracket (b v) (RL.bracket (b u) (b w))))) +
        X w * (X u * X v * C (f (RL.bracket (b w) (RL.bracket (b u) (b v))))) =
        X u * X v * X w * C (f (RL.bracket (b u) (RL.bracket (b v) (b w)) +
          RL.bracket (b v) (RL.bracket (b u) (b w)) +
          RL.bracket (b w) (RL.bracket (b u) (b v)))) := by
      simp only [map_add]
      ring
    rw [hfac, hjac, map_zero, map_zero, mul_zero]
  · rw [ite_eq_right huvw, ite_eq_right huvw, ite_eq_right huvw, add_zero, add_zero]

/-- `d² = 0` for any characteristic-two restricted Lie algebra, proved directly from `ad_rsq`
and `jacobi`. -/
theorem polyDer_polyQuad (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) (f : L →ₗ[K] K) :
    RL.polyDer b (RL.polyQuad b f) = 0 := by
  rw [RL.polyDer_polyQuad_step1 b f]
  simp only [polyQuad, mul_add, Finset.sum_add_distrib, Finset.mul_sum, LinearMap.comp_apply]
  have hsplitT :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if j < k then X i * (X j * X k * C (f (RL.bracket (b i) (RL.bracket (b j) (b k))))) else 0) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = j ∨ i = k then
          (if j < k then X i * (X j * X k * C (f (RL.bracket (b i) (RL.bracket (b j) (b k))))) else 0)
        else 0) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = j ∨ i = k then 0 else
          if j < k then X i * (X j * X k * C (f (RL.bracket (b i) (RL.bracket (b j) (b k))))) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by
      by_cases h : i = j ∨ i = k
      · rw [ite_eq_left h, ite_eq_left h, add_zero]
      · rw [ite_eq_right h, ite_eq_right h, zero_add]
  have hmul : ∀ i j k : Fin n,
      X i * (if j < k then X j * X k * C (f (RL.bracket (b i) (RL.bracket (b j) (b k)))) else 0) =
      if j < k then X i * (X j * X k * C (f (RL.bracket (b i) (RL.bracket (b j) (b k))))) else 0 := by
    intro i j k; by_cases h : j < k <;> simp [h]
  simp_rw [hmul]
  rw [hsplitT, ← add_assoc, RL.polyDer_polyQuad_part1 b f, RL.polyDer_polyQuad_part2 b f, add_zero]

theorem polyDer_sq (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L)
    (p : MvPolynomial (Fin n) K) : RL.polyDer b (RL.polyDer b p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [RL.polyDer_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    have hk : RL.polyDer b (RL.polyDer b (X k)) = 0 := by
      rw [RL.polyDer_X]; exact RL.polyDer_polyQuad b (b.coord k)
    rw [RL.polyDer_mul, map_add, RL.polyDer_mul, RL.polyDer_mul, hp, hk, mul_zero, mul_zero,
      zero_add, zero_add, mul_comm, CharTwo.twice K]

/-- The intrinsic polynomial differential `D` of a restricted Lie algebra `(RL, b)`. -/
def polyD (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) :
    Differential K (MvPolynomial (Fin n) K) :=
  ⟨RL.polyDer b, RL.polyDer_sq b⟩

theorem polyD_quadratic (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) :
    Vertex.Quadratic (RL.polyD b) :=
  fun k => by change (RL.polyDer b (X k)).IsHomogeneous 2; rw [RL.polyDer_X]; exact RL.polyQuad_homogeneous b _

theorem polyD_atVector_equations (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) (x : L) :
    (RL.polyD b).equations ≤ RingHom.ker (polyAtVector b x) ↔ RL.rsq x = 0 := by
  constructor
  · intro h
    apply b.ext_elem
    intro k
    rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, ← RL.polyAtVector_polyQuad b,
      ← RL.polyDer_X b k]
    exact h (Ideal.subset_span ⟨X k, rfl⟩)
  · intro h
    rw [(RL.polyD b).equations_variables]
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change polyAtVector b x (RL.polyDer b (X k)) = 0
    rw [RL.polyDer_X, RL.polyAtVector_polyQuad, h, map_zero]

theorem polyD_atVector_cone (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) (x : L) :
    (RL.polyD b).equations.radical ≤ RingHom.ker (polyAtVector b x) ↔ RL.rsq x = 0 := by
  rw [← RL.polyD_atVector_equations b x]
  refine ⟨fun h => Ideal.le_radical.trans h, ?_⟩
  rintro h a ⟨k, hk⟩
  have hv : polyAtVector b x (a ^ k) = 0 := h hk
  rw [map_pow] at hv
  exact IsNilpotent.eq_zero ⟨k, hv⟩

/-- Point evaluation on `(RL.polyD b).Cone` at any square-zero vector `x : L`. -/
def polyConeEval (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L)
    (x : L) (hx : RL.rsq x = 0) : (RL.polyD b).Cone →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (polyAtVector b x) ((RL.polyD_atVector_cone b x).mpr hx)

@[simp] theorem polyConeEval_restrict (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L)
    (x : L) (hx : RL.rsq x = 0) (p : MvPolynomial (Fin n) K) :
    RL.polyConeEval b x hx ((RL.polyD b).restrict p) = polyAtVector b x p := rfl

/-! ### Identification with `G.polyD` for any `AffineGroup` -/

theorem polyD_of_group_d {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (p : G.Q) :
    ((restrictedLieOfGroup G).polyD G.lieBasis).d p = G.polyD.d p := by
  have hX : ∀ k : G.Index, ((restrictedLieOfGroup G).polyD G.lieBasis).d (X k) = G.polyD.d (X k) := by
    intro k
    change (restrictedLieOfGroup G).polyDer G.lieBasis (X k) = G.model.der (X k)
    rw [polyDer_X, Restricted.der_X]
    have hgen_br (x y : G.lie) :
        G.generator x * G.generator y + G.generator y * G.generator x =
          G.generator ((restrictedLieOfGroup G).bracket x y) := by
      have hpol : (restrictedLieOfGroup G).bracket x y =
          G.rsq (x + y) + G.rsq x + G.rsq y := by
        rw [← restrictedLieOfGroup_rsq, (restrictedLieOfGroup G).rsq_add]
        have h2 (u : G.lie) : u + u = 0 := CharTwo.twice K u
        calc
          (restrictedLieOfGroup G).bracket x y
              = (G.rsq x + G.rsq x) + (G.rsq y + G.rsq y) +
                  (restrictedLieOfGroup G).bracket x y := by rw [h2, h2, zero_add, zero_add]
          _ = G.rsq x + G.rsq y + (restrictedLieOfGroup G).bracket x y +
                G.rsq x + G.rsq y := by abel
      rw [hpol, map_add, map_add, G.generator_rsq, G.generator_rsq, G.generator_rsq,
        map_add, add_mul, mul_add, mul_add]
      have h2 (u : G.Aug) : u + u = 0 := CharTwo.twice K u
      calc
        G.generator x * G.generator y + G.generator y * G.generator x
            = (G.generator x * G.generator x + G.generator x * G.generator x) +
              (G.generator y * G.generator y + G.generator y * G.generator y) +
              (G.generator x * G.generator y + G.generator y * G.generator x) := by
                rw [h2, h2, zero_add, zero_add]
        _ = G.generator x * G.generator x + G.generator x * G.generator y +
              (G.generator y * G.generator x + G.generator y * G.generator y) +
              G.generator x * G.generator x + G.generator y * G.generator y := by abel
    rw [Restricted.quad, polyQuad]
    have hsplit : (∑ i : G.Index, ∑ j : G.Index,
          X i * X j * C (G.model.coord k (G.model.v i * G.model.v j))) =
        (∑ i : G.Index, X i * X i * C (G.model.coord k (G.model.v i * G.model.v i))) +
        (∑ i : G.Index, ∑ j : G.Index,
          if i = j then 0 else X i * X j * C (G.model.coord k (G.model.v i * G.model.v j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ∑ j : G.Index, X i * X j * C (G.model.coord k (G.model.v i * G.model.v j)) =
          (∑ j : G.Index, if i = j then X i * X j * C (G.model.coord k (G.model.v i * G.model.v j)) else 0) +
          (∑ j : G.Index, if i = j then 0 else X i * X j * C (G.model.coord k (G.model.v i * G.model.v j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
      rw [hi]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsplit]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_two]
      congr 2
      have hdiag : G.model.coord k (G.model.v i * G.model.v i) =
          G.lieBasis.coord k (G.rsq (G.lieBasis i)) := by
        rw [Restricted.coord, LinearMap.comp_apply, Restricted.v]
        have hsq : G.model.incl (G.model.basis i) * G.model.incl (G.model.basis i) =
            G.model.incl (G.rsq (G.model.basis i)) := (G.generator_rsq (G.lieBasis i)).symm
        rw [hsq, G.model.proj_incl]
        rfl
      exact hdiag.symm
    · rw [← sum_lt_symm_pair
        (fun i j => if i = j then 0 else X i * X j * C (G.model.coord k (G.model.v i * G.model.v j)))
        (fun i => by simp)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · have hne1 : i ≠ j := ne_of_lt hij
        have hne2 : j ≠ i := ne_of_gt hij
        rw [ite_eq_left hij, ite_eq_left hij, ite_eq_right hne1, ite_eq_right hne2,
          mul_comm (X j) (X i), ← mul_add, ← map_add, ← map_add]
        congr 2
        have hbr_eq : G.model.coord k (G.model.v i * G.model.v j + G.model.v j * G.model.v i) =
            G.lieBasis.coord k ((restrictedLieOfGroup G).bracket (G.lieBasis i) (G.lieBasis j)) := by
          rw [Restricted.coord, LinearMap.comp_apply, Restricted.v, Restricted.v]
          have hgen : G.model.incl (G.model.basis i) * G.model.incl (G.model.basis j) +
              G.model.incl (G.model.basis j) * G.model.incl (G.model.basis i) =
              G.model.incl ((restrictedLieOfGroup G).bracket (G.model.basis i) (G.model.basis j)) :=
            hgen_br (G.lieBasis i) (G.lieBasis j)
          rw [hgen, G.model.proj_incl]
          rfl
        exact hbr_eq.symm
      · rw [ite_eq_right hij, ite_eq_right hij]
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [C_eq_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | mul_X p₁ k h₁ =>
    rw [((restrictedLieOfGroup G).polyD G.lieBasis).product, G.polyD.product, h₁, hX k]

/-! ### Functoriality for `RestrictedLie.Hom` and `RestrictedLie.Equiv` -/

/-- Pullback of polynomials along a `RestrictedLie.Hom`. -/
def pullQ {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂) :
    MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun j => polyLinear b₁ ((b₂.coord j).comp φ.toLinearMap)

@[simp] theorem pullQ_X {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (j : Fin m) :
    pullQ φ b₁ b₂ (X j) = polyLinear b₁ ((b₂.coord j).comp φ.toLinearMap) :=
  aeval_X _ _

theorem pullQ_linear {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (f : L₂ →ₗ[K] K) :
    pullQ φ b₁ b₂ (polyLinear b₂ f) = polyLinear b₁ (f.comp φ.toLinearMap) := by
  simp only [polyLinear, map_sum, map_mul, pullQ_X, C_eq_algebraMap, AlgHom.commutes,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hexp : ∑ j : Fin m, (b₂.coord j (φ (b₁ i))) * f (b₂ j) = f (φ (b₁ i)) := by
    simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] using
      congrArg f (b₂.sum_repr (φ (b₁ i)))
  simp only [mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, LinearMap.comp_apply]
  change X i * (algebraMap K (MvPolynomial (Fin n) K)) (∑ j : Fin m, b₂.coord j (φ (b₁ i)) * f (b₂ j)) = _
  rw [hexp]
  rfl

theorem pullQ_homogeneous {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    {q : ℕ} {p : MvPolynomial (Fin m) K} (hp : p.IsHomogeneous q) :
    (pullQ φ b₁ b₂ p).IsHomogeneous q := by
  have hmon : ∀ (d : Fin m →₀ ℕ) (r : K),
      (pullQ φ b₁ b₂ (monomial d r)).IsHomogeneous (Finsupp.degree d) := by
    intro d r
    induction d using Finsupp.induction₂ with
    | zero =>
      rw [monomial_zero', pullQ, aeval_C, map_zero]
      exact isHomogeneous_C _ _
    | add_single j k a _ _ ih =>
      clear * - φ b₁ b₂ j k a ih
      induction k with
      | zero => simpa only [Finsupp.single_zero, add_zero] using ih
      | succ k hk =>
        have hstep : monomial (a + Finsupp.single j (k + 1)) r =
            monomial (a + Finsupp.single j k) r * X j := by
          rw [X, monomial_mul_monomial, mul_one, Finsupp.single_add, ← add_assoc]
        rw [hstep, map_mul, pullQ_X, Finsupp.single_add, ← add_assoc, map_add, Finsupp.degree_single]
        exact hk.mul (polyLinear_homogeneous b₁ _)
  have hp' := Vertex.hom_nat.mpr hp
  rw [p.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro d hd
  have hdeg : Finsupp.degree d = q := Int.natCast_inj.mp (hp' (mem_support_iff.mp hd))
  rw [← hdeg]
  exact hmon d _

theorem polyAtVector_pullQ {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (x : L₁) (p : MvPolynomial (Fin m) K) :
    polyAtVector b₁ x (pullQ φ b₁ b₂ p) = polyAtVector b₂ (φ x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pullQ]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, pullQ_X, polyAtVector_linear, polyAtVector_X, hp]
    rfl

private theorem sum_sq_char_two {R : Type} [CommRing R] [Algebra K R] {r : ℕ} (g : Fin r → R) :
    (∑ i : Fin r, g i) ^ 2 = ∑ i : Fin r, g i ^ 2 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← ih]
    set a := ∑ i : Fin k, g i.castSucc
    set b := g (Fin.last k)
    calc
      (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [CharTwo.twice K, add_zero]

private theorem mul_sum_split {R : Type} [CommRing R] {r : ℕ} (u v : Fin r → R) :
    (∑ i : Fin r, u i) * (∑ j : Fin r, v j) =
      (∑ i : Fin r, u i * v i) +
      ∑ i : Fin r, ∑ j : Fin r, if i < j then u i * v j + u j * v i else 0 := by
  rw [Finset.sum_mul_sum]
  have h1 : (∑ i : Fin r, ∑ j : Fin r, u i * v j) =
      (∑ i : Fin r, u i * v i) +
      (∑ i : Fin r, ∑ j : Fin r, if i = j then 0 else u i * v j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ∑ j : Fin r, u i * v j =
        (∑ j : Fin r, if i = j then u i * v j else 0) +
        (∑ j : Fin r, if i = j then 0 else u i * v j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
    rw [hi]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h1]
  congr 1
  rw [← sum_lt_symm_pair (fun i j => if i = j then 0 else u i * v j) (fun i => by simp)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp [hij, ne_of_lt hij, ne_of_gt hij]
  · simp [hij]

omit [CharP K 2] in
private theorem pullQ_cross_helper (M : Fin n → Fin m → K) (c : Fin m → Fin m → K) :
    (∑ r : Fin m, ∑ s : Fin m,
      if r < s then
        (∑ i : Fin n, X i * C (M i r)) * (∑ i : Fin n, X i * C (M i s)) * C (c r s)
      else 0) =
    (∑ i : Fin n, X i ^ 2 *
      C (∑ r : Fin m, ∑ s : Fin m, if r < s then M i r * M i s * c r s else 0)) +
    (∑ i : Fin n, ∑ j : Fin n, if i < j then
      X i * X j * C (∑ r : Fin m, ∑ s : Fin m,
        if r < s then (M i r * M j s + M j r * M i s) * c r s else 0)
      else 0) := by
  have h1 : ∀ r s : Fin m,
      (if r < s then
        (∑ i : Fin n, X i * C (M i r)) * (∑ i : Fin n, X i * C (M i s)) * C (c r s)
      else 0) =
      (∑ i : Fin n, if r < s then X i ^ 2 * C (M i r * M i s * c r s) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then
        if r < s then X i * X j * C ((M i r * M j s + M j r * M i s) * c r s) else 0
        else 0) := by
    intro r s
    by_cases hrs : r < s
    · rw [ite_eq_left hrs, mul_sum_split, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [ite_eq_left hrs, map_mul, map_mul, pow_two]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hrs, map_mul, map_add, map_mul, map_mul]
          ring
        · rw [ite_eq_right hij, ite_eq_right hij, zero_mul]
    · rw [ite_eq_right hrs]
      have hz1 : (∑ i : Fin n, if r < s then X i ^ 2 * C (M i r * M i s * c r s) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => ite_eq_right hrs
      have hz2 : (∑ i : Fin n, ∑ j : Fin n, if i < j then
          if r < s then X i * X j * C ((M i r * M j s + M j r * M i s) * c r s) else 0 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rw [ite_eq_right hrs, ite_self]
      rw [hz1, hz2, add_zero]
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases hrs : r < s
    · rw [ite_eq_left hrs, ite_eq_left hrs]
    · rw [ite_eq_right hrs, ite_eq_right hrs, map_zero, mul_zero]
  · rw [Finset.sum_comm]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij]
      simp only [ite_eq_left hij, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases hrs : r < s
      · rw [ite_eq_left hrs, ite_eq_left hrs]
      · rw [ite_eq_right hrs, ite_eq_right hrs, map_zero, mul_zero]
    · rw [ite_eq_right hij]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ite_eq_right hij

theorem pullQ_polyQuad {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (f : L₂ →ₗ[K] K) :
    pullQ φ b₁ b₂ (RL₂.polyQuad b₂ f) = RL₁.polyQuad b₁ (f.comp φ.toLinearMap) := by
  let M (i : Fin n) (r : Fin m) : K := b₂.repr (φ (b₁ i)) r
  have hpullX (r : Fin m) : pullQ φ b₁ b₂ (X r) = ∑ i : Fin n, X i * C (M i r) := pullQ_X φ b₁ b₂ r
  have hphi (i : Fin n) : φ.toLinearMap (b₁ i) = ∑ r : Fin m, M i r • b₂ r :=
    (b₂.sum_repr (φ (b₁ i))).symm
  rw [polyQuad, map_add, map_sum, map_sum]
  have hsqTerm : ∑ r : Fin m, pullQ φ b₁ b₂ (X r ^ 2 * C (f (RL₂.rsq (b₂ r)))) =
      ∑ i : Fin n, X i ^ 2 * C (∑ r : Fin m, M i r ^ 2 * f (RL₂.rsq (b₂ r))) := by
    have h1 : ∀ r : Fin m, pullQ φ b₁ b₂ (X r ^ 2 * C (f (RL₂.rsq (b₂ r)))) =
        ∑ i : Fin n, X i ^ 2 * C (M i r ^ 2 * f (RL₂.rsq (b₂ r))) := by
      intro r
      rw [map_mul, map_pow, hpullX, sum_sq_char_two (K := K), pullQ, aeval_C, C_eq_algebraMap,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← C_eq_algebraMap, ← map_pow, mul_assoc, ← map_mul]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_sum, Finset.mul_sum]
  have hcrossEq :
      (∑ r : Fin m, pullQ φ b₁ b₂
        (∑ s : Fin m, if r < s then X r * X s * C (f (RL₂.bracket (b₂ r) (b₂ s))) else 0)) =
      ∑ r : Fin m, ∑ s : Fin m,
        if r < s then
          (∑ i : Fin n, X i * C (M i r)) * (∑ i : Fin n, X i * C (M i s)) *
            C (f (RL₂.bracket (b₂ r) (b₂ s)))
        else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hrs : r < s
    · rw [ite_eq_left hrs, ite_eq_left hrs, map_mul, map_mul, hpullX, hpullX, pullQ, aeval_C,
        C_eq_algebraMap]
    · rw [ite_eq_right hrs, ite_eq_right hrs, map_zero]
  rw [hsqTerm, hcrossEq, pullQ_cross_helper M (fun r s => f (RL₂.bracket (b₂ r) (b₂ s))),
    ← add_assoc, ← Finset.sum_add_distrib, polyQuad]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← map_add]
    congr 2
    rw [LinearMap.comp_apply, φ.map_rsq', hphi i, RL₂.rsq_fin_sum, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [RL₂.rsq_smul, map_smul, smul_eq_mul]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hrs : r < s
      · simp only [hrs, ite_true, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      · simp [hrs]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true]
      congr 2
      rw [LinearMap.comp_apply, φ.map_bracket', hphi i, hphi j]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      rw [← sum_lt_symm_pair (fun r s => M j s * (M i r * f (RL₂.bracket (b₂ r) (b₂ s))))
        (fun r => by rw [RL₂.bracket_self, map_zero, mul_zero, mul_zero])]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases hrs : r < s
      · simp only [hrs, ite_true, RL₂.bracket_comm (b₂ s) (b₂ r)]; ring
      · simp [hrs]
    · simp [hij]

theorem pullQ_d {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (p : MvPolynomial (Fin m) K) :
    (RL₁.polyD b₁).d (pullQ φ b₁ b₂ p) = pullQ φ b₁ b₂ ((RL₂.polyD b₂).d p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hj : (RL₁.polyD b₁).d (pullQ φ b₁ b₂ (X j)) = pullQ φ b₁ b₂ ((RL₂.polyD b₂).d (X j)) := by
      change RL₁.polyDer b₁ (pullQ φ b₁ b₂ (X j)) = pullQ φ b₁ b₂ (RL₂.polyDer b₂ (X j))
      rw [pullQ_X, RL₁.polyDer_linear, RL₂.polyDer_X, pullQ_polyQuad]
    rw [map_mul, (RL₁.polyD b₁).product, (RL₂.polyD b₂).product, map_add, map_mul, map_mul, hp, hj]

/-- Pullback on cohomology induced by a `RestrictedLie.Hom`. -/
def pullH {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂) :
    (RL₂.polyD b₂).H →ₐ[K] (RL₁.polyD b₁).H :=
  (RL₂.polyD b₂).map (RL₁.polyD b₁) (pullQ φ b₁ b₂) (pullQ_d φ b₁ b₂)

theorem pullH_graded {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    {q : ℕ} {x : (RL₂.polyD b₂).H}
    (hx : x ∈ (RL₂.polyD b₂).piece (homogeneousSubmodule (Fin m) K q)) :
    pullH φ b₁ b₂ x ∈ (RL₁.polyD b₁).piece (homogeneousSubmodule (Fin n) K q) := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨(RL₂.polyD b₂).mapCycles (RL₁.polyD b₁) (pullQ φ b₁ b₂) (pullQ_d φ b₁ b₂) z,
    pullQ_homogeneous φ b₁ b₂ hz, rfl⟩

/-- Pullback on reduced nullcone coordinate rings induced by a `RestrictedLie.Hom`. -/
def pullCone {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂) :
    (RL₂.polyD b₂).Cone →ₐ[K] (RL₁.polyD b₁).Cone :=
  Ideal.Quotient.liftₐ _ ((RL₁.polyD b₁).restrict.comp (pullQ φ b₁ b₂)) (by
    have heq : ∀ y ∈ (RL₂.polyD b₂).equations, pullQ φ b₁ b₂ y ∈ (RL₁.polyD b₁).equations := by
      intro y hy
      change y ∈ Submodule.span _ (Set.range (RL₂.polyD b₂).d) at hy
      induction hy using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, rfl⟩ := hu
        rw [← pullQ_d]
        exact Ideal.subset_span ⟨pullQ φ b₁ b₂ a, rfl⟩
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
      | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
    intro p ⟨k, hk⟩
    have hmem := heq (p ^ k) hk
    rw [map_pow] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨k, hmem⟩)

@[simp] theorem pullCone_restrict {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (p : MvPolynomial (Fin m) K) :
    pullCone φ b₁ b₂ ((RL₂.polyD b₂).restrict p) = (RL₁.polyD b₁).restrict (pullQ φ b₁ b₂ p) := rfl

theorem eval_pullH {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (x : (RL₂.polyD b₂).H) :
    (RL₁.polyD b₁).eval (pullH φ b₁ b₂ x) = pullCone φ b₁ b₂ ((RL₂.polyD b₂).eval x) := by
  obtain ⟨z, rfl⟩ := (RL₂.polyD b₂).cls_surjective x
  rfl

theorem polyConeEval_pullCone {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (φ : Hom RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (x : L₁) (hx : RL₁.rsq x = 0) (y : (RL₂.polyD b₂).Cone) :
    RL₁.polyConeEval b₁ x hx (pullCone φ b₁ b₂ y) =
      RL₂.polyConeEval b₂ (φ x) (by rw [← φ.map_rsq, hx, map_zero]) y := by
  obtain ⟨p, rfl⟩ := (RL₂.polyD b₂).restrict_surjective y
  exact polyAtVector_pullQ φ b₁ b₂ x p

def Hom.id (RL : RestrictedLie K L) : Hom RL RL :=
  ⟨LinearMap.id, fun _ _ => rfl, fun _ => rfl⟩

theorem pullQ_id (RL : RestrictedLie K L) (b : Module.Basis (Fin n) K L) :
    pullQ (Hom.id RL) b b = AlgHom.id K (MvPolynomial (Fin n) K) := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [pullQ_X, AlgHom.id_apply]
  exact polyLinear_coord b k

theorem pullQ_comp {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    {RL₃ : RestrictedLie K L₃}
    (ψ : Hom RL₂ RL₃) (φ : Hom RL₁ RL₂)
    (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (b₃ : Module.Basis (Fin l) K L₃) :
    (pullQ φ b₁ b₂).comp (pullQ ψ b₂ b₃) = pullQ (ψ.comp φ) b₁ b₃ := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [AlgHom.comp_apply, pullQ_X, pullQ_X, pullQ_linear]
  rfl

theorem pullH_comp {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    {RL₃ : RestrictedLie K L₃}
    (ψ : Hom RL₂ RL₃) (φ : Hom RL₁ RL₂)
    (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (b₃ : Module.Basis (Fin l) K L₃) (x : (RL₃.polyD b₃).H) :
    pullH φ b₁ b₂ (pullH ψ b₂ b₃ x) = pullH (ψ.comp φ) b₁ b₃ x := by
  obtain ⟨z, rfl⟩ := (RL₃.polyD b₃).cls_surjective x
  apply congrArg (RL₁.polyD b₁).cls
  apply Subtype.ext
  exact AlgHom.congr_fun (pullQ_comp ψ φ b₁ b₂ b₃) z.val

theorem pullCone_comp {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    {RL₃ : RestrictedLie K L₃}
    (ψ : Hom RL₂ RL₃) (φ : Hom RL₁ RL₂)
    (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (b₃ : Module.Basis (Fin l) K L₃) (y : (RL₃.polyD b₃).Cone) :
    pullCone φ b₁ b₂ (pullCone ψ b₂ b₃ y) = pullCone (ψ.comp φ) b₁ b₃ y := by
  obtain ⟨p, rfl⟩ := (RL₃.polyD b₃).restrict_surjective y
  rw [pullCone_restrict, pullCone_restrict, pullCone_restrict]
  exact congrArg (RL₁.polyD b₁).restrict (AlgHom.congr_fun (pullQ_comp ψ φ b₁ b₂ b₃) p)

/-- A `RestrictedLie.Equiv` induces a `K`-algebra isomorphism on polynomial cohomology. -/
def equivPullH {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (e : Equiv RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂) :
    (RL₂.polyD b₂).H ≃ₐ[K] (RL₁.polyD b₁).H :=
  AlgEquiv.ofAlgHom (pullH e.toHom b₁ b₂) (pullH e.symm.toHom b₂ b₁)
    (by
      apply AlgHom.ext; intro x
      rw [AlgHom.comp_apply, AlgHom.id_apply, pullH_comp]
      obtain ⟨z, rfl⟩ := (RL₁.polyD b₁).cls_surjective x
      apply congrArg (RL₁.polyD b₁).cls
      apply Subtype.ext
      have hcomp : e.symm.toHom.comp e.toHom = Hom.id RL₁ :=
        Hom.ext fun v => e.toLinearEquiv.symm_apply_apply v
      change pullQ (e.symm.toHom.comp e.toHom) b₁ b₁ z.val = z.val
      rw [hcomp, pullQ_id, AlgHom.id_apply])
    (by
      apply AlgHom.ext; intro x
      rw [AlgHom.comp_apply, AlgHom.id_apply, pullH_comp]
      obtain ⟨z, rfl⟩ := (RL₂.polyD b₂).cls_surjective x
      apply congrArg (RL₂.polyD b₂).cls
      apply Subtype.ext
      have hcomp : e.toHom.comp e.symm.toHom = Hom.id RL₂ :=
        Hom.ext fun v => e.toLinearEquiv.apply_symm_apply v
      change pullQ (e.toHom.comp e.symm.toHom) b₂ b₂ z.val = z.val
      rw [hcomp, pullQ_id, AlgHom.id_apply])

/-- A `RestrictedLie.Equiv` induces a `K`-algebra isomorphism on reduced nullcones. -/
def equivPullCone {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (e : Equiv RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂) :
    (RL₂.polyD b₂).Cone ≃ₐ[K] (RL₁.polyD b₁).Cone :=
  AlgEquiv.ofAlgHom (pullCone e.toHom b₁ b₂) (pullCone e.symm.toHom b₂ b₁)
    (by
      apply AlgHom.ext; intro x
      rw [AlgHom.comp_apply, AlgHom.id_apply, pullCone_comp]
      obtain ⟨p, rfl⟩ := (RL₁.polyD b₁).restrict_surjective x
      have hcomp : e.symm.toHom.comp e.toHom = Hom.id RL₁ :=
        Hom.ext fun v => e.toLinearEquiv.symm_apply_apply v
      change (RL₁.polyD b₁).restrict (pullQ (e.symm.toHom.comp e.toHom) b₁ b₁ p) = _
      rw [hcomp, pullQ_id, AlgHom.id_apply])
    (by
      apply AlgHom.ext; intro x
      rw [AlgHom.comp_apply, AlgHom.id_apply, pullCone_comp]
      obtain ⟨p, rfl⟩ := (RL₂.polyD b₂).restrict_surjective x
      have hcomp : e.toHom.comp e.symm.toHom = Hom.id RL₂ :=
        Hom.ext fun v => e.toLinearEquiv.apply_symm_apply v
      change (RL₂.polyD b₂).restrict (pullQ (e.toHom.comp e.symm.toHom) b₂ b₂ p) = _
      rw [hcomp, pullQ_id, AlgHom.id_apply])

theorem eval_equivPullH_symm {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (e : Equiv RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (x : (RL₁.polyD b₁).H) :
    (RL₂.polyD b₂).eval ((equivPullH e b₁ b₂).symm x) =
      (equivPullCone e b₁ b₂).symm ((RL₁.polyD b₁).eval x) :=
  eval_pullH e.symm.toHom b₂ b₁ x

theorem equivPullH_mem_iff {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (e : Equiv RL₁ RL₂) (b₁ : Module.Basis (Fin n) K L₁) (b₂ : Module.Basis (Fin m) K L₂)
    (q : ℕ) (x : (RL₂.polyD b₂).H) :
    equivPullH e b₁ b₂ x ∈ (RL₁.polyD b₁).piece (homogeneousSubmodule (Fin n) K q) ↔
      x ∈ (RL₂.polyD b₂).piece (homogeneousSubmodule (Fin m) K q) :=
  ⟨fun h => by
    have h' := pullH_graded e.symm.toHom b₂ b₁ h
    have heq : pullH e.symm.toHom b₂ b₁ (equivPullH e b₁ b₂ x) = x :=
      (equivPullH e b₁ b₂).symm_apply_apply x
    rwa [heq] at h',
   fun h => pullH_graded e.toHom b₁ b₂ h⟩

/-- Any homogeneous degree-0 chain map between quadratic polynomial differentials that is
injective on cohomology automatically preserves and reflects the total-degree grading. -/
theorem graded_iff_of_injective {ι₁ ι₂ : Type}
    {D₁ : Differential K (MvPolynomial ι₁ K)} {D₂ : Differential K (MvPolynomial ι₂ K)}
    (hQ₁ : Vertex.Quadratic D₁) (hQ₂ : Vertex.Quadratic D₂)
    (f : MvPolynomial ι₁ K →ₐ[K] MvPolynomial ι₂ K)
    (hfd : ∀ p, D₂.d (f p) = f (D₁.d p))
    (hfhom : ∀ q p, p.IsHomogeneous q → (f p).IsHomogeneous q)
    (hinj : Function.Injective (D₁.map D₂ f hfd))
    (q : ℕ) (x : D₁.H) :
    D₁.map D₂ f hfd x ∈ D₂.piece (homogeneousSubmodule ι₂ K q) ↔
      x ∈ D₁.piece (homogeneousSubmodule ι₁ K q) := by
  constructor
  · rintro ⟨w, hw, hwx⟩
    change D₂.cls w = D₁.map D₂ f hfd x at hwx
    obtain ⟨z, rfl⟩ := D₁.cls_surjective x
    let M : ℕ := max q z.val.totalDegree
    have hsum1 : D₁.cls z = ∑ r ∈ Finset.range (M + 1),
        D₁.cls ⟨Vertex.component (r : ℤ) z.val, hQ₁.component_cycle _ z⟩ := by
      rw [← hQ₁.sum_cls z]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right q _))) ?_
      intro r hr1 hr2
      rw [Finset.mem_range] at hr1 hr2
      have h0 : Vertex.component (r : ℤ) z.val = 0 := by
        rw [Vertex.component_nat]
        exact homogeneousComponent_eq_zero r z.val (by omega)
      apply D₁.cls_eq_zero_iff.mpr
      exact ⟨0, by rw [map_zero]; exact h0.symm⟩
    have hsum2 : D₂.cls w = D₂.cls ⟨∑ r ∈ Finset.range (M + 1),
        f (Vertex.component (r : ℤ) z.val), by
        change D₂.d _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hfd]
        have hc : D₁.d (Vertex.component (r : ℤ) z.val) = 0 :=
          (D₁.mem_cycles _).mp (hQ₁.component_cycle (r : ℤ) z)
        rw [hc, map_zero]⟩ := by
      rw [hwx, hsum1, map_sum]
      simp_rw [Differential.map_cls]
      rw [← map_sum]
      apply congrArg D₂.cls
      apply Subtype.ext
      change D₂.cycles.val (∑ x ∈ Finset.range (M + 1), (D₁.mapCycles D₂ f hfd) ⟨Vertex.component (x : ℤ) z.val, hQ₁.component_cycle _ z⟩) = _
      rw [map_sum]
      rfl
    obtain ⟨y, hy⟩ := D₂.cls_eq_iff.mp hsum2
    have hzero_ne : ∀ r ∈ Finset.range (M + 1), r ≠ q →
        D₁.cls ⟨Vertex.component (r : ℤ) z.val, hQ₁.component_cycle _ z⟩ = 0 := by
      intro r hr hrq
      apply hinj
      rw [map_zero]
      apply D₂.cls_eq_zero_iff.mpr
      refine ⟨Vertex.component ((r : ℤ) - 1) y, ?_⟩
      rw [hQ₂.d_component, sub_add_cancel, hy, map_sub, map_sum]
      have hw0 : Vertex.component (r : ℤ) w.val = 0 := by
        have hhomw : Vertex.Hom (q : ℤ) w.val := Vertex.hom_nat.mpr hw
        rw [hhomw.component_eq, ite_eq_right (by omega)]
      have hterm : ∀ m ∈ Finset.range (M + 1),
          Vertex.component (r : ℤ) (f (Vertex.component (m : ℤ) z.val)) =
            if m = r then f (Vertex.component (r : ℤ) z.val) else 0 := by
        intro m _
        have hhm : (f (Vertex.component (m : ℤ) z.val)).IsHomogeneous m :=
          hfhom m _ (by
            rw [Vertex.component_nat]
            exact (mem_homogeneousSubmodule _ _).mp (homogeneousComponent_mem m z.val))
        rw [(Vertex.hom_nat.mpr hhm).component_eq]
        by_cases hmr : m = r
        · subst hmr; simp
        · simp [hmr, Ne.symm hmr]
      rw [hw0, zero_sub, Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ r, ite_eq_left hr]
      exact CharTwo.neg_eq _
    rw [hsum1, Finset.sum_eq_single q]
    · refine ⟨⟨Vertex.component (q : ℤ) z.val, hQ₁.component_cycle _ z⟩, ?_, rfl⟩
      change Vertex.component (q : ℤ) z.val ∈ homogeneousSubmodule ι₁ K q
      rw [Vertex.component_nat]
      exact homogeneousComponent_mem q z.val
    · intro r hr hrq; exact hzero_ne r hr hrq
    · intro hqM; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left q _))) hqM
  · rintro ⟨z, hz, rfl⟩
    exact ⟨D₁.mapCycles D₂ f hfd z, hfhom q z.val hz, rfl⟩

end RestrictedLie
end PolyD

/-! ### Central toral line cohomology invariance on `Polynomial Q` -/

section PolyExt
variable {K Q : Type} [Field K] [CommRing Q] [Algebra K Q]

/-- Coefficientwise application of a derivation `D.d` on `Polynomial Q`. -/
def polyMapD (D : Differential K Q) (f : Polynomial Q) : Polynomial Q :=
  f.sum fun n r => Polynomial.monomial n (D.d r)

theorem coeff_polyMapD (D : Differential K Q) (f : Polynomial Q) (n : ℕ) :
    (polyMapD D f).coeff n = D.d (f.coeff n) := by
  rw [polyMapD, Polynomial.sum_def]
  change Polynomial.lcoeff Q n (∑ m ∈ f.support, Polynomial.monomial m (D.d (f.coeff m))) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [hmn]
    · intro h; exact absurd hn h
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    exact Finset.sum_eq_zero fun m hm => by
      have hmn : m ≠ n := fun h => hn (h ▸ hm)
      simp [hmn]

theorem polyMapD_add (D : Differential K Q) (f g : Polynomial Q) :
    polyMapD D (f + g) = polyMapD D f + polyMapD D g := by
  ext n; simp [coeff_polyMapD]

theorem polyMapD_smul (D : Differential K Q) (a : K) (f : Polynomial Q) :
    polyMapD D (a • f) = a • polyMapD D f := by
  ext n; simp [coeff_polyMapD]

theorem polyMapD_mul (D : Differential K Q) (f g : Polynomial Q) :
    polyMapD D (f * g) = f * polyMapD D g + g * polyMapD D f := by
  ext n
  rw [coeff_polyMapD, Polynomial.coeff_mul, map_sum, Polynomial.coeff_add,
    Polynomial.coeff_mul, Polynomial.coeff_mul, ← Finset.sum_add_distrib]
  have hswap : ∑ p ∈ Finset.antidiagonal n, g.coeff p.1 * (polyMapD D f).coeff p.2 =
      ∑ p ∈ Finset.antidiagonal n, g.coeff p.2 * D.d (f.coeff p.1) := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => by rw [coeff_polyMapD]; rfl
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by rw [D.product, coeff_polyMapD]

theorem polyMapD_C (D : Differential K Q) (r : Q) :
    polyMapD D (Polynomial.C r) = Polynomial.C (D.d r) := by
  ext n
  rw [coeff_polyMapD, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem polyMapD_X (D : Differential K Q) : polyMapD D Polynomial.X = 0 := by
  ext n
  rw [coeff_polyMapD, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs
  · exact D.d.map_one_eq_zero
  · exact map_zero D.d

theorem polyMapD_sq (D : Differential K Q) (f : Polynomial Q) :
    polyMapD D (polyMapD D f) = 0 := by
  ext n; simp [coeff_polyMapD, D.sq]

theorem polyMapD_derivative (D : Differential K Q) (f : Polynomial Q) :
    polyMapD D f.derivative = (polyMapD D f).derivative := by
  ext n
  rw [coeff_polyMapD, Polynomial.coeff_derivative, Polynomial.coeff_derivative, coeff_polyMapD,
    ← Nat.cast_succ, mul_comm _ ((n + 1 : ℕ) : Q), mul_comm _ ((n + 1 : ℕ) : Q),
    ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

variable [CharP K 2]

private theorem nsmul_char_two (K : Type) [Field K] [CharP K 2]
    {M : Type} [AddCommMonoid M] [Module K M] (n : ℕ) (x : M) :
    n • x = if n % 2 = 1 then x else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih]
    by_cases hk : k % 2 = 1
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, CharTwo.twice K]
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hk, hk1]

theorem derivative_derivative_char_two (K : Type) [Field K] [CharP K 2]
    {Q : Type} [CommRing Q] [Algebra K Q] (f : Polynomial Q) :
    f.derivative.derivative = 0 := by
  ext n
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.coeff_zero,
    ← Nat.cast_succ, ← Nat.cast_succ, mul_assoc, mul_comm (f.coeff _), ← Nat.cast_mul,
    ← nsmul_eq_mul, nsmul_char_two K]
  have heven : ((n + 1 + 1) * (n + 1)) % 2 = 0 := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m + 1 + 1) * (m + m + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring,
        Nat.mul_mod_right]
    · rw [show (2 * m + 1 + 1 + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 3) * (m + 1)) by ring,
        Nat.mul_mod_right]
  simp [heven]

/-- Extended derivation on `Polynomial Q` with `d(X) = X² + C c` (`D.d c = 0`). -/
def polyExtDer (D : Differential K Q) (c : Q) :
    Derivation K (Polynomial Q) (Polynomial Q) where
  toFun f := polyMapD D f + f.derivative * (Polynomial.X ^ 2 + Polynomial.C c)
  map_add' f g := by
    rw [polyMapD_add, Polynomial.derivative_add, add_mul]; abel
  map_smul' a f := by
    simp only [RingHom.id_apply, polyMapD_smul, Polynomial.derivative_smul, smul_mul_assoc, smul_add]
  map_one_eq_zero' := by
    change polyMapD D (Polynomial.C 1) + Polynomial.derivative 1 * _ = 0
    rw [polyMapD_C, D.d.map_one_eq_zero, map_zero, Polynomial.derivative_one, zero_mul, add_zero]
  leibniz' f g := by
    change polyMapD D (f * g) + (f * g).derivative * (Polynomial.X ^ 2 + Polynomial.C c) =
      f * (polyMapD D g + g.derivative * (Polynomial.X ^ 2 + Polynomial.C c)) +
      g * (polyMapD D f + f.derivative * (Polynomial.X ^ 2 + Polynomial.C c))
    rw [polyMapD_mul, Polynomial.derivative_mul]
    ring

theorem polyExtDer_sq (D : Differential K Q) (c : Q) (hc : D.d c = 0) (f : Polynomial Q) :
    polyExtDer D c (polyExtDer D c f) = 0 := by
  have hq0 : polyMapD D (Polynomial.X ^ 2 + Polynomial.C c) = 0 := by
    rw [polyMapD_add, pow_two, polyMapD_mul, polyMapD_X, mul_zero, add_zero, polyMapD_C, hc, map_zero,
      add_zero]
  have hdq0 : (Polynomial.X ^ 2 + Polynomial.C c).derivative = 0 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_C, mul_one, add_zero, pow_one]
    have h2 : (Polynomial.C (2 : Q) : Polynomial Q) = 0 := by
      rw [show (2 : Q) = 1 + 1 from one_add_one_eq_two.symm, CharTwo.twice K (1 : Q), map_zero]
    rw [show ((2 : ℕ) : Q) = 2 from rfl, h2, zero_mul]
  change polyMapD D (polyMapD D f + f.derivative * (Polynomial.X ^ 2 + Polynomial.C c)) +
    (polyMapD D f + f.derivative * (Polynomial.X ^ 2 + Polynomial.C c)).derivative *
      (Polynomial.X ^ 2 + Polynomial.C c) = 0
  rw [polyMapD_add, polyMapD_sq, zero_add, polyMapD_mul, hq0, mul_zero, zero_add,
    polyMapD_derivative, Polynomial.derivative_add, Polynomial.derivative_mul,
    derivative_derivative_char_two K, hdq0, zero_mul, mul_zero, add_zero, add_zero,
    mul_comm (Polynomial.X ^ 2 + Polynomial.C c)]
  exact CharTwo.twice K _

/-- The extended differential algebra `(Polynomial Q, dExt)` for a central toral extension. -/
def polyExtD (D : Differential K Q) (c : Q) (hc : D.d c = 0) : Differential K (Polynomial Q) :=
  ⟨polyExtDer D c, polyExtDer_sq D c hc⟩

@[simp] theorem polyExtD_C (D : Differential K Q) (c : Q) (hc : D.d c = 0) (r : Q) :
    (polyExtD D c hc).d (Polynomial.C r) = Polynomial.C (D.d r) := by
  change polyMapD D (Polynomial.C r) + (Polynomial.C r).derivative * _ = _
  rw [polyMapD_C, Polynomial.derivative_C, zero_mul, add_zero]

@[simp] theorem polyExtD_X (D : Differential K Q) (c : Q) (hc : D.d c = 0) :
    (polyExtD D c hc).d Polynomial.X = Polynomial.X ^ 2 + Polynomial.C c := by
  change polyMapD D Polynomial.X + Polynomial.X.derivative * _ = _
  rw [polyMapD_X, Polynomial.derivative_X, zero_add, one_mul]

private theorem coeff_derivative_even (K : Type) [Field K] [CharP K 2]
    {Q : Type} [CommRing Q] [Algebra K Q] (f : Polynomial Q) (m : ℕ) :
    f.derivative.coeff (2 * m) = f.coeff (2 * m + 1) := by
  rw [Polynomial.coeff_derivative, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, nsmul_char_two K]
  have hodd : (2 * m + 1) % 2 = 1 := by omega
  simp [hodd]

private theorem coeff_derivative_odd (K : Type) [Field K] [CharP K 2]
    {Q : Type} [CommRing Q] [Algebra K Q] (f : Polynomial Q) (m : ℕ) :
    f.derivative.coeff (2 * m + 1) = 0 := by
  rw [Polynomial.coeff_derivative, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, nsmul_char_two K]
  have heven : (2 * m + 1 + 1) % 2 = 0 := by omega
  simp [heven]

theorem coeff_polyExtD_zero (D : Differential K Q) (c : Q) (hc : D.d c = 0) (f : Polynomial Q) :
    ((polyExtD D c hc).d f).coeff 0 = D.d (f.coeff 0) + c * f.coeff 1 := by
  change (polyMapD D f + f.derivative * (Polynomial.X ^ 2 + Polynomial.C c)).coeff 0 = _
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_add, coeff_polyMapD,
    Polynomial.coeff_mul_X_pow', ite_eq_right (by omega : ¬ 2 ≤ 0), zero_add,
    Polynomial.coeff_mul_C, mul_comm, show (0 : ℕ) = 2 * 0 from rfl, coeff_derivative_even K]

theorem coeff_polyExtD_even_succ (D : Differential K Q) (c : Q) (hc : D.d c = 0)
    (f : Polynomial Q) (m : ℕ) :
    ((polyExtD D c hc).d f).coeff (2 * m + 2) =
      D.d (f.coeff (2 * m + 2)) + f.coeff (2 * m + 1) + c * f.coeff (2 * m + 3) := by
  change (polyMapD D f + f.derivative * (Polynomial.X ^ 2 + Polynomial.C c)).coeff (2 * m + 2) = _
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_add, coeff_polyMapD,
    Polynomial.coeff_mul_X_pow', ite_eq_left (by omega : 2 ≤ 2 * m + 2),
    show 2 * m + 2 - 2 = 2 * m by omega, coeff_derivative_even K,
    Polynomial.coeff_mul_C, mul_comm _ c,
    show 2 * m + 2 = 2 * (m + 1) by omega, coeff_derivative_even K,
    show 2 * (m + 1) + 1 = 2 * m + 3 by omega, add_assoc]

theorem coeff_polyExtD_odd (D : Differential K Q) (c : Q) (hc : D.d c = 0)
    (f : Polynomial Q) (m : ℕ) :
    ((polyExtD D c hc).d f).coeff (2 * m + 1) = D.d (f.coeff (2 * m + 1)) := by
  change (polyMapD D f + f.derivative * (Polynomial.X ^ 2 + Polynomial.C c)).coeff (2 * m + 1) = _
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_add, coeff_polyMapD,
    Polynomial.coeff_mul_C, coeff_derivative_odd K, zero_mul, add_zero]
  by_cases hm : m = 0
  · subst hm
    rw [Polynomial.coeff_mul_X_pow', ite_eq_right (by omega), add_zero]
  · rw [Polynomial.coeff_mul_X_pow', ite_eq_left (by omega : 2 ≤ 2 * m + 1),
      show 2 * m + 1 - 2 = 2 * (m - 1) + 1 by omega, coeff_derivative_odd K, add_zero]

/-- `Polynomial.C` as a `K`-algebra homomorphism `Q →ₐ[K] Polynomial Q`. -/
def polyCAlgHom (K Q : Type) [Field K] [CommRing Q] [Algebra K Q] : Q →ₐ[K] Polynomial Q :=
  { Polynomial.C with commutes' := fun _ => rfl }

theorem polyExtD_C_comm (D : Differential K Q) (c : Q) (hc : D.d c = 0) (r : Q) :
    (polyExtD D c hc).d (polyCAlgHom K Q r) = polyCAlgHom K Q (D.d r) :=
  polyExtD_C D c hc r

/-- Cohomology invariance for a central toral extension on `Polynomial Q`:
`Polynomial.C` induces a `K`-algebra isomorphism `D.H ≃ₐ[K] (polyExtD D c hc).H`. -/
theorem polyExt_cohom_bijective (D : Differential K Q) (c : Q) (hc : D.d c = 0) :
    Function.Bijective (D.map (polyExtD D c hc) (polyCAlgHom K Q) (polyExtD_C_comm D c hc)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := D.cls_surjective x
    obtain ⟨h, hh⟩ := (polyExtD D c hc).cls_eq_zero_iff.mp hx
    change (polyExtD D c hc).d h = Polynomial.C z.val at hh
    have hodd : ∀ t m : ℕ, h.natDegree < 2 * m + 1 + 2 * t → ∃ w : Q, D.d w = h.coeff (2 * m + 1) := by
      intro t
      induction t with
      | zero =>
        intro m hm
        exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
      | succ t ih =>
        intro m hm
        obtain ⟨w, hw⟩ := ih (m + 1) (by omega)
        have heq := congrArg (fun p : Polynomial Q => p.coeff (2 * m + 2)) hh
        rw [coeff_polyExtD_even_succ, Polynomial.coeff_C_of_ne_zero (by omega)] at heq
        refine ⟨h.coeff (2 * m + 2) + c * w, ?_⟩
        rw [map_add, D.product, hc, mul_zero, add_zero, hw]
        apply (module_add_eq_zero (K := K)).mp
        calc
          D.d (h.coeff (2 * m + 2)) + c * h.coeff (2 * m + 3) + h.coeff (2 * m + 1)
              = D.d (h.coeff (2 * m + 2)) + h.coeff (2 * m + 1) + c * h.coeff (2 * m + 3) := by abel
          _ = 0 := heq
    obtain ⟨w₀, hw₀⟩ := hodd (h.natDegree + 1) 0 (by omega)
    apply D.cls_eq_zero_iff.mpr
    refine ⟨h.coeff 0 + c * w₀, ?_⟩
    have h0 := congrArg (fun p : Polynomial Q => p.coeff 0) hh
    rw [coeff_polyExtD_zero, Polynomial.coeff_C_zero] at h0
    rw [map_add, D.product, hc, mul_zero, add_zero, hw₀, h0]
  · have hsurj : ∀ (N : ℕ) (g : Polynomial Q) (hg : (polyExtD D c hc).d g = 0),
        (∀ n > N, g.coeff n = 0) →
        ∃ z : D.cycles, D.map (polyExtD D c hc) (polyCAlgHom K Q) (polyExtD_C_comm D c hc) (D.cls z) =
          (polyExtD D c hc).cls ⟨g, hg⟩ := by
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro g hg hdeg
        by_cases hN0 : N = 0
        · subst hN0
          have hgC : g = Polynomial.C (g.coeff 0) := by
            ext n
            rcases n with _ | n
            · simp
            · rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n), hdeg (n + 1) (Nat.succ_pos n)]
          have hz0 : D.d (g.coeff 0) = 0 := by
            have h0 := congrArg (fun p : Polynomial Q => p.coeff 0) hg
            rw [coeff_polyExtD_zero, hdeg 1 (by omega), mul_zero, add_zero,
              Polynomial.coeff_zero] at h0
            exact h0
          refine ⟨⟨g.coeff 0, hz0⟩, ?_⟩
          apply congrArg (polyExtD D c hc).cls
          exact Subtype.ext hgC.symm
        · rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨m, rfl⟩
          · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            have hN : N = 2 * m + 2 := by omega
            subst hN
            let a : Q := g.coeff (2 * m + 2)
            let b : Polynomial Q := Polynomial.monomial (2 * m + 1) a
            let g' : Polynomial Q := g + (polyExtD D c hc).d b
            have hg' : (polyExtD D c hc).d g' = 0 := by
              rw [map_add, hg, (polyExtD D c hc).sq, add_zero]
            have hb_coeff (n : ℕ) : b.coeff n = if n = 2 * m + 1 then a else 0 := by
              change Finsupp.single (2 * m + 1) a n = _
              rw [Finsupp.single_apply]
              by_cases h : n = 2 * m + 1
              · rw [ite_eq_left h, ite_eq_left h.symm]
              · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
            have hdb_high (n : ℕ) (hn : n > 2 * m + 1) :
                ((polyExtD D c hc).d b).coeff n = if n = 2 * m + 2 then a else 0 := by
              rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, rfl⟩
              · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
                have hn' : n = 2 * r' + 2 := by omega
                subst hn'
                rw [coeff_polyExtD_even_succ, hb_coeff (2 * r' + 2), hb_coeff (2 * r' + 1),
                  hb_coeff (2 * r' + 3), ite_eq_right (by omega : 2 * r' + 2 ≠ 2 * m + 1),
                  map_zero, zero_add, ite_eq_right (by omega : 2 * r' + 3 ≠ 2 * m + 1),
                  mul_zero, add_zero]
                by_cases hrm : r' = m
                · subst hrm; simp
                · rw [ite_eq_right (by omega : 2 * r' + 1 ≠ 2 * m + 1),
                    ite_eq_right (by omega : 2 * r' + 2 ≠ 2 * m + 2)]
              · rw [coeff_polyExtD_odd, hb_coeff, ite_eq_right (by omega), map_zero, ite_eq_right (by omega)]
            have hdeg' : ∀ n > 2 * m + 1, g'.coeff n = 0 := by
              intro n hn
              rw [Polynomial.coeff_add, hdb_high n hn]
              by_cases hn2 : n = 2 * m + 2
              · subst hn2; simp [a, CharTwo.twice K]
              · rw [ite_eq_right hn2, hdeg n (by omega), add_zero]
            obtain ⟨z, hz⟩ := ih (2 * m + 1) (by omega) g' hg' hdeg'
            refine ⟨z, hz.trans ?_⟩
            apply (polyExtD D c hc).cls_eq_iff.mpr
            refine ⟨b, ?_⟩
            change (polyExtD D c hc).d b = g + (polyExtD D c hc).d b - g
            exact (add_sub_cancel_left g ((polyExtD D c hc).d b)).symm
          · have hcoeff : g.coeff (2 * m + 1) = 0 := by
              have h2 := congrArg (fun p : Polynomial Q => p.coeff (2 * m + 2)) hg
              rw [coeff_polyExtD_even_succ, hdeg (2 * m + 2) (by omega),
                hdeg (2 * m + 3) (by omega), map_zero, mul_zero, zero_add, add_zero,
                Polynomial.coeff_zero] at h2
              exact h2
            have hdeg' : ∀ n > 2 * m, g.coeff n = 0 := by
              intro n hn
              by_cases hn1 : n = 2 * m + 1
              · subst hn1; exact hcoeff
              · exact hdeg n (by omega)
            exact ih (2 * m) (by omega) g hg hdeg'
    intro y
    obtain ⟨g, rfl⟩ := (polyExtD D c hc).cls_surjective y
    obtain ⟨z, hz⟩ := hsurj g.val.natDegree g.val g.prop (fun n hn => Polynomial.coeff_eq_zero_of_natDegree_lt hn)
    exact ⟨D.cls z, hz⟩

/-- `K`-algebra isomorphism `D.H ≃ₐ[K] (polyExtD D c hc).H`. -/
def polyExtCohomEquiv (D : Differential K Q) (c : Q) (hc : D.d c = 0) :
    D.H ≃ₐ[K] (polyExtD D c hc).H :=
  AlgEquiv.ofBijective (D.map (polyExtD D c hc) (polyCAlgHom K Q) (polyExtD_C_comm D c hc))
    (polyExt_cohom_bijective D c hc)

end PolyExt

/-! ### Central toral line cohomology invariance for restricted Lie algebras -/

section CentralSplit
variable {K L : Type} [Field K] [AddCommGroup L] [Module K L] (z₀ : L) (hne : z₀ ≠ 0)

/-- The `z₀`-coordinate functional associated to a linear section `s` of `L → L ⧸ K · z₀`. -/
def centralCoord (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z) : L →ₗ[K] K :=
  let Z : Submodule K L := Submodule.span K {z₀}
  let q : L →ₗ[K] L ⧸ Z := Submodule.mkQ Z
  have hmem (x : L) : x - s (q x) ∈ Z := by
    rw [← Submodule.Quotient.mk_eq_zero Z, ← Submodule.mkQ_apply, map_sub, hs, sub_self]
  let uFun (x : L) : K := (Submodule.mem_span_singleton.mp (hmem x)).choose
  have huSpec (x : L) : uFun x • z₀ = x - s (q x) :=
    (Submodule.mem_span_singleton.mp (hmem x)).choose_spec
  { toFun := uFun
    map_add' := fun x y => by
      have h : (uFun (x + y) - (uFun x + uFun y)) • z₀ = 0 := by
        rw [sub_smul, add_smul, huSpec, huSpec, huSpec, map_add, map_add]; abel
      exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hne)
    map_smul' := fun c x => by
      have h : (uFun (c • x) - c * uFun x) • z₀ = 0 := by
        rw [sub_smul, mul_smul, huSpec, huSpec, map_smul, map_smul, smul_sub]
        exact sub_self _
      exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hne) }

theorem centralCoord_decomp (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z) (x : L) :
    x = s (Submodule.mkQ (Submodule.span K {z₀}) x) + centralCoord z₀ hne s hs x • z₀ := by
  let Z : Submodule K L := Submodule.span K {z₀}
  let q : L →ₗ[K] L ⧸ Z := Submodule.mkQ Z
  have hmem : x - s (q x) ∈ Z := by
    rw [← Submodule.Quotient.mk_eq_zero Z, ← Submodule.mkQ_apply, map_sub, hs, sub_self]
  have hspec : centralCoord z₀ hne s hs x • z₀ = x - s (q x) :=
    (Submodule.mem_span_singleton.mp hmem).choose_spec
  exact eq_add_of_sub_eq' hspec.symm

theorem centralCoord_z0 (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z) :
    centralCoord z₀ hne s hs z₀ = 1 := by
  have hd := centralCoord_decomp z₀ hne s hs z₀
  have hq0 : Submodule.mkQ (Submodule.span K {z₀}) z₀ = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl
  rw [hq0, map_zero, zero_add] at hd
  have h : (centralCoord z₀ hne s hs z₀ - 1) • z₀ = 0 := by
    rw [sub_smul, one_smul, ← hd, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hne)

theorem centralCoord_sec (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (z : L ⧸ Submodule.span K {z₀}) :
    centralCoord z₀ hne s hs (s z) = 0 := by
  have hd := centralCoord_decomp z₀ hne s hs (s z)
  rw [hs z] at hd
  have h : centralCoord z₀ hne s hs (s z) • z₀ = 0 := by
    have h0 := congrArg (fun v => v - s z) hd
    simpa using h0.symm
  exact (smul_eq_zero.mp h).resolve_right hne

/-- Split basis `Fin (n + 1)` of `L` from a `Fin n`-basis `bQ` of `L ⧸ K · z₀` and section `s`:
`0 ↦ z₀`, `i.succ ↦ s (bQ i)`. -/
def centralSplitBasis {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) :
    Module.Basis (Fin (n + 1)) K L :=
  let u := centralCoord z₀ hne s hs
  let q := Submodule.mkQ (Submodule.span K {z₀})
  Module.Basis.ofEquivFun
    { toFun := fun x => Fin.cons (u x) (bQ.repr (q x))
      map_add' := fun x y => by
        funext k; refine Fin.cases ?_ ?_ k
        · simp [map_add]
        · intro i; simp [map_add]
      map_smul' := fun c x => by
        funext k; refine Fin.cases ?_ ?_ k
        · simp [map_smul]
        · intro i; simp [map_smul]
      invFun := fun f => f 0 • z₀ + s (bQ.repr.symm (Finsupp.equivFunOnFinite.symm (fun i => f i.succ)))
      left_inv := fun x => by
        have hrepr : Finsupp.equivFunOnFinite.symm (fun i : Fin n => bQ.repr (q x) i) = bQ.repr (q x) := by
          ext i; rfl
        simp only [Fin.cons_zero, Fin.cons_succ, hrepr, LinearEquiv.symm_apply_apply]
        rw [add_comm]
        exact (centralCoord_decomp z₀ hne s hs x).symm
      right_inv := fun f => by
        funext k
        have hq0 : q z₀ = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span rfl
        refine Fin.cases ?_ ?_ k
        · simp only [Fin.cons_zero, map_add, map_smul, smul_eq_mul, u, centralCoord_z0,
            centralCoord_sec, mul_one, add_zero]
        · intro i
          simp only [Fin.cons_succ, map_add, map_smul, hq0, smul_zero, zero_add, q, hs,
            LinearEquiv.apply_symm_apply]
          rfl }

theorem centralSplitBasis_zero {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) :
    centralSplitBasis z₀ hne s hs bQ 0 = z₀ := by
  apply (centralSplitBasis z₀ hne s hs bQ).repr.injective
  ext k
  rw [Module.Basis.repr_self]
  refine Fin.cases ?_ ?_ k
  · simp only [Finsupp.single_eq_same]
    change (1 : K) = centralCoord z₀ hne s hs z₀
    exact (centralCoord_z0 z₀ hne s hs).symm
  · intro i
    rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)]
    have hq0 : Submodule.mkQ (Submodule.span K {z₀}) z₀ = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span rfl
    change (0 : K) = bQ.repr (Submodule.mkQ (Submodule.span K {z₀}) z₀) i
    rw [hq0, map_zero, Finsupp.zero_apply]

theorem centralSplitBasis_succ {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) (i : Fin n) :
    centralSplitBasis z₀ hne s hs bQ i.succ = s (bQ i) := by
  apply (centralSplitBasis z₀ hne s hs bQ).repr.injective
  ext k
  rw [Module.Basis.repr_self]
  refine Fin.cases ?_ ?_ k
  · rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm]
    change (0 : K) = centralCoord z₀ hne s hs (s (bQ i))
    exact (centralCoord_sec z₀ hne s hs (bQ i)).symm
  · intro j
    change Finsupp.single i.succ (1 : K) j.succ =
      bQ.repr (Submodule.mkQ (Submodule.span K {z₀}) (s (bQ i))) j
    rw [hs, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
      simp [hij, hij']

theorem centralSplitBasis_coord_zero {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) :
    (centralSplitBasis z₀ hne s hs bQ).coord 0 = centralCoord z₀ hne s hs := by
  ext x; rfl

theorem centralSplitBasis_coord_succ {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) (i : Fin n) :
    (centralSplitBasis z₀ hne s hs bQ).coord i.succ =
      (bQ.coord i).comp (Submodule.mkQ (Submodule.span K {z₀})) := by
  ext x; rfl

end CentralSplit

section CentralToral
variable {K L : Type} [Field K] [CharP K 2] [AddCommGroup L] [Module K L]
  (RL : RestrictedLie K L) (z₀ : L)
  (hbr : ∀ y, RL.bracket z₀ y = 0) (hsq : RL.rsq z₀ = z₀) (hne : z₀ ≠ 0)

/-- The quadratic polynomial `c(z) = u(s(z)^{[2]}) ∈ MvPolynomial (Fin n) K` attached to a
linear section `s` of `L → L ⧸ K · z₀`. -/
def centralSectionQuad {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) :
    MvPolynomial (Fin n) K :=
  let u := centralCoord z₀ hne s hs
  (∑ i : Fin n, X i ^ 2 * C (u (RL.rsq (s (bQ i))))) +
    ∑ i : Fin n, ∑ j : Fin n,
      if i < j then X i * X j * C (u (RL.bracket (s (bQ i)) (s (bQ j)))) else 0

theorem centralSplitBasis_pullQ_X {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) (i : Fin n) :
    RestrictedLie.pullQ (RL.quotientCentralToralHom z₀ hbr hsq)
      (centralSplitBasis z₀ hne s hs bQ) bQ (X i) = X i.succ := by
  rw [RestrictedLie.pullQ_X]
  change RestrictedLie.polyLinear (centralSplitBasis z₀ hne s hs bQ)
    ((bQ.coord i).comp (Submodule.mkQ (Submodule.span K {z₀}))) = X i.succ
  rw [← centralSplitBasis_coord_succ z₀ hne s hs bQ i]
  exact RestrictedLie.polyLinear_coord _ _

theorem centralSplitBasis_pullQ_finSucc {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀}))
    (p : MvPolynomial (Fin n) K) :
    MvPolynomial.finSuccEquiv K n
      (RestrictedLie.pullQ (RL.quotientCentralToralHom z₀ hbr hsq)
        (centralSplitBasis z₀ hne s hs bQ) bQ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [C_eq_algebraMap, AlgHom.commutes, AlgEquiv.commutes]
    rfl
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, centralSplitBasis_pullQ_X, map_mul, hp, MvPolynomial.finSuccEquiv_X_succ,
      ← map_mul]

theorem centralSplitBasis_d_zero {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) :
    (RL.polyD (centralSplitBasis z₀ hne s hs bQ)).d (X 0) =
      X 0 ^ 2 + RestrictedLie.pullQ (RL.quotientCentralToralHom z₀ hbr hsq)
        (centralSplitBasis z₀ hne s hs bQ) bQ (centralSectionQuad RL z₀ hne s hs bQ) := by
  let b := centralSplitBasis z₀ hne s hs bQ
  let q := RL.quotientCentralToralHom z₀ hbr hsq
  let u := centralCoord z₀ hne s hs
  change RL.polyDer b (X 0) = _
  rw [RL.polyDer_X, RestrictedLie.polyQuad, centralSplitBasis_coord_zero]
  rw [Fin.sum_univ_succ, centralSplitBasis_zero, hsq, centralCoord_z0, map_one, mul_one]
  rw [Fin.sum_univ_succ]
  have hbr0 : ∑ j : Fin (n + 1), (if (0 : Fin (n + 1)) < j then
      X 0 * X j * C (u (RL.bracket (b 0) (b j))) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      by_cases hj : (0 : Fin (n + 1)) < j
      · rw [ite_eq_left hj, show b 0 = z₀ from centralSplitBasis_zero z₀ hne s hs bQ,
          hbr, map_zero, map_zero, mul_zero]
      · rw [ite_eq_right hj]
  rw [hbr0, zero_add]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin (n + 1), if i.succ < j then X i.succ * X j * C (u (RL.bracket (b i.succ) (b j))) else 0) =
      ∑ j : Fin n, if i < j then X i.succ * X j.succ * C (u (RL.bracket (s (bQ i)) (s (bQ j)))) else 0 := by
    intro i
    rw [Fin.sum_univ_succ, ite_eq_right (not_lt.mpr (Fin.zero_le _)), zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.succ_lt_succ_iff, b, centralSplitBasis_succ]
  rw [centralSectionQuad, map_add, map_sum, map_sum, add_assoc]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, centralSplitBasis_pullQ_X, RestrictedLie.pullQ, aeval_C, C_eq_algebraMap,
      show b i.succ = s (bQ i) from centralSplitBasis_succ z₀ hne s hs bQ i]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left hij, map_mul, map_mul, centralSplitBasis_pullQ_X,
        centralSplitBasis_pullQ_X, RestrictedLie.pullQ, aeval_C, C_eq_algebraMap]
    · rw [ite_eq_right hij, ite_eq_right hij, map_zero]

theorem centralSectionQuad_cycle {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) :
    ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).d (centralSectionQuad RL z₀ hne s hs bQ) = 0 := by
  let b := centralSplitBasis z₀ hne s hs bQ
  have h0 : (RL.polyD b).d ((RL.polyD b).d (X 0)) = 0 := (RL.polyD b).sq (X 0)
  rw [centralSplitBasis_d_zero RL z₀ hbr hsq hne s hs bQ, map_add,
    (RL.polyD b).sq_cycle, zero_add, RestrictedLie.pullQ_d] at h0
  have hC := congrArg (MvPolynomial.finSuccEquiv K n) h0
  rw [centralSplitBasis_pullQ_finSucc, map_zero] at hC
  exact Polynomial.C_injective (hC.trans (map_zero Polynomial.C).symm)

include hne in
/-- General central toral line cohomology invariance for ANY finite-dimensional restricted Lie
algebra `L` and central toral element `z₀ ≠ 0`: pullback along `L → L ⧸ K · z₀` induces a
**graded `K`-algebra isomorphism** on polynomial cohomology in ANY finite bases `bL, bQ`. -/
theorem centralToral_pullH_bijective {n m : ℕ}
    (bL : Module.Basis (Fin m) K L)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) :
    Function.Bijective
      (RestrictedLie.pullH (RL.quotientCentralToralHom z₀ hbr hsq) bL bQ) := by
  let q := RL.quotientCentralToralHom z₀ hbr hsq
  let qMap := Submodule.mkQ (Submodule.span K {z₀})
  obtain ⟨s, hsLin⟩ := LinearMap.exists_rightInverse_of_surjective qMap
    (LinearMap.range_eq_top.mpr (Submodule.Quotient.mk_surjective _))
  have hs : ∀ z, qMap (s z) = z := fun z => LinearMap.congr_fun hsLin z
  let bS := centralSplitBasis z₀ hne s hs bQ
  let c := centralSectionQuad RL z₀ hne s hs bQ
  have hc : ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).d c = 0 :=
    centralSectionQuad_cycle RL z₀ hbr hsq hne s hs bQ
  let DQ := (RL.quotientCentralToral z₀ hbr hsq).polyD bQ
  let DS := RL.polyD bS
  let DExt := polyExtD DQ c hc
  let e : MvPolynomial (Fin (n + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
    MvPolynomial.finSuccEquiv K n
  have hed : ∀ p : MvPolynomial (Fin (n + 1)) K, DExt.d (e p) = e (DS.d p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [C_eq_algebraMap, AlgEquiv.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap,
        map_zero]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p₁ k hp₁ =>
      have hk : DExt.d (e (X k)) = e (DS.d (X k)) := by
        refine Fin.cases ?_ ?_ k
        · rw [MvPolynomial.finSuccEquiv_X_zero, polyExtD_X,
            centralSplitBasis_d_zero RL z₀ hbr hsq hne s hs bQ, map_add, map_pow,
            MvPolynomial.finSuccEquiv_X_zero, centralSplitBasis_pullQ_finSucc]
        · intro i
          rw [MvPolynomial.finSuccEquiv_X_succ, ← centralSplitBasis_pullQ_X RL z₀ hbr hsq hne s hs bQ i,
            RestrictedLie.pullQ_d, centralSplitBasis_pullQ_finSucc, polyExtD_C]
      rw [map_mul, DExt.product, DS.product, map_add, map_mul, map_mul, hp₁, hk]
  have heBij : Function.Bijective (DS.map DExt e.toAlgHom hed) := by
    have heSymm : ∀ p, DS.d (e.symm p) = e.symm (DExt.d p) := fun p => by
      apply e.injective; rw [e.apply_symm_apply, ← hed, e.apply_symm_apply]
    refine Function.bijective_iff_has_inverse.mpr ⟨DExt.map DS e.symm.toAlgHom heSymm, ?_, ?_⟩
    · intro x; obtain ⟨z, rfl⟩ := DS.cls_surjective x
      apply congrArg DS.cls; apply Subtype.ext; exact e.symm_apply_apply z.val
    · intro x; obtain ⟨z, rfl⟩ := DExt.cls_surjective x
      apply congrArg DExt.cls; apply Subtype.ext; exact e.apply_symm_apply z.val
  have hcompExt : (DS.map DExt e.toAlgHom hed).comp (RestrictedLie.pullH q bS bQ) =
      DQ.map DExt (polyCAlgHom K (MvPolynomial (Fin n) K)) (polyExtD_C_comm DQ c hc) := by
    apply AlgHom.ext; intro x
    obtain ⟨z, rfl⟩ := DQ.cls_surjective x
    apply congrArg DExt.cls
    apply Subtype.ext
    exact centralSplitBasis_pullQ_finSucc RL z₀ hbr hsq hne s hs bQ z.val
  have hSplitBij : Function.Bijective (RestrictedLie.pullH q bS bQ) := by
    have hcompBij : Function.Bijective
        ((DS.map DExt e.toAlgHom hed).comp (RestrictedLie.pullH q bS bQ)) := by
      rw [hcompExt]
      exact polyExt_cohom_bijective DQ c hc
    refine ⟨fun x y h => hcompBij.1 (by simp [h]), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hcompBij.2 (DS.map DExt e.toAlgHom hed y)
    exact ⟨x, heBij.1 hx⟩
  let idE : RestrictedLie.Equiv RL RL := ⟨LinearEquiv.refl K L, fun _ _ => rfl, fun _ => rfl⟩
  have hchange : RestrictedLie.pullH q bL bQ =
      (RestrictedLie.equivPullH idE bL bS).toAlgHom.comp (RestrictedLie.pullH q bS bQ) := by
    apply AlgHom.ext; intro x
    exact (RestrictedLie.pullH_comp q idE.toHom bL bS bQ x).symm
  rw [hchange]
  exact (RestrictedLie.equivPullH idE bL bS).bijective.comp hSplitBij

include hne in
/-- The graded `K`-algebra isomorphism on cohomology induced by quotienting out a central toral
line `K · z₀ ⊂ L`. -/
def centralToralCohomEquiv {n m : ℕ}
    (bL : Module.Basis (Fin m) K L)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀})) :
    ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).H ≃ₐ[K] (RL.polyD bL).H :=
  AlgEquiv.ofBijective (RestrictedLie.pullH (RL.quotientCentralToralHom z₀ hbr hsq) bL bQ)
    (centralToral_pullH_bijective RL z₀ hbr hsq hne bL bQ)

include hne in
theorem centralToralCohomEquiv_mem_iff {n m : ℕ}
    (bL : Module.Basis (Fin m) K L)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀}))
    (q : ℕ) (x : ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).H) :
    centralToralCohomEquiv RL z₀ hbr hsq hne bL bQ x ∈
        (RL.polyD bL).piece (homogeneousSubmodule (Fin m) K q) ↔
      x ∈ ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).piece (homogeneousSubmodule (Fin n) K q) :=
  RestrictedLie.graded_iff_of_injective
    ((RL.quotientCentralToral z₀ hbr hsq).polyD_quadratic bQ)
    (RL.polyD_quadratic bL)
    (RestrictedLie.pullQ (RL.quotientCentralToralHom z₀ hbr hsq) bL bQ)
    (RestrictedLie.pullQ_d _ _ _)
    (fun _ _ hp => RestrictedLie.pullQ_homogeneous _ _ _ hp)
    (centralToral_pullH_bijective RL z₀ hbr hsq hne bL bQ).1
    q x

/-- On the reduced nullcone of `L`, for ANY linear section `s` of `L → L ⧸ K · z₀`, the
`z₀`-coordinate `u` satisfies `u² = pullCone c` and `{1, u}` spans `Cone(L)` over `Cone(L̄)`. -/
theorem centralToral_cone_span {n m : ℕ}
    (bL : Module.Basis (Fin m) K L)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀}))
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z) :
    let q := RL.quotientCentralToralHom z₀ hbr hsq
    let uCone : (RL.polyD bL).Cone :=
      (RL.polyD bL).restrict (RestrictedLie.polyLinear bL (centralCoord z₀ hne s hs))
    let cCone : ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).Cone :=
      ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).restrict
        (centralSectionQuad RL z₀ hne s hs bQ)
    uCone ^ 2 = RestrictedLie.pullCone q bL bQ cCone ∧
    ∀ y : (RL.polyD bL).Cone,
      ∃ a b : ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).Cone,
        y = RestrictedLie.pullCone q bL bQ a + RestrictedLie.pullCone q bL bQ b * uCone := by
  intro q uCone cCone
  let bS := centralSplitBasis z₀ hne s hs bQ
  let idE : RestrictedLie.Equiv RL RL := ⟨LinearEquiv.refl K L, fun _ _ => rfl, fun _ => rfl⟩
  let iso : (RL.polyD bS).Cone ≃ₐ[K] (RL.polyD bL).Cone := RestrictedLie.equivPullCone idE bL bS
  have hiso_pull (x : ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).Cone) :
      iso (RestrictedLie.pullCone q bS bQ x) = RestrictedLie.pullCone q bL bQ x :=
    RestrictedLie.pullCone_comp q idE.toHom bL bS bQ x
  have hiso_u : iso ((RL.polyD bS).restrict (X 0)) = uCone := by
    change (RL.polyD bL).restrict (RestrictedLie.pullQ idE.toHom bL bS (X 0)) = uCone
    rw [RestrictedLie.pullQ_X, centralSplitBasis_coord_zero]
    rfl
  have hsqS : ((RL.polyD bS).restrict (X 0)) ^ 2 = RestrictedLie.pullCone q bS bQ cCone := by
    have h0 : (RL.polyD bS).restrict ((RL.polyD bS).d (X 0)) = 0 :=
      (RL.polyD bS).restrict_boundary (X 0)
    rw [centralSplitBasis_d_zero RL z₀ hbr hsq hne s hs bQ, map_add, map_pow] at h0
    exact (module_add_eq_zero (K := K)).mp h0
  constructor
  · rw [← hiso_u, ← map_pow, hsqS, hiso_pull]
  · intro y
    obtain ⟨yS, rfl⟩ := iso.surjective y
    obtain ⟨p, rfl⟩ := (RL.polyD bS).restrict_surjective yS
    suffices hspanS : ∃ a b : ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).Cone,
        (RL.polyD bS).restrict p =
          RestrictedLie.pullCone q bS bQ a +
            RestrictedLie.pullCone q bS bQ b * (RL.polyD bS).restrict (X 0) by
      obtain ⟨a, b, hab⟩ := hspanS
      refine ⟨a, b, ?_⟩
      rw [hab, map_add, map_mul, hiso_pull, hiso_pull, hiso_u]
    induction p using MvPolynomial.induction_on with
    | C r =>
      refine ⟨algebraMap K _ r, 0, ?_⟩
      rw [C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, map_zero, zero_mul, add_zero]
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨a₁, b₁, e₁⟩ := h₁
      obtain ⟨a₂, b₂, e₂⟩ := h₂
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [map_add, map_add, map_add, e₁, e₂]; ring
    | mul_X p₁ k h₁ =>
      obtain ⟨a, b, e₁⟩ := h₁
      rw [map_mul, e₁]
      refine Fin.cases ?_ ?_ k
      · refine ⟨b * cCone, a, ?_⟩
        rw [add_mul, mul_assoc, ← pow_two, hsqS, map_mul]; ring
      · intro i
        have hXi : (RL.polyD bS).restrict (X i.succ) =
            RestrictedLie.pullCone q bS bQ (((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).restrict (X i)) := by
          rw [RestrictedLie.pullCone_restrict, centralSplitBasis_pullQ_X]
        refine ⟨a * ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).restrict (X i),
          b * ((RL.quotientCentralToral z₀ hbr hsq).polyD bQ).restrict (X i), ?_⟩
        rw [hXi, map_mul, map_mul]; ring

end CentralToral

/-! ### Non-dependent transport between equal differentials on `G.Q` -/

section GroupPolyTransport
variable {K Q : Type} [Field K] [CommRing Q] [Algebra K Q]

/-- General non-dependent `AlgEquiv` on cohomology for two equal derivations on the same ring `Q`. -/
def diffEquivH {D₁ D₂ : Differential K Q} (h : ∀ p, D₁.d p = D₂.d p) : D₁.H ≃ₐ[K] D₂.H :=
  AlgEquiv.ofAlgHom
    (D₁.map D₂ (AlgHom.id K Q) (fun p => (h p).symm))
    (D₂.map D₁ (AlgHom.id K Q) h)
    (by
      apply AlgHom.ext; intro x
      obtain ⟨z, rfl⟩ := D₂.cls_surjective x
      apply congrArg D₂.cls; exact Subtype.ext rfl)
    (by
      apply AlgHom.ext; intro x
      obtain ⟨z, rfl⟩ := D₁.cls_surjective x
      apply congrArg D₁.cls; exact Subtype.ext rfl)

theorem diffEquiv_equations {D₁ D₂ : Differential K Q} (h : ∀ p, D₁.d p = D₂.d p) :
    D₁.equations = D₂.equations := by
  have hr : Set.range D₁.d = Set.range D₂.d := by
    ext y; exact exists_congr fun p => by rw [h p]
  change Ideal.span (Set.range _) = Ideal.span (Set.range _)
  rw [hr]

/-- General non-dependent `AlgEquiv` on cones for two equal derivations on the same ring `Q`. -/
def diffEquivCone {D₁ D₂ : Differential K Q} (h : ∀ p, D₁.d p = D₂.d p) : D₁.Cone ≃ₐ[K] D₂.Cone :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ _ D₂.restrict (fun p hp => by
      rw [diffEquiv_equations h] at hp
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp))
    (Ideal.Quotient.liftₐ _ D₁.restrict (fun p hp => by
      rw [← diffEquiv_equations h] at hp
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp))
    (by
      apply AlgHom.ext; intro x
      obtain ⟨p, rfl⟩ := D₂.restrict_surjective x
      rfl)
    (by
      apply AlgHom.ext; intro x
      obtain ⟨p, rfl⟩ := D₁.restrict_surjective x
      rfl)

theorem diffEquivCone_eval {D₁ D₂ : Differential K Q} (h : ∀ p, D₁.d p = D₂.d p) (x : D₁.H) :
    D₂.eval (diffEquivH h x) = diffEquivCone h (D₁.eval x) := by
  obtain ⟨z, rfl⟩ := D₁.cls_surjective x
  rfl

theorem diffEquivH_piece_iff {D₁ D₂ : Differential K Q} (h : ∀ p, D₁.d p = D₂.d p)
    (P : Submodule K Q) (x : D₁.H) :
    diffEquivH h x ∈ D₂.piece P ↔ x ∈ D₁.piece P := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    refine ⟨⟨z.val, (h z.val).trans z.prop⟩, hz, ?_⟩
    apply (diffEquivH h).injective
    exact hzx
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z.val, (h z.val).symm.trans z.prop⟩, hz, rfl⟩

variable {A : Type} [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

/-- Non-dependent `AlgEquiv` between `((restrictedLieOfGroup G).polyD G.lieBasis).H` and
`G.polyD.H`, induced by `AlgHom.id K G.Q`. -/
def groupPolyHEquiv (G : AffineGroup K A) :
    ((restrictedLieOfGroup G).polyD G.lieBasis).H ≃ₐ[K] G.polyD.H :=
  diffEquivH (RestrictedLie.polyD_of_group_d G)

/-- Non-dependent `AlgEquiv` between `((restrictedLieOfGroup G).polyD G.lieBasis).Cone` and
`G.Cone`, induced by `AlgHom.id K G.Q`. -/
def groupPolyConeEquiv (G : AffineGroup K A) :
    ((restrictedLieOfGroup G).polyD G.lieBasis).Cone ≃ₐ[K] G.Cone :=
  diffEquivCone (RestrictedLie.polyD_of_group_d G)

theorem groupPolyConeEquiv_restrict (G : AffineGroup K A) (p : G.Q) :
    groupPolyConeEquiv G (((restrictedLieOfGroup G).polyD G.lieBasis).restrict p) =
      G.polyD.restrict p := rfl

theorem groupPolyConeEquiv_eval (G : AffineGroup K A)
    (x : ((restrictedLieOfGroup G).polyD G.lieBasis).H) :
    G.polyD.eval (groupPolyHEquiv G x) =
      groupPolyConeEquiv G (((restrictedLieOfGroup G).polyD G.lieBasis).eval x) :=
  diffEquivCone_eval (RestrictedLie.polyD_of_group_d G) x

theorem groupPolyHEquiv_mem_iff (G : AffineGroup K A) (q : ℕ)
    (x : ((restrictedLieOfGroup G).polyD G.lieBasis).H) :
    groupPolyHEquiv G x ∈ G.polyD.piece (homogeneousSubmodule G.Index K q) ↔
      x ∈ ((restrictedLieOfGroup G).polyD G.lieBasis).piece (homogeneousSubmodule G.Index K q) :=
  diffEquivH_piece_iff (RestrictedLie.polyD_of_group_d G) (homogeneousSubmodule G.Index K q) x

end GroupPolyTransport

/-! ### Concrete bases and graded cohomology isomorphisms `H(g₂) ≃ H(psl₄) ≃ H_{SL₄} ≃ FirstExt_{SL₄}` -/

section ConcreteSL4G2
variable (K : Type) [Field K] [CharP K 2]

/-- Standard Chevalley basis of `g₂(K) = Fin 14 → K`. -/
def g2Basis : Module.Basis (Fin 14) K (g2Lie K) := Pi.basisFun K (Fin 14)

/-- Basis of `psl₄(K)` transported from `g₂(K)` via `g2ToPsl4Equiv`. -/
def psl4Basis : Module.Basis (Fin 14) K (psl4 K) :=
  (g2Basis K).map (g2ToPsl4Equiv K)

/-- Polynomial differential of `g₂(K)`. -/
abbrev g2D : Differential K (MvPolynomial (Fin 14) K) := (g2RLie K).polyD (g2Basis K)

/-- Polynomial differential of `psl₄(K)`. -/
abbrev psl4D : Differential K (MvPolynomial (Fin 14) K) := (psl4RLie K).polyD (psl4Basis K)

/-- Reduced nullcone coordinate ring of `g₂(K)`. -/
abbrev g2Cone : Type := (g2D K).Cone

/-- Reduced nullcone coordinate ring of `psl₄(K)`. -/
abbrev psl4Cone : Type := (psl4D K).Cone

/-- Graded `K`-algebra isomorphism `H(psl₄) ≃ₐ[K] H(g₂)`. -/
def cohomPsl4ToG2 : (psl4D K).H ≃ₐ[K] (g2D K).H :=
  RestrictedLie.equivPullH (g2LieIso K) (g2Basis K) (psl4Basis K)

/-- `K`-algebra isomorphism `k[N_{psl₄}] ≃ₐ[K] k[N_{g₂}]`. -/
def conePsl4ToG2 : psl4Cone K ≃ₐ[K] g2Cone K :=
  RestrictedLie.equivPullCone (g2LieIso K) (g2Basis K) (psl4Basis K)

/-- Quotient restricted Lie homomorphism `(SL4.group K).lie → psl₄(K)`. -/
def sl4GroupToPsl4 :
    RestrictedLie.Hom (restrictedLieOfGroup (SL4.group K)) (psl4RLie K) :=
  (projPsl4 K).comp (SL4.lieRestrictedEquiv K).toHom

/-- Quotient restricted Lie homomorphism `(SL4.group K).lie → g₂(K)`. -/
def sl4GroupToG2 :
    RestrictedLie.Hom (restrictedLieOfGroup (SL4.group K)) (g2RLie K) :=
  (g2LieIso K).symm.toHom.comp (sl4GroupToPsl4 K)

attribute [local instance] SL4.finite_type

/-- Basis of `SL4.sl4 K` transported from `(SL4.group K).lieBasis`. -/
def sl4LieBasis : Module.Basis (SL4.group K).Index K (SL4.sl4 K) :=
  (SL4.group K).lieBasis.map (SL4.lieEquiv K)

private def cohomPsl4Step : (psl4D K).H ≃ₐ[K] ((sl4RLie K).polyD (sl4LieBasis K)).H :=
  centralToralCohomEquiv (sl4RLie K) (I4 K) (I4_central K) (I4_toral K) (I4_ne_zero K)
    (sl4LieBasis K) (psl4Basis K)

/-- Graded `K`-algebra isomorphism `H(psl₄) ≃ₐ[K] H_{SL₄}` over ANY char-2 field `K`. -/
def cohomPsl4ToSl4 : (psl4D K).H ≃ₐ[K] (SL4.group K).H :=
  (cohomPsl4Step K).trans
    ((RestrictedLie.equivPullH (SL4.lieRestrictedEquiv K) (SL4.group K).lieBasis (sl4LieBasis K)).trans
      ((groupPolyHEquiv (SL4.group K)).trans (SL4.group K).comparison.symm))

/-- Graded `K`-algebra isomorphism `H(g₂) ≃ₐ[K] H_{SL₄}` over ANY char-2 field `K`. -/
def cohomG2ToSl4 : (g2D K).H ≃ₐ[K] (SL4.group K).H :=
  (cohomPsl4ToG2 K).symm.trans (cohomPsl4ToSl4 K)

/-- Graded `K`-algebra isomorphism `H(psl₄) ≃ₐ[K] FirstExt_{SL₄}` over ANY char-2 field `K`. -/
def cohomPsl4ToSl4Ext : (psl4D K).H ≃ₐ[K] (SL4.group K).FirstExt :=
  (cohomPsl4ToSl4 K).trans (SL4.group K).barExt

/-- Graded `K`-algebra isomorphism `H(g₂) ≃ₐ[K] FirstExt_{SL₄}` over ANY char-2 field `K`. -/
def cohomG2ToSl4Ext : (g2D K).H ≃ₐ[K] (SL4.group K).FirstExt :=
  (cohomG2ToSl4 K).trans (SL4.group K).barExt

/-- Pullback of reduced nullcones `k[N_{psl₄}] →ₐ[K] k[N_{SL₄}]`. -/
def pullConePsl4ToSl4 : psl4Cone K →ₐ[K] (SL4.group K).Cone :=
  (groupPolyConeEquiv (SL4.group K)).toAlgHom.comp
    (RestrictedLie.pullCone (sl4GroupToPsl4 K) (SL4.group K).lieBasis (psl4Basis K))

/-- Pullback of reduced nullcones `k[N_{g₂}] →ₐ[K] k[N_{SL₄}]`. -/
def pullConeG2ToSl4 : g2Cone K →ₐ[K] (SL4.group K).Cone :=
  (pullConePsl4ToSl4 K).comp (conePsl4ToG2 K).symm.toAlgHom

theorem cohomPsl4ToSl4_degree (q : ℕ) (x : (psl4D K).H) :
    cohomPsl4ToSl4 K x ∈ (SL4.group K).Hq q ↔
      x ∈ (psl4D K).piece (homogeneousSubmodule (Fin 14) K q) := by
  rw [← (SL4.group K).comparison_mem_iff, cohomPsl4ToSl4, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    groupPolyHEquiv_mem_iff, RestrictedLie.equivPullH_mem_iff]
  exact centralToralCohomEquiv_mem_iff (sl4RLie K) (I4 K) (I4_central K) (I4_toral K)
    (I4_ne_zero K) (sl4LieBasis K) (psl4Basis K) q x

theorem cohomG2ToSl4_degree (q : ℕ) (x : (g2D K).H) :
    cohomG2ToSl4 K x ∈ (SL4.group K).Hq q ↔
      x ∈ (g2D K).piece (homogeneousSubmodule (Fin 14) K q) := by
  rw [cohomG2ToSl4, AlgEquiv.trans_apply, cohomPsl4ToSl4_degree,
    ← RestrictedLie.equivPullH_mem_iff (g2LieIso K) (g2Basis K) (psl4Basis K)]
  have hcancel : RestrictedLie.equivPullH (g2LieIso K) (g2Basis K) (psl4Basis K)
      ((cohomPsl4ToG2 K).symm x) = x :=
    (cohomPsl4ToG2 K).apply_symm_apply x
  rw [hcancel]

theorem cohomPsl4ToSl4Ext_degree (q : ℕ) (x : (psl4D K).H) :
    cohomPsl4ToSl4Ext K x ∈ (SL4.group K).FirstExtq q ↔
      x ∈ (psl4D K).piece (homogeneousSubmodule (Fin 14) K q) :=
  ((SL4.group K).barExt_mem_iff q _).trans (cohomPsl4ToSl4_degree K q x)

theorem cohomG2ToSl4Ext_degree (q : ℕ) (x : (g2D K).H) :
    cohomG2ToSl4Ext K x ∈ (SL4.group K).FirstExtq q ↔
      x ∈ (g2D K).piece (homogeneousSubmodule (Fin 14) K q) :=
  ((SL4.group K).barExt_mem_iff q _).trans (cohomG2ToSl4_degree K q x)

theorem evalH_cohomPsl4ToSl4 (x : (psl4D K).H) :
    (SL4.group K).evalH (cohomPsl4ToSl4 K x) = pullConePsl4ToSl4 K ((psl4D K).eval x) := by
  rw [(SL4.group K).evalH_compare, cohomPsl4ToSl4, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, groupPolyConeEquiv_eval]
  change groupPolyConeEquiv (SL4.group K)
      (((restrictedLieOfGroup (SL4.group K)).polyD (SL4.group K).lieBasis).eval
        (RestrictedLie.pullH (SL4.lieRestrictedEquiv K).toHom (SL4.group K).lieBasis (sl4LieBasis K)
          (RestrictedLie.pullH (projPsl4 K) (sl4LieBasis K) (psl4Basis K) x))) = _
  rw [RestrictedLie.pullH_comp, RestrictedLie.eval_pullH]
  rfl

theorem evalH_cohomG2ToSl4 (x : (g2D K).H) :
    (SL4.group K).evalH (cohomG2ToSl4 K x) = pullConeG2ToSl4 K ((g2D K).eval x) := by
  rw [cohomG2ToSl4, AlgEquiv.trans_apply, evalH_cohomPsl4ToSl4, pullConeG2ToSl4,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  exact congrArg (pullConePsl4ToSl4 K)
    (RestrictedLie.eval_equivPullH_symm (g2LieIso K) (g2Basis K) (psl4Basis K) x)

end ConcreteSL4G2

end
end CharTwo.G2SL4
