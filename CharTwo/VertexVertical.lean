import CharTwo.VertexGrading

/-!
# The differential on Laurent cochains

In characteristic two, all monomial square denominators are cycles. Thus
`d(p / t²) = d(p) / t²` defines a square-zero additive endomorphism of the
Laurent polynomials. No action on a formal infinite Laurent series is used.
-/

noncomputable section

namespace CharTwo.Vertex

open MvPolynomial

set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] (D : Differential K (Poly ι K))

theorem d_square (x : Poly ι K) : D.d (x * x) = 0 := by
  let : CharP (MvPolynomial ι K) 2 := charP_of_injective_ringHom (C_injective ι K) 2
  rw [D.product, CharTwo.add_self_eq_zero]

@[simp] theorem d_den (d : ι →₀ ℕ) : D.d (den K d) = 0 := by
  rw [den_square, d_square]

@[simp] theorem d_mul_den (x : Poly ι K) (d : ι →₀ ℕ) :
    D.d (x * den K d) = D.d x * den K d := by
  rw [D.product, d_den, mul_zero, zero_add, mul_comm]

theorem frac_d_congr {d u : ι →₀ ℕ} {x y : Poly ι K} (h : frac d x = frac u y) :
    frac d (D.d x) = frac u (D.d y) := by
  rw [frac_eq, ← d_mul_den, ← d_mul_den, frac_eq.mp h]

variable [Fintype ι]

theorem differential_exists (x : Laurent ι K) :
    ∃ y, ∀ d p, x = frac d p → y = frac d (D.d p) := by
  obtain ⟨d,p,rfl⟩ := presentation x
  exact ⟨_, fun _ _ h => frac_d_congr D h⟩

/-- The localized differential on Laurent polynomials. -/
def delta : Laurent ι K →+ Laurent ι K :=
  AddMonoidHom.mk' (fun x => (differential_exists D x).choose) (by
    intro x y
    obtain ⟨d,p,rfl⟩ := presentation x
    obtain ⟨u,r,rfl⟩ := presentation y
    rw [(differential_exists D (frac d p)).choose_spec d p rfl,
        (differential_exists D (frac u r)).choose_spec u r rfl]
    have h : frac d p + frac u r = frac (d+u) (p * den K u + r * den K d) := by
      rw [map_add, frac_raise, add_comm d u, frac_raise]
    rw [(differential_exists D _).choose_spec _ _ h, map_add, map_add,
        d_mul_den, d_mul_den, frac_raise, add_comm d u, frac_raise])

@[simp] theorem delta_frac (d : ι →₀ ℕ) (p : Poly ι K) :
    delta D (frac d p) = frac d (D.d p) :=
  (differential_exists D _).choose_spec _ _ rfl

@[simp] theorem delta_sq (x : Laurent ι K) : delta D (delta D x) = 0 := by
  obtain ⟨d,p,rfl⟩ := presentation x
  rw [delta_frac, delta_frac, D.sq, map_zero]

theorem delta_frac_zero {d : ι →₀ ℕ} {p : Poly ι K} :
    delta D (frac d p) = 0 ↔ D.d p = 0 := by
  rw [delta_frac, map_eq_zero_iff _ (frac_injective d)]

theorem On.delta_mem {s : Finset ι} {x : Laurent ι K} (hx : On s x) :
    On s (delta D x) := by
  obtain ⟨m,p,rfl⟩ := hx.presentation
  rw [delta_frac]
  exact on_frac _ _ _

variable {D}

theorem Pure.delta_pure (h : Quadratic D) {q : ℤ} {x : Laurent ι K} (hx : Pure q x) :
    Pure (q+1) (delta D x) := by
  obtain ⟨d,p,rfl⟩ := presentation x
  rw [delta_frac, pure_frac, add_right_comm]
  exact h.hom (pure_frac.mp hx)

/-- Project Laurent polynomials to their homogeneous component of degree `q`. -/
def part (q : ℤ) : Laurent ι K →+ Laurent ι K :=
  AddMonoidHom.mk' (fun x => x.filter (fun e => ∑ i, e i = q))
    (by intro x y; exact Finsupp.filter_add)

omit [CharP K 2] in
theorem part_apply (q : ℤ) (x : Laurent ι K) (e : ι → ℤ) :
    part q x e = if ∑ i, e i = q then x e else 0 := Finsupp.filter_apply _ _ _

omit [CharP K 2] in
theorem pure_part (q : ℤ) (x : Laurent ι K) : Pure q (part q x) := by
  intro e he
  by_contra hn
  exact he (by rw [part_apply, ite_eq_right hn])

omit [CharP K 2] in
theorem On.part_mem {s : Finset ι} {x : Laurent ι K} (hx : On s x) (q : ℤ) :
    On s (part q x) := by
  intro e he
  apply hx
  intro h
  exact he (by simp [part_apply, h])

omit [CharP K 2] in
theorem Pure.part_eq {q : ℤ} {x : Laurent ι K} (hx : Pure q x) (p : ℤ) :
    part p x = if p = q then x else 0 := by
  refine Finsupp.ext fun e => ?_
  by_cases he : x e = 0
  · split <;> simp [part_apply, he]
  rw [part_apply, hx he]
  by_cases h : q = p
  · simp [h]
  rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rfl

omit [CharP K 2] in
theorem Pure.part_self {q : ℤ} {x : Laurent ι K} (hx : Pure q x) : part q x = x := by
  rw [hx.part_eq, ite_eq_left rfl]

omit [CharP K 2] in
theorem part_frac (q : ℤ) (d : ι →₀ ℕ) (x : Poly ι K) :
    part q (frac d x) = frac d (component (q+((Finsupp.degree (d+d) : ℕ) : ℤ)) x) := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy => rw [map_add (frac d), map_add (part q), hx, hy,
      map_add (component _), map_add (frac d)]
  | monomial a r =>
    have hx := hom_nat.mpr (isHomogeneous_monomial (d := a) r rfl)
    have h : Pure (((Finsupp.degree a : ℕ) : ℤ) - ((Finsupp.degree (d+d) : ℕ) : ℤ))
        (frac d (monomial a r)) := by
      rw [pure_frac, sub_add_cancel]
      exact hx
    rw [h.part_eq, hx.component_eq]
    simp only [eq_sub_iff_add_eq]
    split <;> simp

theorem Quadratic.delta_part (h : Quadratic D) (q : ℤ) (x : Laurent ι K) :
    delta D (part q x) = part (q+1) (delta D x) := by
  obtain ⟨d,p,rfl⟩ := presentation x
  rw [part_frac, delta_frac, h.d_component, delta_frac, part_frac, add_right_comm]

omit [CharP K 2] in
theorem sum_part (x : Laurent ι K) {T : Finset ℤ}
    (h : ∀ e, x e ≠ 0 → ∑ i, e i ∈ T) : ∑ q ∈ T, part q x = x := by
  refine Finsupp.ext fun e => ?_
  rw [Finsupp.finsetSum_apply]
  simp only [part_apply, Finset.sum_ite_eq]
  by_cases he : x e = 0
  · simp [he]
  rw [ite_eq_left (h e he)]

end CharTwo.Vertex
