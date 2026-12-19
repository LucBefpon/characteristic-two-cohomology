import CharTwo.VertexComplex
import CharTwo.VertexCover

/-!
# Vertical cohomology is the localization of polynomial cohomology

The relation `Rep D s x y` says that the Laurent cycle `x` represents `y`
in the localization of the quotient `D.H` at the product of the square
classes indexed by `s`. Its existence, uniqueness and exact kernel are
proved by clearing denominators. In particular the proof does not assume
that the square classes are regular in cohomology.
-/

noncomputable section
namespace CharTwo.Vertex

open MvPolynomial Cover

set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] (D : Differential K (Poly ι K))

/-- The square classes defining the principal-open cover of the puncture. -/
def squareClass (i : ι) : D.H := D.cls ⟨X i ^ 2, by rw [pow_two]; exact d_square D _⟩

/-- A square monomial regarded as a cycle. -/
def denominator (d : ι →₀ ℕ) : D.cycles := ⟨den K d,d_den D d⟩

@[simp] theorem denominator_val (d : ι →₀ ℕ) : (denominator D d).val = den K d := rfl

theorem denominator_add (d u : ι →₀ ℕ) :
    denominator D (d+u) = denominator D d * denominator D u :=
  Subtype.ext (den_add _ _)

theorem cls_denominator (s : Finset ι) (m : ℕ) :
    D.cls (denominator D (block s m)) = (∏ i ∈ s, squareClass D i) ^ m := by
  let cycles : ι → D.cycles := fun i => ⟨X i ^ 2,by rw [pow_two]; exact d_square D _⟩
  change _ = (∏ i ∈ s, D.cls (cycles i)) ^ m
  rw [← map_prod, ← map_pow]
  apply congrArg D.cls
  apply Subtype.ext
  change den K (block s m) = D.cycles.val ((∏ i ∈ s, cycles i) ^ m)
  rw [den_block_pow, den_block_prod, map_pow, map_prod]
  rfl

abbrev Local (s : Finset ι) := Chart (squareClass D) s
abbrev localize (s : Finset ι) := loc (squareClass D) s
abbrev Puncture [DecidableEq ι] := sections (squareClass D)
abbrev restrict [DecidableEq ι] := res (squareClass D)

/-- The cycle `x` and its class `y` have matching numerator and denominator. -/
def Rep (s : Finset ι) (x : Laurent ι K) (y : Local D s) : Prop :=
  ∃ (m : ℕ) (z : D.cycles), x = frac (block s m) z.val ∧
    y * localize D s (D.cls (denominator D (block s m))) = localize D s (D.cls z)

theorem unit_denom (s : Finset ι) (m : ℕ) :
    IsUnit (localize D s (D.cls (denominator D (block s m)))) := by
  rw [cls_denominator, map_pow]
  exact (chart_unit (squareClass D) s).pow m

theorem rep_of_frac (s : Finset ι) (m : ℕ) (z : D.cycles) :
    ∃ y, Rep D s (frac (block s m) z.val) y := by
  obtain ⟨u,hu⟩ := unit_denom D s m
  refine ⟨localize D s (D.cls z) * (↑u⁻¹ : Local D s),m,z,rfl,?_⟩
  rw [← hu, mul_assoc, Units.inv_mul, mul_one]

theorem rep_of_local {s : Finset ι} (y : Local D s) : ∃ x, Rep D s x y := by
  obtain ⟨m,a,ha⟩ := exists_num (squareClass D) y
  obtain ⟨z,rfl⟩ := D.cls_surjective a
  exact ⟨_,m,z,rfl,by rw [cls_denominator, map_pow]; exact ha⟩

theorem rep_global (s : Finset ι) (z : D.cycles) :
    Rep D s (frac 0 z.val) (localize D s (D.cls z)) := by
  refine ⟨0,z,by rw [block_zero],?_⟩
  rw [cls_denominator, pow_zero, map_one, mul_one]

theorem rep_zero (s : Finset ι) : Rep D s 0 0 := by
  refine ⟨0,0,?_,?_⟩
  · exact (map_zero _).symm
  rw [zero_mul, map_zero, map_zero]

variable {D} {s t : Finset ι} {x x' : Laurent ι K} {y y' : Local D s}

theorem Rep.on_chart (h : Rep D s x y) : On s x := by
  obtain ⟨m,z,rfl,_⟩ := h
  exact on_frac _ _ _

/-- Fractions with equal Laurent expansions give equal classes, regardless
of the numerator and denominator chosen for the second expansion. -/
theorem Rep.value (h : Rep D s x y) {d : ι →₀ ℕ} {z : D.cycles}
    (hz : x = frac d z.val) :
    y * localize D s (D.cls (denominator D d)) = localize D s (D.cls z) := by
  obtain ⟨m,w,rfl,hw⟩ := h
  have hc : w * denominator D d = z * denominator D (block s m) :=
    Subtype.ext (frac_eq.mp hz)
  apply (unit_denom D s m).mul_right_cancel
  rw [mul_right_comm, hw, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hc]

theorem Rep.unique (h : Rep D s x y) (h' : Rep D s x y') : y = y' := by
  obtain ⟨m,z,hz,he⟩ := h'
  exact (unit_denom D s m).mul_right_cancel ((h.value (z := z) hz).trans he.symm)

theorem Rep.add (h : Rep D s x y) (h' : Rep D s x' y') :
    Rep D s (x+x') (y+y') := by
  obtain ⟨m,z,rfl,hz⟩ := h
  obtain ⟨n,w,rfl,hw⟩ := h'
  refine ⟨m+n,z * denominator D (block s n) + w * denominator D (block s m),?_,?_⟩
  · change _ = frac (block s (m+n)) (z.val * den K (block s n) + w.val * den K (block s m))
    rw [block_add, map_add, frac_raise, add_comm (block s m), frac_raise]
  rw [block_add, denominator_add, map_mul, map_mul, add_mul, ← mul_assoc, hz,
      mul_comm (localize D s (D.cls (denominator D (block s m)))), ← mul_assoc, hw,
      map_add, map_add, map_mul, map_mul, map_mul, map_mul]

theorem Rep.neg (h : Rep D s x y) : Rep D s (-x) (-y) := by
  obtain ⟨m,z,rfl,hz⟩ := h
  refine ⟨m,-z,?_,?_⟩
  · exact (map_neg _ _).symm
  rw [neg_mul, hz, map_neg, map_neg]

theorem Rep.sub (h : Rep D s x y) (h' : Rep D s x' y') :
    Rep D s (x-x') (y-y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem Rep.sum {α : Type} (u : Finset α) {a : α → Laurent ι K} {b : α → Local D s}
    (h : ∀ i ∈ u, Rep D s (a i) (b i)) :
    Rep D s (∑ i ∈ u, a i) (∑ i ∈ u, b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact rep_zero D s
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i u)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Rep.change (h : Rep D s x y) (hst : s ⊆ t) :
    Rep D t x (Cover.change (squareClass D) hst y) := by
  classical
  obtain ⟨m,z,rfl,hz⟩ := h
  have hb : block t m = block s m + block (t \ s) m := by
    refine Finsupp.ext fun i => ?_
    rw [Finsupp.add_apply]
    by_cases hi : i ∈ s
    · rw [block_mem hi, block_mem (hst hi), block_notMem (by simp [hi]), add_zero]
    rw [block_notMem hi, zero_add]
    by_cases ht : i ∈ t
    · rw [block_mem ht, block_mem (Finset.mem_sdiff.mpr ⟨ht,hi⟩)]
    rw [block_notMem ht, block_notMem (by simp [ht])]
  refine ⟨m,z * denominator D (block (t \ s) m),?_,?_⟩
  · change _ = frac (block t m) (z.val * den K (block (t \ s) m))
    rw [hb, frac_raise]
  have he := congrArg (Cover.change (squareClass D) hst) hz
  rw [map_mul, change_loc, change_loc] at he
  rw [hb, denominator_add, map_mul, map_mul, ← mul_assoc, he, map_mul, map_mul]

variable [Fintype ι]

theorem Rep.cycle (h : Rep D s x y) : delta D x = 0 := by
  obtain ⟨m,z,rfl,_⟩ := h
  rw [delta_frac_zero, D.d_cycle]

theorem rep_of_cycle (h : On s x) (hx : delta D x = 0) : ∃ y, Rep D s x y := by
  obtain ⟨m,p,rfl⟩ := h.presentation
  exact rep_of_frac D s m ⟨p,(delta_frac_zero D).mp hx⟩

theorem rep_delta (D : Differential K (Poly ι K)) (h : On s x) : Rep D s (delta D x) 0 := by
  obtain ⟨m,p,rfl⟩ := h.presentation
  exact ⟨m,⟨D.d p,D.sq p⟩,delta_frac _ _ _,by rw [zero_mul, D.exact_zero, map_zero]⟩

/-- Vertical boundaries are precisely the cycles representing zero in the
localization of the quotient ring, even when the denominator is a zero divisor. -/
theorem rep_zero_iff : Rep D s x 0 ↔ ∃ w, On s w ∧ x = delta D w := by
  constructor
  · rintro ⟨m,z,rfl,hz⟩
    rw [zero_mul] at hz
    obtain ⟨n,hn⟩ := (zero_iff (squareClass D) s _).mp hz.symm
    have he : D.cls (z * denominator D (block s n)) = 0 := by
      rw [map_mul, cls_denominator]
      exact (mul_comm (D.cls z) _).trans hn
    obtain ⟨p,hp⟩ := D.cls_eq_zero_iff.mp he
    refine ⟨frac (block s (m+n)) p,on_frac _ _ _,?_⟩
    rw [delta_frac, hp, block_add]
    exact (frac_raise _ _ _).symm
  rintro ⟨w,hw,rfl⟩
  exact rep_delta D hw

end CharTwo.Vertex
