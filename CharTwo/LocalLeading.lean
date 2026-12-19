import CharTwo.LocalCorrection

/-!
# Leading terms of actual cycles

The associated graded ring of cycles embeds into the polynomial
algebra. Its image consists of polynomials whose homogeneous
components all lift to genuine cycles with those leading terms.
-/

namespace CharTwo.Local.Split
noncomputable section
open MvPolynomial Symbol Frontier.Lift

variable {ι K : Type} [Field K] (P : Split ι K)

abbrev cycleFiltration := Z P.D (origin ι K)
abbrev classFiltration := L P.D (origin ι K)
abbrev CycleGr := Gr P.cycleFiltration
abbrev ClassGr := Gr (A := P.D.H) P.classFiltration

def initial : rees P.cycleFiltration →+ Q ι K where
  toFun r := r.val.sum fun n z => homogeneousComponent n z.val
  map_zero' := Polynomial.sum_zero_index _
  map_add' a b := Polynomial.sum_add_index a.val b.val _ (fun _ => map_zero _)
    (fun _ x y => map_add _ x.val y.val)

theorem initial_mono {n : ℕ} {z : P.D.cycles} (hz : z ∈ P.cycleFiltration n) :
    P.initial (mono P.cycleFiltration n z hz) = homogeneousComponent n z.val :=
  Polynomial.sum_monomial_index z (fun j z => homogeneousComponent j z.val) (map_zero _)

def coefficient : P.CycleGr →+ Q ι K :=
  Symbol.descend _ P.initial <| by
    intro r hr
    change r.val.sum (fun n z => homogeneousComponent n z.val) = 0
    rw [Polynomial.sum_def]
    exact Finset.sum_eq_zero fun n _ => high_component (hr n)

theorem coefficient_term {n : ℕ} {z : P.D.cycles} (hz : z ∈ P.cycleFiltration n) :
    P.coefficient (term P.cycleFiltration n z hz) = homogeneousComponent n z.val := by
  rw [coefficient, term, descend_grMk, initial_mono]

theorem coefficient_mul (x y : P.CycleGr) :
    P.coefficient (x*y) = P.coefficient x * P.coefficient y := by
  induction x using gr_induction P.cycleFiltration with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | hom i a ha =>
    induction y using gr_induction P.cycleFiltration with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | hom j b hb =>
      rw [term_mul, coefficient_term, coefficient_term, coefficient_term]
      exact leading_mul (show a.val ∈ origin ι K ^ i from ha)
        (show b.val ∈ origin ι K ^ j from hb)

/-- The leading polynomial, defined on the entire graded ring. -/
def leading : P.CycleGr →+* Q ι K where
  __ := P.coefficient
  map_one' := by
    change P.coefficient 1 = 1
    rw [← term_one P.cycleFiltration (mem_zero _ _), P.coefficient_term]
    exact hom_component_self (isHomogeneous_one ι K)
  map_mul' := P.coefficient_mul

theorem leading_term {n : ℕ} {z : P.D.cycles} (hz : z ∈ P.cycleFiltration n) :
    P.leading (term P.cycleFiltration n z hz) = homogeneousComponent n z.val :=
  P.coefficient_term hz

theorem leading_proj (n : ℕ) (x : P.CycleGr) :
    P.leading (proj P.cycleFiltration n x) = homogeneousComponent n (P.leading x) := by
  induction x using gr_induction P.cycleFiltration with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hom i a ha =>
    rw [proj_term, leading_term, hom_component (component_hom i a.val)]
    split
    · exact P.leading_term ha
    · exact map_zero _

theorem leading_injective : Function.Injective P.leading := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨r, rfl⟩ := grMk_surjective _ x
  apply (grMk_eq_zero_iff _ _).mpr
  intro n
  have he := P.leading_proj n (grMk _ r)
  rw [proj_grMk, leading_term, hx, map_zero] at he
  have hr := remainder ((mem_Z P.D (origin ι K)).mp (coeff_mem _ r n))
  rw [he, sub_zero] at hr
  exact hr

theorem term_actual {n : ℕ} {z : P.D.cycles} (hz : z ∈ P.cycleFiltration n) :
    P.orders.Actual n (homogeneousComponent n z.val) :=
  ⟨P.mem_H.mpr (component_hom _ _), z.val - homogeneousComponent n z.val,
    remainder ((mem_Z P.D _).mp hz), by rw [add_sub_cancel]; exact z.property⟩

theorem projection_actual (x : P.CycleGr) (n : ℕ) :
    P.orders.Actual n (homogeneousComponent n (P.leading x)) := by
  obtain ⟨r, rfl⟩ := grMk_surjective _ x
  rw [← P.leading_proj, proj_grMk, leading_term]
  exact P.term_actual (coeff_mem _ r n)

theorem actual_term {n : ℕ} {x : Q ι K} (h : P.orders.Actual n x) :
    ∃ z : P.D.cycles, z ∈ P.cycleFiltration n ∧ homogeneousComponent n z.val = x := by
  obtain ⟨hx, y, hy, he⟩ := h
  have hx' := P.mem_H.mp hx
  refine ⟨⟨x+y, he⟩, (origin ι K ^ n).add_mem (homogeneous_origin hx')
      (Ideal.pow_le_pow_right (Nat.le_succ n) (P.mem_F.mp hy)), ?_⟩
  change homogeneousComponent n (x+y) = x
  rw [map_add, hom_component_self hx', high_component (P.mem_F.mp hy), add_zero]

theorem squares [CharP K 2] (x : Q ι K) : ∃ r, P.leading r = x ^ 2 := by
  let : CharP (Q ι K) 2 := charP_of_injective_ringHom (C_injective ι K) _
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r+s, by rw [map_add, hr, hs, CharTwo.add_sq]⟩
  | monomial a r =>
    let x := monomial a r
    let z : P.D.cycles := ⟨x^2, P.D.sq_cycle x⟩
    have hx : x.IsHomogeneous (Finsupp.degree a) := isHomogeneous_monomial r rfl
    have hh : (x^2).IsHomogeneous (Finsupp.degree a + Finsupp.degree a) :=
      by rw [pow_two]; exact hx.mul hx
    have hz : z ∈ P.cycleFiltration (Finsupp.degree a + Finsupp.degree a) := homogeneous_origin hh
    exact ⟨term P.cycleFiltration _ z hz, (P.leading_term hz).trans (hom_component_self hh)⟩

end
end CharTwo.Local.Split
