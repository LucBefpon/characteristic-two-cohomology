import CharTwo.LocalLeading

/-!
# From actual cycle symbols to the second page

The two comparison maps both have source the associated graded of
cycles. The map to page two is multiplicative and its image contains
the squares. The map to the actual associated graded is surjective.
-/

namespace CharTwo.Local.Split
noncomputable section
open MvPolynomial Symbol Frontier.Lift

variable {ι K : Type} [Field K] (P : Split ι K)

theorem closed_zero : P.Closed 0 :=
  ⟨map_zero _, 0, by rw [map_zero, map_zero]⟩

theorem closed_add {a b : Q ι K} (ha : P.Closed a) (hb : P.Closed b) : P.Closed (a+b) := by
  obtain ⟨ha, u, hu⟩ := ha
  obtain ⟨hb, v, hv⟩ := hb
  exact ⟨by rw [map_add, ha, hb, zero_add], u+v, by rw [map_add, map_add, hu, hv]⟩

theorem closed_mul {a b : Q ι K} (ha : P.Closed a) (hb : P.Closed b) : P.Closed (a*b) := by
  obtain ⟨ha, u, hu⟩ := ha
  obtain ⟨hb, v, hv⟩ := hb
  refine ⟨by rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, zero_add], a*v+b*u, ?_⟩
  rw [Derivation.leibniz, hu, hv, map_add, Derivation.leibniz, Derivation.leibniz,
    ha, hb, smul_zero, smul_zero, add_zero, add_zero]

variable [CharP K 2]

open Classical in
/-- The page-two label, extended by zero away from page-two cycles. -/
def pageClass (x : Q ι K) : P.E₂ := if h : P.Closed x then P.label x h else 0

theorem pageClass_eq {x : Q ι K} (hx : P.Closed x) : P.pageClass x = P.label x hx := dite_eq_left hx

theorem pageClass_add {x y : Q ι K} (hx : P.Closed x) (hy : P.Closed y) :
    P.pageClass (x+y) = P.pageClass x + P.pageClass y := by
  rw [P.pageClass_eq (P.closed_add hx hy), P.pageClass_eq hx, P.pageClass_eq hy, P.label_add hx hy]

theorem pageClass_mul {x y : Q ι K} (hx : P.Closed x) (hy : P.Closed y) :
    P.pageClass (x*y) = P.pageClass x * P.pageClass y := by
  rw [P.pageClass_eq (P.closed_mul hx hy), P.pageClass_eq hx, P.pageClass_eq hy, P.label_mul hx hy]

theorem pageClass_zero : P.pageClass 0 = 0 := by
  rw [P.pageClass_eq P.closed_zero, label]
  exact (congrArg P.induced.cls (show P.rep 0 P.closed_zero = 0 from
    Subtype.ext (map_zero P.cls₁))).trans (map_zero _)

theorem pageClass_one : P.pageClass 1 = 1 := by
  have h : P.Closed 1 := ⟨P.d₀.map_one_eq_zero, 0, by rw [Derivation.map_one_eq_zero, map_zero]⟩
  rw [P.pageClass_eq h, label]
  exact (congrArg P.induced.cls (show P.rep 1 h = 1 from
    Subtype.ext (map_one P.cls₁))).trans (map_one _)

theorem sum_pageClasses {κ : Type} (s : Finset κ) (f : κ → Q ι K) (hf : ∀ i, P.Closed (f i)) :
    P.Closed (∑ i ∈ s, f i) ∧ P.pageClass (∑ i ∈ s, f i) = ∑ i ∈ s, P.pageClass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨P.closed_zero, P.pageClass_zero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, P.pageClass_add (hf i) ih.1, ih.2]
    exact ⟨P.closed_add (hf i) ih.1, rfl⟩

theorem spanning (S : AddSubgroup P.E₂)
    (h : ∀ n x, P.orders.Cycle n x → P.pageClass x ∈ S) :
    ∀ a, a ∈ S := by
  intro a
  obtain ⟨x, hx, rfl⟩ := P.label_surjective a
  rw [← P.pageClass_eq hx]
  have he := (P.sum_pageClasses (Finset.range (x.totalDegree+1))
    (fun n => homogeneousComponent n x) (P.closed_component hx)).2
  rw [sum_homogeneousComponent] at he
  rw [he]
  exact S.sum_mem fun i _ => h _ _ (P.component_cycle hx i)

variable [Finite ι]

theorem leading_closed (r : P.CycleGr) : P.Closed (P.leading r) := by
  induction r using gr_induction P.cycleFiltration with
  | zero => rw [map_zero]; exact P.closed_zero
  | add x y hx hy => rw [map_add]; exact P.closed_add hx hy
  | hom i a ha =>
    rw [leading_term]
    exact P.closed_of_cycle (Orders.actual_cycle P.good (P.term_actual ha))

/-- The map π going to the early page. -/
def π : P.CycleGr →+* P.E₂ where
  toFun r := P.pageClass (P.leading r)
  map_zero' := by rw [map_zero, P.pageClass_zero]
  map_one' := by rw [map_one, P.pageClass_one]
  map_add' r s := by rw [map_add, P.pageClass_add (P.leading_closed r) (P.leading_closed s)]
  map_mul' r s := by rw [map_mul, P.pageClass_mul (P.leading_closed r) (P.leading_closed s)]

theorem π_apply (r : P.CycleGr) : P.π r = P.pageClass (P.leading r) := rfl

theorem π_squares (a : P.E₂) : ∃ r, P.π r = a ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := P.label_surjective a
  obtain ⟨r, hr⟩ := P.squares x
  exact ⟨r, by rw [π_apply, hr, pow_two, P.pageClass_mul hx hx, P.pageClass_eq hx, pow_two]⟩

/-- The map ν going to the actual associated graded. -/
abbrev ν : P.CycleGr →+* P.ClassGr := grClass P.D (origin ι K)

omit [CharP K 2] [Finite ι] in
theorem ν_surjective : Function.Surjective P.ν := grClass_surjective _ _

end
end CharTwo.Local.Split
