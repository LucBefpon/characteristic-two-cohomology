import CharTwo.VertexOrbitOpenOrder

/-!
# A common leading coefficient for monomial reduction

Work directly in the algebra A generated over B by the tuple v.
The lower span is the span of all strictly smaller monomials. For
every exponent that admits a nonzero leading coefficient, one fixed
nonzero scalar works simultaneously. All remaining monomials are
linearly independent over B.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
variable {I A B : Type} [Fintype I] [LinearOrder I] [CommRing A] [CommRing B] [Algebra B A]

variable (B) (v : I → A)

def lower (e : I → ℕ) : Submodule B A :=
  Submodule.span B (monomial v '' {f | toLex f < toLex e})

def leading (e : I → ℕ) : Prop := ∃ b : B, b ≠ 0 ∧ b • monomial v e ∈ lower B v e

abbrev Standard := {e : I → ℕ // ¬ leading B v e}

def standard (e : Standard B v) : A := monomial v e.val

theorem standard_independent : LinearIndependent B (standard B v) := by
  classical
  apply linearIndependent_iff'.mpr
  intro S g he i hi
  by_contra hn
  let T := S.filter (fun j => g j ≠ 0)
  have ht : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨m,hm,hmax⟩ := T.exists_max_image (fun j => toLex j.val) ht
  obtain ⟨hms,hg⟩ := Finset.mem_filter.mp hm
  refine m.property ⟨g m,hg,?_⟩
  rw [←Finset.add_sum_erase _ _ hms] at he
  have hme : g m • monomial v m.val = -∑ j ∈ S.erase m, g j • standard B v j :=
    eq_neg_of_add_eq_zero_left he
  rw [hme]
  apply Submodule.neg_mem
  refine Submodule.sum_mem _ fun j hj => ?_
  obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
  by_cases hgj : g j = 0
  · rw [hgj,zero_smul]
    exact Submodule.zero_mem _
  have hlt : toLex j.val < toLex m.val :=
    lt_of_le_of_ne (hmax j (Finset.mem_filter.mpr ⟨hjs,hgj⟩))
      (fun h => hne (Subtype.ext (toLex.injective h)))
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.val,hlt,rfl⟩)

variable {B v}

theorem lower_mul {e f : I → ℕ} {x : A} (hx : x ∈ lower B v e) :
    x * monomial v f ∈ lower B v (e+f) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,ha,rfl⟩ := h
    rw [←monomial_add]
    exact Submodule.subset_span ⟨a+f,show toLex a + toLex f < toLex e + toLex f from
      add_lt_add_left (show toLex a < toLex e from ha) _,rfl⟩
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul b _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ b hx

theorem lower_divides {e f : I → ℕ} {b c : B}
    (h : b • monomial v e ∈ lower B v e) (he : e ≤ f) (hc : b ∣ c) :
    c • monomial v f ∈ lower B v f := by
  obtain ⟨g,rfl⟩ := exists_add_of_le he
  obtain ⟨z,rfl⟩ := hc
  rw [mul_comm b,mul_smul,monomial_add,←smul_mul_assoc]
  exact Submodule.smul_mem _ _ (lower_mul h)

def Reduction (s : B) (v : I → A) : Prop := ∀ e, leading B v e → s • monomial v e ∈ lower B v e

theorem reduction [IsDomain B] (v : I → A) : ∃ s : B, s ≠ 0 ∧ Reduction s v := by
  classical
  obtain ⟨J,hj,ht⟩ := finite_leading (leading B v)
  choose b hb using fun e : J => show ∃ c : B, c ≠ 0 ∧ c • monomial v e.val ∈ lower B v e.val
    from hj _ e.property
  refine ⟨∏ e, b e,Finset.prod_ne_zero_iff.mpr (fun e _ => (hb e).1),?_⟩
  intro f hf
  obtain ⟨e,hj',he⟩ := ht f hf
  exact lower_divides (hb ⟨e,hj'⟩).2 he (Finset.dvd_prod_of_mem b (Finset.mem_univ _))

end
end CharTwo.OrbitOpen
