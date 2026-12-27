import CharTwo.Increasing
import CharTwo.VertexSplit

/-!
# Height projections from a genuine associated graded isomorphism

An increasing filtration uses the Rees quotient in CharTwo.Increasing.
The comparison below asks that the internal grading on the associated
graded ring be the one induced on each filtration quotient. We construct
all height projections by conjugating the canonical components.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer

open Regular
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    {J : Increasing K R}

/-- The comparison does not include a splitting of the filtration. -/
structure Associated (K : Type) [Field K] [Algebra K C] [Algebra K R] (J : Increasing K R)
    (HC : ℤ → C → Prop) (HR : ℤ → R → Prop) where
  equiv : C ≃ₐ[K] J.Gr
  bottom : J.space (-1) = ⊥
  induced (q : ℤ) (z : C) : HC q z ↔ ∀ m : ℤ, ∃ x : J.space m, HR q x.val ∧
    J.term m x = J.component m (equiv z)

namespace Associated

variable (A : Associated K J HC HR)

theorem component_mem (J : Increasing K R) (i : ℤ) (z : J.Gr) :
    J.component i z ∈ J.grade i := by
  obtain ⟨a,rfl⟩ := J.proj_surjective z
  exact ⟨J.toIndexedAlgebra.component i a,rfl⟩

theorem component_component (J : Increasing K R) (i j : ℤ) (z : J.Gr) :
    J.component i (J.component j z) = if i=j then J.component j z else 0 := by
  obtain ⟨x,hx⟩ := component_mem J j z
  rw [← hx]
  split
  · next h => subst i;exact J.component_term _ _
  next h => exact J.component_other h _

include A in
theorem zero_low {i : ℤ} (hi : i < 0) (x : J.space i) : x.val = 0 := by
  have h := J.mono (show i ≤ -1 by omega) x.property
  rwa [A.bottom,Submodule.mem_bot] at h

include A in
theorem component_neg {i : ℤ} (hi : i < 0) (z : J.Gr) : J.component i z = 0 := by
  obtain ⟨x,hx⟩ := component_mem J i z
  have he : x = 0 := Subtype.ext (A.zero_low hi x)
  rw [← hx,he,map_zero]

def proj (n : ℕ) : C →ₗ[K] C :=
  A.equiv.symm.toLinearMap.comp ((J.component n).comp A.equiv.toLinearMap)

theorem equiv_proj (n : ℕ) (z : C) :
    A.equiv (A.proj n z) = J.component n (A.equiv z) := A.equiv.apply_symm_apply _

theorem proj_orthogonal (n m : ℕ) (z : C) :
    A.proj n (A.proj m z) = if n=m then A.proj m z else 0 := by
  apply A.equiv.injective
  rw [A.equiv_proj,A.equiv_proj,component_component]
  split
  · next h => rw [ite_eq_left (by omega),A.equiv_proj]
  next h => rw [ite_eq_right (by omega),map_zero]

theorem proj_ext {x y : C} (h : ∀ n, A.proj n x = A.proj n y) : x = y := by
  apply A.equiv.injective
  apply J.component_ext
  intro i
  by_cases hi : i < 0
  · rw [A.component_neg hi,A.component_neg hi]
  rw [← Int.toNat_of_nonneg (show 0 ≤ i by omega),← A.equiv_proj,← A.equiv_proj,h]

theorem project (G : Grading (algebraMap K C) HC) {q : ℤ} {x : C} (hx : HC q x) (n : ℕ) :
    HC q (A.proj n x) := by
  apply (A.induced _ _).mpr
  intro m
  rw [A.equiv_proj,component_component]
  by_cases hm : m = n
  · subst m
    rw [ite_eq_left rfl]
    exact (A.induced _ _).mp hx _
  rw [ite_eq_right hm]
  have hz : HC q 0 := (G.fixed_iff _ _).mp (map_zero _)
  simpa only [map_zero] using (A.induced _ _).mp hz m

theorem support (J : Increasing K R) (z : J.Gr) :
    ∃ S : Finset ℕ, ∀ n ∉ S, J.component (n : ℤ) z = 0 := by
  induction z using J.induction with
  | zero => exact ⟨∅,fun _ _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨S,hS⟩ := hx
    obtain ⟨T,hT⟩ := hy
    refine ⟨S ∪ T,fun n hn => ?_⟩
    rw [map_add,hS n (fun h => hn (Finset.mem_union_left T h)),
      hT n (fun h => hn (Finset.mem_union_right S h)),add_zero]
  | hom i x =>
    refine ⟨{i.toNat},fun n hn => J.component_other ?_ _⟩
    rw [Finset.mem_singleton] at hn
    omega

theorem decompose (z : C) : ∃ S : Finset ℕ, ∑ n ∈ S, A.proj n z = z := by
  obtain ⟨S,hS⟩ := support J (A.equiv z)
  refine ⟨S,A.proj_ext ?_⟩
  intro n
  rw [map_sum]
  simp only [A.proj_orthogonal,Finset.sum_ite_eq]
  split
  · rfl
  next hn =>
    apply A.equiv.injective
    rw [A.equiv_proj,hS n hn,map_zero]

theorem top {x : C} (hx : x ≠ 0) :
    ∃ n, A.proj n x ≠ 0 ∧ ∀ i, n < i → A.proj i x = 0 := by
  classical
  obtain ⟨S,hS⟩ := support J (A.equiv x)
  let T := S.filter fun i => A.proj i x ≠ 0
  have outside (i) (hi : A.proj i x ≠ 0) : i ∈ T := by
    refine Finset.mem_filter.mpr ⟨?_,hi⟩
    by_contra hn
    exact hi (A.equiv.injective (by rw [A.equiv_proj,hS i hn,map_zero]))
  have ht : T.Nonempty := by
    by_contra h
    apply hx
    apply A.proj_ext
    intro i
    rw [map_zero]
    exact by_contra fun hi => h ⟨i,outside i hi⟩
  refine ⟨T.max' ht,(Finset.mem_filter.mp (T.max'_mem ht)).2,?_⟩
  intro i hi
  exact by_contra fun h => hi.not_ge (Finset.le_max' T i (outside _ h))

end Associated
end CharTwo.Vertex.Transfer
