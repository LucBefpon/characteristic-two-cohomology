import CharTwo.VertexFRegular
import CharTwo.VertexFree

/-!
# A homogeneous component of a Frobenius-linear map
Keep the part taking degree qj+n to degree j, where q is a power
of the characteristic. The sum over degrees is pointwise finite,
including when the map itself is not homogeneous.
-/
noncomputable section
namespace CharTwo.Vertex.FRegular

open Regular
set_option autoImplicit false

variable {K C : Type} [Field K] [CommRing C] [Algebra K C] {H : ℤ → C → Prop}
  (G : Grading (algebraMap K C) H) (e n : ℕ) (f : C →+ C)


theorem equal_components {x y : C} (h : ∀ i, G.proj i x = G.proj i y) : x = y := by
  obtain ⟨T,hT⟩ := G.decompose (x-y)
  apply sub_eq_zero.mp
  rw [← hT]
  exact Finset.sum_eq_zero fun i _ => by rw [map_sub,h i,sub_self]

def inputDegree (e n : ℕ) (j : ℤ) : ℤ := ((2^e : ℕ) : ℤ) * j + n

theorem inputDegree_injective : Function.Injective (inputDegree e n) := by
  intro i j h
  have hq : ((2^e : ℕ) : ℤ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hq (add_right_cancel h)

/-- The requested component exists for a single homogeneous input. -/
theorem select_pure {z : C} {i : ℤ} (hz : H i z) :
    ∃ y : C, ∀ j, G.proj j y = G.proj j (f (G.proj (inputDegree e n j) z)) := by
  by_cases h : ∃ k, inputDegree e n k = i
  · obtain ⟨k,rfl⟩ := h
    refine ⟨G.proj k (f z),fun j => ?_⟩
    simp only [G.on_pure (G.homogeneous k (f z)), G.on_pure hz,
      (inputDegree_injective e n).eq_iff]
    split
    · next hj => subst j; rfl
    rw [map_zero,map_zero]
  · refine ⟨0,fun j => ?_⟩
    rw [G.on_pure hz,ite_eq_right (fun he => h ⟨j,he⟩),map_zero,map_zero,map_zero]

theorem select_exists (x : C) :
    ∃ y : C, ∀ j, G.proj j y = G.proj j (f (G.proj (inputDegree e n j) x)) := by
  obtain ⟨S,hS⟩ := G.decompose x
  choose v hv using fun i => select_pure G e n f (G.homogeneous i x)
  refine ⟨∑ i ∈ S, v i,fun j => ?_⟩
  conv_rhs => rw [← hS,map_sum,map_sum,map_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hv i j

def selectDegree : C →+ C where
  toFun x := (select_exists G e n f x).choose
  map_zero' := by
    apply equal_components G
    intro j
    rw [(select_exists G e n f 0).choose_spec,map_zero,map_zero]
  map_add' x y := by
    apply equal_components G
    intro j
    rw [(select_exists G e n f (x+y)).choose_spec,map_add (G.proj j) _ _,
      (select_exists G e n f x).choose_spec,(select_exists G e n f y).choose_spec]
    simp only [map_add]

theorem selectDegree_apply (x : C) (j : ℤ) :
    G.proj j (selectDegree G e n f x) = G.proj j (f (G.proj (inputDegree e n j) x)) :=
  (select_exists G e n f x).choose_spec j

theorem selectDegree_pure (x y : C) (i : ℤ) (hx : H i x) (hf : FLinear e f) :
    selectDegree G e n f (x^(2^e)*y) = x * selectDegree G e n f y := by
  apply equal_components G
  intro j
  have h : inputDegree e n j - ((2^e : ℕ) : ℤ) * i = inputDegree e n (j-i) := by
    unfold inputDegree
    ring
  rw [selectDegree_apply, G.times (G.power hx (2^e)), h, hf, G.times hx, G.times hx, selectDegree_apply]

variable [CharP C 2]

theorem selectDegree_linear (hf : FLinear e f) : FLinear e (selectDegree G e n f) := by
  intro x y
  obtain ⟨S,hS⟩ := G.decompose x
  rw [← hS,← iterateFrobenius_def,map_sum,Finset.sum_mul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterateFrobenius_def]
  exact selectDegree_pure G e n f _ _ i (G.homogeneous i x) hf

end CharTwo.Vertex.FRegular
