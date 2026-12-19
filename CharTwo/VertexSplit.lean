import CharTwo.VertexFree

/-!
# A splitting of an associated graded algebra

The source C is the associated graded for an increasing height
filtration of R. Choose vector-space lifts compatible with an internal
grading. Products of pure height have the prescribed leading term and
no higher terms. No condition is imposed on lower terms.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer

open Regular
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}

/-- A split increasing multiplicative filtration with internally graded
lifts. Heights are nonnegative but can have arbitrary finite support for
each element. -/
structure Split (K : Type) [Field K] [Algebra K C] [Algebra K R]
    (HC : ℤ → C → Prop) (HR : ℤ → R → Prop) where
  lift : C ≃ₗ[K] R
  graded (q x) : HR q (lift x) ↔ HC q x
  proj : ℕ → C →ₗ[K] C
  project {q x} : HC q x → ∀ i, HC q (proj i x)
  orthogonal (i j x) : proj i (proj j x) = if i = j then proj j x else 0
  decompose (x) : ∃ S : Finset ℕ, ∑ i ∈ S, proj i x = x
  leading {n m x y} : proj n x = x → proj m y = y →
    ∀ i, n+m ≤ i → proj i (lift.symm (lift x * lift y)) = if i = n+m then x*y else 0

namespace Split

variable (A : Split K HC HR)

theorem pure (n : ℕ) (x : C) : A.proj n (A.proj n x) = A.proj n x := by
  rw [A.orthogonal,ite_eq_left rfl]

theorem outside {T : Finset ℕ} {x : C} (hT : ∑ j ∈ T, A.proj j x = x)
    {i : ℕ} (hi : i ∉ T) : A.proj i x = 0 := by
  rw [← hT,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [A.orthogonal,ite_eq_right (by rintro rfl;contradiction)]

theorem ext {x y : C} (h : ∀ i, A.proj i x = A.proj i y) : x = y := by
  obtain ⟨T,hT⟩ := A.decompose (x-y)
  apply sub_eq_zero.mp
  rw [← hT]
  exact Finset.sum_eq_zero fun i _ => by rw [map_sub,h,sub_self]

/-- Multiply the height i part by t to the power i. -/
def scaleFun (t : K) (x : C) : C :=
  ∑ i ∈ (A.decompose x).choose, t^i • A.proj i x

theorem proj_scaleFun (t : K) (x : C) (i : ℕ) :
    A.proj i (A.scaleFun t x) = t ^ i • A.proj i x := by
  rw [scaleFun,map_sum]
  simp only [map_smul,A.orthogonal,smul_ite,smul_zero,Finset.sum_ite_eq]
  split
  · rfl
  next hi => rw [A.outside (A.decompose x).choose_spec hi,smul_zero]

def scale (t : K) : C →ₗ[K] C where
  toFun := A.scaleFun t
  map_add' x y := A.ext fun i => by
    rw [A.proj_scaleFun,map_add,map_add,A.proj_scaleFun,A.proj_scaleFun,smul_add]
  map_smul' c x := A.ext fun i => by
    change A.proj i (A.scaleFun t (c • x)) = A.proj i (c • A.scaleFun t x)
    rw [A.proj_scaleFun,map_smul,map_smul,A.proj_scaleFun,smul_comm]

theorem proj_scale (t : K) (x : C) (i : ℕ) : A.proj i (A.scale t x) = t ^ i • A.proj i x :=
  A.proj_scaleFun t x i

theorem scale_pure {n : ℕ} {x : C} (hx : A.proj n x = x) (t : K) :
    A.scale t x = t ^ n • x := by
  apply A.ext
  intro i
  rw [A.proj_scale,map_smul]
  by_cases hi : i = n
  · rw [hi]
  have hz : A.proj i x = 0 :=
    (congrArg (A.proj i) hx.symm).trans ((A.orthogonal i n x).trans (ite_eq_right hi))
  rw [hz,smul_zero,smul_zero]

theorem scale_scale {t u : K} (ht : t*u=1) (x : C) : A.scale t (A.scale u x) = x := by
  apply A.ext
  intro i
  rw [A.proj_scale,A.proj_scale,smul_smul,← mul_pow,ht,one_pow,one_smul]

theorem scale_graded (G : Grading (algebraMap K C) HC) {q : ℤ} {x : C}
    (hx : HC q x) (t : K) : HC q (A.scale t x) := by
  change A.scaleFun t x ∈ G.part q
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (A.project hx i)

theorem scale_iff (G : Grading (algebraMap K C) HC) {t : K} (ht : t ≠ 0)
    (q : ℤ) (x : C) : HC q (A.scale t x) ↔ HC q x := by
  refine ⟨fun h => ?_,fun h => A.scale_graded G h t⟩
  have he := A.scale_graded G h t⁻¹
  rwa [A.scale_scale (inv_mul_cancel₀ ht)] at he

def scaleEquiv {t : K} (ht : t ≠ 0) : C ≃ₗ[K] C where
  toLinearMap := A.scale t
  invFun := A.scale t⁻¹
  left_inv := A.scale_scale (inv_mul_cancel₀ ht)
  right_inv := A.scale_scale (mul_inv_cancel₀ ht)

/-- The nonzero fibers are isomorphic as vector spaces to R by lift
after height scaling. -/
def fiber {t : K} (ht : t ≠ 0) : C ≃ₗ[K] R := (A.scaleEquiv ht).trans A.lift

theorem fiber_apply {t : K} (ht : t ≠ 0) (x : C) :
    A.fiber ht x = A.lift (A.scale t x) := rfl

theorem fiber_symm {t : K} (ht : t ≠ 0) (x : R) :
    (A.fiber ht).symm x = A.scale t⁻¹ (A.lift.symm x) := rfl

theorem fiber_graded (G : Grading (algebraMap K C) HC) {t : K} (ht : t ≠ 0)
    (q : ℤ) (x : C) : HR q (A.fiber ht x) ↔ HC q x := by
  rw [A.fiber_apply,A.graded,A.scale_iff G ht]

end Split
end CharTwo.Vertex.Transfer
