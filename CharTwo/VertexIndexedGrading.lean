import CharTwo.IndexedAlgebra
import CharTwo.VertexFree
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Grading and domain tests for indexed section algebras

Grouping the coefficients of a direct sum by an additive nonnegative
integer function defines the internal grading. To detect products it
suffices to test multiplication on the original coefficient spaces.
-/

noncomputable section
namespace CharTwo.Vertex.Indexed

open AddMonoidAlgebra
set_option autoImplicit false

variable {K B ι : Type} [Field K] [CommRing B] [Algebra K B] [AddCommMonoid ι]
  (E : IndexedAlgebra K B ι) (f : ι → ℤ)

def pure (q : ℤ) (x : E.sums) : Prop := ∀ i, f i ≠ q → x.val.coeff i = 0

theorem ext {x y : E.sums} (h : ∀ i, x.val.coeff i = y.val.coeff i) : x = y :=
  Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext h))

def project (q : ℤ) : E.sums →+ E.sums where
  toFun x := ⟨ofCoeff (x.val.coeff.filter (fun i => f i = q)),by
    intro i
    rw [coeff_ofCoeff,Finsupp.filter_apply]
    split
    · exact E.coeff_mem x i
    · exact Submodule.zero_mem _⟩
  map_zero' := ext E fun i => by simp [Finsupp.filter_apply]
  map_add' := fun x y => ext E fun i => by
    change (ofCoeff ((x.val+y.val).coeff.filter (fun i => f i = q))).coeff i =
      (ofCoeff (x.val.coeff.filter (fun i => f i = q)) +
        ofCoeff (y.val.coeff.filter (fun i => f i = q))).coeff i
    simp only [coeff_add,Finsupp.add_apply,Finsupp.filter_apply]
    split <;> simp

theorem coeff_project (q : ℤ) (x : E.sums) (i : ι) :
    (project E f q x).val.coeff i = if f i=q then x.val.coeff i else 0 :=
  Finsupp.filter_apply _ _ _

theorem coeff_total {α : Type} (s : Finset α) (x : α → E.sums) (i : ι) :
    (∑ a ∈ s, x a).val.coeff i = ∑ a ∈ s, (x a).val.coeff i := by
  exact map_sum ((E.space i).subtype.comp (E.component i)) x s

theorem positive (hp : ∀ i, 0 ≤ f i) {q : ℤ} {x : E.sums} (hq : q < 0)
    (hx : pure E f q x) : x = 0 := by
  apply ext E
  intro i
  exact hx i (ne_of_gt (lt_of_lt_of_le hq (hp i)))

def grading (ha : ∀ i j, f (i+j) = f i + f j) (hp : ∀ i, 0 ≤ f i) :
    Regular.Grading (algebraMap K ↥E.sums) (pure E f) where
  proj := project E f
  homogeneous q x i hi := (coeff_project E f q x i).trans (ite_eq_right hi)
  on_pure := by
    intro q x hx p
    apply ext E
    intro i
    rw [coeff_project]
    by_cases hi : f i = q
    · rw [hi]
      split
      · next h => subst p;rw [ite_eq_left rfl]
      next h => rw [ite_eq_right (Ne.symm h)];rfl
    rw [hx _ hi,ite_self]
    split
    · exact (hx _ hi).symm
    rfl
  decompose x := by
    refine ⟨x.val.coeff.support.image f,ext E fun i => ?_⟩
    rw [coeff_total]
    simp only [coeff_project,Finset.sum_ite_eq]
    split
    · rfl
    next h =>
      exact Eq.symm ((not_not.mp (fun hn => h (Finset.mem_image_of_mem _
        (Finsupp.mem_support_iff.mpr hn)))))
  multiply := by
    classical
    intro p q x y hx hy k hk
    change (x.val*y.val).coeff k = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    dsimp only
    split
    · next he =>
        subst k
        by_cases h : f i = p
        · have hn : f j ≠ q := fun e => hk (by rw [ha,h,e])
          rw [hy j hn,mul_zero]
        rw [hx i h,zero_mul]
    · rfl
  scalar c := by
    intro i hi
    have h := ha 0 0
    rw [add_zero] at h
    have hn : i ≠ 0 := by intro he;subst i;omega
    change (algebraMap K (AddMonoidAlgebra B ι) c).coeff i = 0
    rw [Algebra.algebraMap_eq_smul_one,one_def,smul_single,coeff_single,
      Finsupp.single_eq_of_ne hn]
  positive := positive E f hp

theorem coeff_unique {x y : E.sums} {i j : ι} (hi : i ∈ x.val.coeff.support)
    (hj : j ∈ y.val.coeff.support) (hu : UniqueAdd x.val.coeff.support y.val.coeff.support i j) :
    (x*y).val.coeff (i+j) = x.val.coeff i * y.val.coeff j := by
  classical
  change (x.val*y.val).coeff (i+j) = _
  rw [coeff_mul,Finsupp.sum,Finset.sum_eq_single_of_mem i hi]
  · rw [Finsupp.sum,Finset.sum_eq_single_of_mem j hj]
    · exact ite_eq_left rfl
    intro k hk hn
    exact ite_eq_right fun e => hn (hu hi hk e).2
  intro k hk hn
  exact Finset.sum_eq_zero fun l hl => ite_eq_right fun e => hn (hu hk hl e).1

theorem support_nonempty {x : E.sums} (hx : x ≠ 0) : x.val.coeff.support.Nonempty := by
  apply Finsupp.support_nonempty_iff.mpr
  intro h
  exact hx (Subtype.ext (AddMonoidAlgebra.ext h))

theorem domain [Nontrivial B] [UniqueSums ι]
    (hm : ∀ {i j : ι} {x y : B}, x ∈ E.space i → y ∈ E.space j →
      x ≠ 0 → y ≠ 0 → x*y ≠ 0) : IsDomain ↥E.sums := by
  let : NoZeroDivisors ↥E.sums := ⟨by
    intro x y h
    by_cases hx : x = 0
    · exact Or.inl hx
    refine Or.inr (by_contra fun hy => ?_)
    obtain ⟨i,hi,j,hj,hu⟩ := UniqueSums.uniqueAdd_of_nonempty
      (support_nonempty E hx) (support_nonempty E hy)
    apply hm (E.coeff_mem x i) (E.coeff_mem y j) (Finsupp.mem_support_iff.mp hi)
      (Finsupp.mem_support_iff.mp hj)
    rw [← coeff_unique E hi hj hu,h]
    rfl⟩
  exact IsDomain.mk

end CharTwo.Vertex.Indexed
